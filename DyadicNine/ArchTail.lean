module

public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
Vanishing initial coefficients turn a convergent power series into
a tail on the same disc. Its central value is the desired coefficient.
-/

@[expose] public noncomputable section
namespace DyadicNine.Arch

open FormalMultilinearSeries Metric Finset
open scoped NNReal ENNReal
set_option maxHeartbeats 600000

def cut (a : ℕ → ℂ) (k : ℕ) := ofScalarsSum (fun n => a (n+k)) (E := ℂ)

theorem cut_zero (a : ℕ → ℂ) (k : ℕ) : cut a k 0 = a k := by
  simp [cut]

theorem cut_series {a : ℕ → ℂ} {k : ℕ} {q v : ℂ} (hq : q ≠ 0)
    (hz : ∀ m < k, a m = 0) (hs : HasSum (fun n => a n * q^n) v) :
    HasSum (fun n => a (n+k) * q^n) (v / q^k) := by
  have hp : (∑ n ∈ range k, a n * q^n) = 0 :=
    sum_eq_zero fun i hi => by rw [hz i (mem_range.mp hi), zero_mul]
  have ht : HasSum (fun n => a (n+k) * q^(n+k)) v := by
    rw [hasSum_nat_add_iff k (f := fun n => a n * q^n), hp, add_zero]
    exact hs
  simpa only [pow_add, ← mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero k hq)] using
    ht.div_const (q^k)

theorem cut_eq {a : ℕ → ℂ} {k : ℕ} {q v : ℂ} (hq : q ≠ 0)
    (hz : ∀ m < k, a m = 0) (hs : HasSum (fun n => a n * q^n) v) :
    cut a k q = v / q^k := by
  rw [cut, ofScalars_sum_eq]
  exact (cut_series hq hz hs).tsum_eq

theorem cut_analytic {a : ℕ → ℂ} {k : ℕ} (hz : ∀ m < k, a m = 0)
    (hs : ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → Summable (fun n => a n * q^n)) :
    AnalyticOnNhd ℂ (cut a k) (ball 0 1) := by
  let p := ofScalars ℂ (fun n => a (n+k))
  refine p.analyticOnNhd.mono ?_
  intro z hz'
  rw [mem_ball, dist_zero_right] at hz'
  obtain ⟨r,hr,hr'⟩ := exists_between hz'
  have h0 := (norm_nonneg z).trans_lt hr
  let r' : ℝ≥0 := ⟨r,h0.le⟩
  have he : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
  have hn : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0.ne'
  have ht := (cut_series hn hz (hs r hn (he.trans_lt hr')).hasSum).summable.norm
  refine mem_eball_zero_iff.mpr (lt_of_lt_of_le ?_ (p.le_radius_of_summable_norm (r := r') ?_))
  · exact ENNReal.coe_lt_coe.mpr (show ‖z‖₊ < r' from hr)
  · simpa only [p, r', ofScalars_norm, norm_mul, norm_pow, he] using! ht

#print axioms cut_zero
#print axioms cut_series
#print axioms cut_eq
#print axioms cut_analytic

end DyadicNine.Arch
end

