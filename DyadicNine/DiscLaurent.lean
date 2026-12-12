module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.Ring

/-!
Absolute convergence on the punctured unit disc. Multiplication regroups
the double sum by the integer exponent, using the actual finite Hahn
antidiagonal on each fibre.
-/

@[expose] public noncomputable section
namespace DyadicNine.DiscLaurent

local notation "L" => LaurentSeries ℚ
set_option maxHeartbeats 750000

variable {f g : L} {r a b : ℂ}

theorem fiber (f g : L) (hr : r ≠ 0) (n : ℤ) :
    (∑' p : (fun p : ℤ × ℤ => p.1 + p.2) ⁻¹' {n},
      ((f.coeff p.val.1 : ℂ) * r^p.val.1) * ((g.coeff p.val.2 : ℂ) * r^p.val.2)) =
      ((f*g).coeff n : ℂ) * r^n := by
  classical
  let F (p : ℤ × ℤ) := ((f.coeff p.1 : ℂ) * r^p.1) * ((g.coeff p.2 : ℂ) * r^p.2)
  let S := (fun p : ℤ × ℤ => p.1 + p.2) ⁻¹' {n}
  let A := Finset.antidiagonal f.isPWO_support g.isPWO_support n
  change (∑' p : S, F p) = _
  rw [tsum_subtype S F, tsum_eq_sum (s := A), HahnSeries.coeff_mul,
    Rat.cast_sum, Finset.sum_mul]
  · refine Finset.sum_congr rfl fun p hp => ?_
    have he := (Finset.mem_antidiagonal.mp hp).2.2
    rw [Set.indicator_of_mem (show p ∈ S from he), Rat.cast_mul, ← he, zpow_add₀ hr]
    dsimp [F]
    ring
  · intro p hp
    by_cases he : p ∈ S
    · rw [Set.indicator_of_mem he]
      by_cases hf : f.coeff p.1 = 0
      · simp [F, hf]
      by_cases hg : g.coeff p.2 = 0
      · simp [F, hg]
      exact (hp (Finset.mem_antidiagonal.mpr ⟨hf,hg,he⟩)).elim
    · exact Set.indicator_of_notMem he _

theorem product (hr : r ≠ 0)
    (hf : HasSum (fun n : ℤ => (f.coeff n : ℂ)*r^n) a)
    (hg : HasSum (fun n : ℤ => (g.coeff n : ℂ)*r^n) b) :
    HasSum (fun n : ℤ => ((f*g).coeff n : ℂ)*r^n) (a*b) := by
  have h := hf.mul hg (summable_mul_of_summable_norm hf.summable.norm hg.summable.norm)
  exact (h.tsum_fiberwise (fun p => p.1 + p.2)).congr_fun (fun n => (fiber f g hr n).symm)

theorem single (r : ℂ) (m : ℤ) (c : ℚ) :
    HasSum (fun n : ℤ => ((HahnSeries.single m c : L).coeff n : ℂ)*r^n)
      ((c:ℂ)*r^m) := by
  convert hasSum_ite_eq m ((c:ℂ)*r^m) using 1
  funext n
  by_cases he : m = n
  · subst n
    simp
  simp [Ne.symm he]

theorem power (hr : r ≠ 0)
    (hf : HasSum (fun n : ℤ => (f.coeff n : ℂ)*r^n) a) (k : ℕ) :
    HasSum (fun n : ℤ => ((f^k).coeff n : ℂ)*r^n) (a^k) := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    have h := single r 0 1
    rw [Rat.cast_one, zpow_zero, one_mul] at h
    exact h
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact product hr ih hf

#print axioms fiber
#print axioms product
#print axioms single
#print axioms power

end DyadicNine.DiscLaurent
end
