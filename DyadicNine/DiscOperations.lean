module

public import DyadicNine.DiscLaurent
public import DyadicNine.LevelTwoSeries
public import DyadicNine.LaurentSign
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Convergence under Laurent operations, change of variable, and the Euler
derivative. The negative tail is finite. The positive tail after
differentiation is dominated using an intermediate radius.
-/

@[expose] public noncomputable section
namespace DyadicNine.DiscLaurent

open LevelTwo LaurentSign LaurentEuler
local notation "L" => LaurentSeries ℚ
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

variable {f g : L} {r a : ℂ}

def Conv (f : L) : Prop :=
  ∀ r : ℂ, r ≠ 0 → ‖r‖ < 1 → Summable (fun n : ℤ => (f.coeff n : ℂ)*r^n)

theorem from_power {F : PowerSeries ℚ} (h : HasSum (fun n : ℕ => (F.coeff n : ℂ)*r^n) a) :
    HasSum (fun n : ℤ => ((F : L).coeff n : ℂ)*r^n) a := by
  have hi : Function.Injective (fun n : ℕ => (n:ℤ)) := Int.ofNat_injective
  refine (hi.hasSum_iff ?_).mp ?_
  · intro n hn
    have hl : n < 0 := by
      by_contra! he
      exact hn ⟨n.toNat, Int.toNat_of_nonneg he⟩
    rw [PowerSeries.coeff_coe, ite_eq_left hl, Rat.cast_zero, zero_mul]
  · simpa only [Function.comp_def, LaurentSeries.coeff_coe_powerSeries, zpow_natCast] using h

theorem doubled (h : HasSum (fun n : ℤ => (f.coeff n : ℂ)*(r^2)^n) a) :
    HasSum (fun n : ℤ => ((dbl f).coeff n : ℂ)*r^n) a := by
  have hi : Function.Injective (fun n : ℤ => 2*n) := fun _ _ he => mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0) he
  refine (hi.hasSum_iff ?_).mp ?_
  · intro n hn
    have hnd : ¬ 2 ∣ n := fun ⟨k,hk⟩ => hn ⟨k,hk.symm⟩
    rw [dbl, coeff_expand_of_not_dvd _ _ hnd, Rat.cast_zero, zero_mul]
  · apply h.congr_fun
    intro n
    rw [Function.comp_apply, dbl, coeff_expand, zpow_mul, zpow_ofNat]

theorem norm_square (hr : ‖r‖ < 1) : ‖r^2‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) hr (by decide)

theorem Conv.doubled (hf : Conv f) : Conv (dbl f) :=
  fun r hr ht => (DiscLaurent.doubled (hf (r^2) (pow_ne_zero _ hr) (norm_square ht)).hasSum).summable

theorem Conv.powerSeries {F : PowerSeries ℚ}
    (h : ∀ r : ℂ, ‖r‖ < 1 → Summable (fun n : ℕ => (F.coeff n : ℂ)*r^n)) : Conv F :=
  fun r _ ht => (from_power (h r ht).hasSum).summable

theorem Conv.rat (a : ℚ) : Conv (algebraMap ℚ L a) := by
  rw [LaurentSeries.algebraMap_apply]
  exact fun r _ _ => (single r 0 a).summable

theorem Conv.zero : Conv 0 := by simpa only [map_zero] using rat 0

theorem Conv.add (hf : Conv f) (hg : Conv g) : Conv (f+g) := by
  intro r hr ht
  simp only [HahnSeries.coeff_add, Rat.cast_add, add_mul]
  exact (hf r hr ht).add (hg r hr ht)

theorem Conv.sub (hf : Conv f) (hg : Conv g) : Conv (f-g) := by
  intro r hr ht
  simp only [HahnSeries.coeff_sub, Rat.cast_sub, sub_mul]
  exact (hf r hr ht).sub (hg r hr ht)

theorem Conv.neg (hf : Conv f) : Conv (-f) := by simpa only [zero_sub] using zero.sub hf

theorem Conv.mul (hf : Conv f) (hg : Conv g) : Conv (f*g) :=
  fun r hr ht => (product hr (hf r hr ht).hasSum (hg r hr ht).hasSum).summable

theorem Conv.pow (hf : Conv f) (k : ℕ) : Conv (f^k) :=
  fun r hr ht => (power hr (hf r hr ht).hasSum k).summable

theorem Conv.sign (hf : Conv f) : Conv (LaurentSign.sign f) := by
  intro r hr ht
  have h := hf (-r) (neg_ne_zero.mpr hr) (by rwa [norm_neg])
  apply h.congr
  intro n
  rw [coeff_sign, Rat.cast_mul, Rat.cast_zpow, Rat.cast_neg, Rat.cast_one,
    show -r = (-1:ℂ)*r by ring, mul_zpow]
  ring

theorem negative (f : L) (r : ℂ) :
    Summable (fun n : ℕ => (f.coeff (-(n:ℤ)) : ℂ) * r^(-(n:ℤ))) := by
  apply summable_of_ne_finset_zero (s := Finset.range (f.order.natAbs+1))
  intro n hn
  rw [Finset.mem_range] at hn
  rw [HahnSeries.coeff_eq_zero_of_lt_order (by omega), Rat.cast_zero, zero_mul]

theorem Conv.euler (hf : Conv f) : Conv (theta f) := by
  intro r hr ht
  refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_,negative _ _⟩
  obtain ⟨R,hR,h₁⟩ := exists_between ht
  have h₀ := (norm_nonneg r).trans_lt hR
  have hn : (R:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h₀.ne'
  have he : ‖(R:ℂ)‖ = R := Complex.norm_of_nonneg h₀.le
  have h := (hf (R:ℂ) hn (by rwa [he])).norm
  let A := ∑' i : ℤ, ‖(f.coeff i : ℂ) * (R:ℂ)^i‖
  have ht' : ‖r/(R:ℂ)‖ < 1 := by rw [norm_div, he, div_lt_one h₀]; exact hR
  have hs := (summable_norm_pow_mul_geometric_of_norm_lt_one 1 ht').mul_left A
  refine Summable.of_norm_bounded hs fun n => ?_
  have ha : ‖(f.coeff n : ℂ) * (R:ℂ)^(n:ℤ)‖ ≤ A := h.le_tsum _ (fun _ _ => norm_nonneg _)
  rw [coeff_theta, Rat.cast_mul, Rat.cast_intCast, Int.cast_natCast, zpow_natCast, pow_one]
  rw [zpow_natCast] at ha
  have ee : (n:ℂ) * (f.coeff n : ℂ) * r^n =
      ((f.coeff n : ℂ) * (R:ℂ)^n) * ((n:ℂ) * (r/(R:ℂ))^n) := by
    rw [mul_mul_mul_comm, ← mul_pow, mul_div_cancel₀ _ hn]
    ring
  rw [ee, norm_mul]
  exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)

theorem Conv.half (hf : Conv f) : Conv (LaurentSign.half f) := by
  have h := rat ((2:ℚ)⁻¹)
  rw [LaurentSeries.algebraMap_apply] at h
  rw [half_apply, ← HahnSeries.C_mul_eq_smul]
  exact h.mul hf.euler

#print axioms from_power
#print axioms doubled
#print axioms norm_square
#print axioms Conv.doubled
#print axioms Conv.powerSeries
#print axioms Conv.rat
#print axioms Conv.zero
#print axioms Conv.add
#print axioms Conv.sub
#print axioms Conv.neg
#print axioms Conv.mul
#print axioms Conv.pow
#print axioms Conv.sign
#print axioms negative
#print axioms Conv.euler
#print axioms Conv.half

end DyadicNine.DiscLaurent
end
