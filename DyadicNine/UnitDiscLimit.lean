module

public import DyadicNine.UnitDiscBound
public import DyadicNine.EisensteinWeight
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Uniform dyadic approximation in the Laurent variable at every exponent.
Repeated squaring gives the same precision for every odd integer.
-/

@[expose] public noncomputable section
namespace DyadicNine.UnitDisc

open LevelTwo DeltaIntegral TraceTail Filter
open EisensteinWeight (T coeff_T)
local notation "L" => LaurentSeries ℚ

theorem odd_inverse {m : ℕ} (hm : Odd m) : V2 0 ((m : ℚ)^9)⁻¹ := by
  have he : ¬ 2 ∣ m := mt even_iff_two_dvd.mpr (Nat.not_even_iff_odd.mpr hm)
  intro _
  rw [padicValRat.inv, padicValRat.pow, padicValRat.of_nat,
    multiplicity_eq_zero_of_not_dvd he, Nat.cast_zero, mul_zero, neg_zero]

theorem odd_power {m : ℕ} (hm : Odd m) (a : ℕ) :
    V2 (a+5) ((m : ℚ)^(weight a-1)-((m : ℚ)^9)⁻¹) := by
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by rintro rfl; simp at hm)
  have he : Bound 1 (HahnSeries.C (m:ℚ) - 1) := by
    obtain ⟨j,rfl⟩ := hm
    have hi : Bound 0 (HahnSeries.C (j:ℚ)) := Bound.rat (OddDet.AtLeast.integral (by simp))
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, map_add, map_mul,
      map_ofNat, map_one, add_sub_cancel_right] using Bound.two.mul_right hi
  have hv := he.dyadic (a+4) 0
  rw [← map_pow, ← map_one (HahnSeries.C : ℚ →+* L), ← map_sub, HahnSeries.C_apply,
    HahnSeries.coeff_single_same] at hv
  have hw : weight a - 1 + 9 = 2^(a+4) := by
    have h := eight_le_weight a
    unfold weight at h ⊢
    omega
  rw [show (m:ℚ)^(weight a-1)-((m:ℚ)^9)⁻¹ =
    ((m:ℚ)^(2^(a+4))-1)*((m:ℚ)^9)⁻¹ by
      rw [← hw, pow_add, sub_mul, mul_inv_cancel_right₀ (pow_ne_zero _ hm0), one_mul]]
  exact (OddDet.AtLeast.mul Nat.prime_two hv (odd_inverse hm)).mono (by omega)

theorem G_bound : Bound 0 Lambert.G := by
  intro i
  rcases lt_or_ge i 0 with hi|hi
  · rw [Lambert.G, (AtLeast.powerSeries Lambert.g).coeff hi]
    exact OddDet.AtLeast.zero _ _
  lift i to ℕ using hi
  rw [Lambert.coeff_G]
  apply OddDet.AtLeast.sum Nat.prime_two
  intro m _
  split
  · exact odd_inverse (by assumption)
  exact OddDet.AtLeast.zero _ _

theorem shift_bound {c : ℚ} (hc : (c : ℚ_[2]) = zetaTwoNine / 2) :
    Bound (-5) (shift c) := by
  have h : V2 (-5) c := by
    intro _
    rw [← Padic.valuation_ratCast, hc, valuation_zetaTwoNine_div_two]
  rw [shift, LaurentSeries.algebraMap_apply]
  exact (Bound.rat h).add (G_bound.mono (by decide))

theorem head_limit {c : ℚ} (hc : (c : ℚ_[2]) = zetaTwoNine / 2) (t : ℤ) :
    ∀ᶠ a in atTop, V2 t (negValue (weight a)/2 - c) := by
  have h := Metric.tendsto_nhds.mp tendsto_negValue_weight_div_two
    ((2:ℝ)^(-t)) (by positivity)
  filter_upwards [h] with a ha
  intro hn
  have hn' : ((negValue (weight a)/2 - c : ℚ) : ℚ_[2]) ≠ 0 := Rat.cast_ne_zero.mpr hn
  have he : ‖((negValue (weight a)/2 - c : ℚ) : ℚ_[2])‖ < (2:ℝ)^(-t) := by
    rw [Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat, hc, ← dist_eq_norm]
    exact ha
  rw [Padic.norm_eq_zpow_neg_valuation hn', Padic.valuation_ratCast, Nat.cast_ofNat] at he
  by_contra! hh
  exact he.not_ge (zpow_le_zpow_right₀ (by norm_num) (by omega))

theorem series_limit {c : ℚ} (hc : (c : ℚ_[2]) = zetaTwoNine / 2) (t : ℤ) :
    ∀ᶠ a in atTop, Bound t ((T (weight a) : L)-shift c) := by
  filter_upwards [head_limit hc t, eventually_ge_atTop t.toNat] with a h hle
  intro i
  rw [HahnSeries.coeff_sub, shift, HahnSeries.coeff_add, LaurentSeries.algebraMap_apply,
    HahnSeries.C_apply, HahnSeries.coeff_single]
  rcases lt_or_ge i 0 with hi|hi
  · rw [(AtLeast.powerSeries _).coeff hi, Lambert.G, (AtLeast.powerSeries Lambert.g).coeff hi,
      ite_eq_right hi.ne, add_zero, sub_zero]
    exact OddDet.AtLeast.zero _ _
  lift i to ℕ using hi
  rw [LaurentSeries.coeff_coe_powerSeries, coeff_T, Lambert.coeff_G]
  by_cases hi : i = 0
  · simpa [hi] using h
  rw [ite_eq_right hi, ite_eq_right (by omega), zero_add, ← Finset.sum_sub_distrib]
  apply OddDet.AtLeast.sum Nat.prime_two
  intro m _
  by_cases hm : Odd m
  · rw [ite_eq_left hm, ite_eq_left hm]
    exact (odd_power hm a).mono (by omega)
  rw [ite_eq_right hm, ite_eq_right hm, sub_self]
  exact OddDet.AtLeast.zero _ _

theorem exponent_eq (a : ℕ) : weight a/2+4 = 2^(a+3) := by
  have h := eight_le_weight a
  unfold weight at h ⊢
  rw [show a+4 = a+3+1 by omega, pow_succ] at h ⊢
  omega

theorem multiplier_close (a : ℕ) :
    Bound (a+4) (B^4-(B^(weight a/2))⁻¹) := by
  have hi : Bound 0 (B^(weight a/2))⁻¹ := Bound.power (B_unit.pow _).inv_mem
  have h := (B_near.dyadic (a+3)).mul_right hi
  rw [← exponent_eq, pow_add, mul_comm (B^(weight a/2)), sub_mul,
    mul_inv_cancel_right₀ (pow_ne_zero _ B_ne), one_mul] at h
  exact h.mono (by omega)

def target (c : ℚ) : L := B^4 * shift c / D^2

def approximant (a : ℕ) : L := (T (weight a) : L) / B^(weight a/2) / D^2

theorem target_bound {c : ℚ} (hc : (c : ℚ_[2]) = zetaTwoNine / 2) :
    Bound (-5) (target c) := by
  rw [target, div_eq_mul_inv]
  exact ((Bound.power (B_unit.pow 4).mem).mul_left (shift_bound hc)).mul_right
    (Bound.power (D_unit.pow 2).inv_mem)

theorem uniform {c : ℚ} (hc : (c : ℚ_[2]) = zetaTwoNine / 2) (t : ℤ) :
    ∀ᶠ a in atTop, Bound t (target c - approximant a) := by
  filter_upwards [series_limit hc t, eventually_ge_atTop (t+1).toNat] with a hs ha
  have hi := (Bound.power (B_unit.pow (weight a/2)).inv_mem).mul_left hs
  have h := ((multiplier_close a).mul (shift_bound hc)).mono (show t ≤ (a:ℤ)+4+(-5) by omega)
  have hh := (h.sub hi).mul_right (Bound.power (D_unit.pow 2).inv_mem)
  convert hh using 1
  unfold target approximant
  ring

#print axioms odd_inverse
#print axioms odd_power
#print axioms G_bound
#print axioms shift_bound
#print axioms head_limit
#print axioms series_limit
#print axioms exponent_eq
#print axioms multiplier_close
#print axioms target_bound
#print axioms uniform

end DyadicNine.UnitDisc
end
