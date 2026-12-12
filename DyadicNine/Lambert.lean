module

public import DyadicNine.LambertSeries
public import DyadicNine.Ramanujan
public import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Weight ten on the full modular group and the ninth Euler derivative of G.
-/

@[expose] public noncomputable section
namespace DyadicNine.Lambert

open UpperHalfPlane hiding I σ
open EisensteinSeries ModularForm Ramanujan LaurentEuler
open scoped MatrixGroups PowerSeries ArithmeticFunction.sigma

theorem weight_ten_rank_one : Module.rank ℂ (ModularForm 𝒮ℒ 10) = 1 :=
  (rank_eq_one_add_rank_cuspForm (by simp : 3 ≤ 10) ⟨5, rfl⟩).trans
    ((congrArg (1 + ·) (CuspForm.rank_eq_zero_of_weight_lt_twelve (by simp))).trans
      (by norm_cast))

theorem E10_eq : E (by decide : 3 ≤ 10) = E₄.mul E₆ := by
  let F := E (by decide : 3 ≤ 10)
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c • F = E₄.mul E₆ :=
    (finrank_eq_one_iff_of_ne_zero' F (E_ne_zero _ ⟨5, rfl⟩)).mp
      (Module.rank_eq_one_iff_finrank_eq_one.mp weight_ten_rank_one) _
  have hq : c • qExpansion 1 F = qExpansion 1 E₄ * qExpansion 1 E₆ := by
    rw [← ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL E₄ E₆,
      ← ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL c F,
      show (c • F : ℍ → ℂ) = (E₄.mul E₆) from congrArg DFunLike.coe hc]
  have h0 := congrArg (PowerSeries.coeff 0) hq
  rw [PowerSeries.coeff_smul, E_qExpansion_coeff_zero _ ⟨5, rfl⟩, smul_eq_mul, mul_one,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    E_qExpansion_coeff_zero _ ⟨2, rfl⟩, E_qExpansion_coeff_zero _ ⟨3, rfl⟩, mul_one] at h0
  rw [h0, one_smul] at hc
  exact hc

theorem coeff_E10 (n : ℕ) :
    (qExpansion 1 (E (by decide : 3 ≤ 10))).coeff n =
      if n = 0 then 1 else -264 * (σ 9 n : ℂ) := by
  rw [E_qExpansion_coeff _ ⟨5, rfl⟩]
  norm_num [show bernoulli 10 = 5 / 66 by decide +kernel]

def e10 := eisenstein (-264) 9

theorem map_e10 : PowerSeries.map (Rat.castHom ℂ) e10 =
    qExpansion 1 (E (by decide : 3 ≤ 10)) := by
  ext n
  rw [PowerSeries.coeff_map, e10, coeff_eisenstein, coeff_E10]
  split <;> simp

theorem e10_eq : e10 = e4 * e6 := by
  apply PowerSeries.map_injective (Rat.castHom ℂ) (Rat.castHom ℂ).injective
  rw [map_e10, map_mul, map_e4, map_e6, E10_eq,
    ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL]

theorem expand_two_coe (f : ℚ⟦X⟧) :
    expand (d := 2) (by decide) (f : LaurentSeries ℚ) =
      ((PowerSeries.expand 2 (by decide) f : ℚ⟦X⟧) : LaurentSeries ℚ) := by
  ext n
  by_cases h : (2 : ℤ) ∣ n
  · obtain ⟨m, rfl⟩ := h
    rw [coeff_expand]
    rcases lt_or_ge m 0 with hm | hm
    · rw [PowerSeries.coeff_coe, PowerSeries.coeff_coe, ite_eq_left hm,
        ite_eq_left (by omega : 2 * m < 0)]
    lift m to ℕ using hm
    rw [show (2 : ℤ) * ↑m = ((2 * m : ℕ) : ℤ) by simp,
      LaurentSeries.coeff_coe_powerSeries, LaurentSeries.coeff_coe_powerSeries,
      PowerSeries.coeff_expand_mul]
  rw [coeff_expand_of_not_dvd _ _ h, PowerSeries.coeff_coe]
  split
  · rfl
  · exact (PowerSeries.coeff_expand_of_not_dvd 2 _ f (by omega)).symm

theorem theta_nine_G_scaled :
    (264 : ℚ) • theta^[9] G = expand (d := 2) (by decide) (Q * R) - Q * R := by
  rw [Q, R, ← PowerSeries.coe_mul, ← e10_eq, expand_two_coe]
  ext n
  rw [HahnSeries.coeff_smul, smul_eq_mul, HahnSeries.coeff_sub]
  rcases lt_or_ge n 0 with hn | hn
  · rw [coeff_iterate_theta, G, PowerSeries.coeff_coe, PowerSeries.coeff_coe,
      PowerSeries.coeff_coe]
    simp [hn]
  lift n to ℕ using hn
  rw [coeff_theta_nine, LaurentSeries.coeff_coe_powerSeries, LaurentSeries.coeff_coe_powerSeries,
    PowerSeries.coeff_expand, e10, coeff_eisenstein, coeff_eisenstein]
  by_cases h : n = 0
  · simp [h]
  by_cases ht : 2 ∣ n
  · have hv : n / 2 ≠ 0 := by omega
    simp only [h, ht, hv, ↓reduceIte]
    ring
  simp only [h, ht, ↓reduceIte]
  ring

theorem theta_nine_G :
    theta^[9] G = (expand (d := 2) (by decide) (Q * R) - Q * R) / 264 := by
  have h := theta_nine_G_scaled
  rw [← HahnSeries.C_mul_eq_smul, map_ofNat] at h
  let : CharZero (LaurentSeries ℚ) :=
    charZero_of_injective_algebraMap (algebraMap ℚ (LaurentSeries ℚ)).injective
  rw [eq_div_iff (by norm_num : (264 : LaurentSeries ℚ) ≠ 0), mul_comm]
  exact h

theorem theta_nine_shift (c : ℚ) :
    theta^[9] (algebraMap ℚ (LaurentSeries ℚ) c + G) =
      (expand (d := 2) (by decide) (Q * R) - Q * R) / 264 := by
  rw [← theta_nine_G]
  change theta^[8] (theta (algebraMap ℚ (LaurentSeries ℚ) c + G)) = theta^[8] (theta G)
  rw [map_add, Derivation.map_algebraMap, zero_add]

theorem coe_euler_iterate (f : ℚ⟦X⟧) (k : ℕ) :
    (↑((euler (K := ℚ))^[k] f) : LaurentSeries ℚ) = theta^[k] (f : LaurentSeries ℚ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply' _ k, Function.iterate_succ_apply' theta k, ← ih]
    exact (theta_coe_powerSeries _).symm

theorem euler_nine_g : (euler (K := ℚ))^[9] g =
    PowerSeries.C (264 : ℚ)⁻¹ *
      (PowerSeries.expand 2 (by decide) (e4 * e6) - e4 * e6) := by
  have hi : ∀ {a b : ℚ⟦X⟧}, (a : LaurentSeries ℚ) = (b : LaurentSeries ℚ) → a = b :=
    fun {_ _} h => HahnSeries.ofPowerSeries_injective h
  apply hi
  rw [coe_euler_iterate, PowerSeries.coe_mul, PowerSeries.coe_C, PowerSeries.coe_sub,
    map_inv₀, map_ofNat, ← G, theta_nine_G, Q, R, ← PowerSeries.coe_mul, expand_two_coe,
    div_eq_mul_inv, mul_comm]

#print axioms weight_ten_rank_one
#print axioms E10_eq
#print axioms coeff_E10
#print axioms e10
#print axioms map_e10
#print axioms e10_eq
#print axioms expand_two_coe
#print axioms theta_nine_G_scaled
#print axioms theta_nine_G
#print axioms theta_nine_shift
#print axioms coe_euler_iterate
#print axioms euler_nine_g

end DyadicNine.Lambert
end
