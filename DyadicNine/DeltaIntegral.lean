module

public import DyadicNine.DeltaIntegralLaurent
public import DyadicNine.LevelTwoSeries
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Integral power series for the discriminant and the normalized Laurent multipliers.
The only apparent denominator left by the discriminant relation is removed
by a congruence on each positive divisor.
-/

@[expose] public noncomputable section
namespace DyadicNine.DeltaIntegral

open HahnSeries LaurentEuler Ramanujan LevelTwo
open scoped PowerSeries ArithmeticFunction.sigma

local notation "L" => LaurentSeries ℚ

theorem cube_fifth_mod (d : ℕ) : d ^ 3 ≡ d ^ 5 [MOD 12] := by
  have ht : ∀ i : Fin 12, i.val ^ 3 ≡ i.val ^ 5 [MOD 12] := by decide +kernel
  have h := Nat.mod_modEq d 12
  exact (h.pow 3).symm.trans ((ht ⟨d % 12, Nat.mod_lt _ (by decide)⟩).trans (h.pow 5))

theorem sigma_mod (n : ℕ) : σ 3 n ≡ σ 5 n [MOD 12] := by
  rw [ArithmeticFunction.sigma_apply, ArithmeticFunction.sigma_apply]
  exact Nat.ModEq.sum fun d _ => cube_fifth_mod d

def divisorSeries (k : ℕ) : ℤ⟦X⟧ := PowerSeries.mk fun n => (σ k n : ℤ)

def correction : ℤ⟦X⟧ := PowerSeries.mk fun n => ((σ 5 n : ℤ) - (σ 3 n : ℤ)) / 12

theorem divisorSeries_five : divisorSeries 5 = divisorSeries 3 + 12 * correction := by
  ext n
  rw [map_add, PowerSeries.coeff_ofNat_mul, divisorSeries, divisorSeries, correction,
    PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  have hd : (12 : ℤ) ∣ (σ 5 n : ℤ) - (σ 3 n : ℤ) := by
    exact_mod_cast (sigma_mod n).dvd
  rw [mul_comm (12 : ℤ), Int.ediv_mul_cancel hd]
  ring

def deltaInt : ℤ⟦X⟧ :=
  divisorSeries 3 + 7 * correction + 100 * divisorSeries 3 ^ 2 +
    8000 * divisorSeries 3 ^ 3 - 147 * divisorSeries 5 ^ 2

theorem eisenstein_lift (a : ℤ) (k : ℕ) :
    (eisenstein a k : L) = 1 + (a : L) * liftSeries (divisorSeries k) := by
  have he : eisenstein a k = 1 + PowerSeries.C (a : ℚ) *
      PowerSeries.map (Int.castRingHom ℚ) (divisorSeries k) := by
    ext n
    rw [coeff_eisenstein, map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_map, divisorSeries, PowerSeries.coeff_mk]
    by_cases h : n = 0 <;> simp [h]
  rw [he, PowerSeries.coe_add, PowerSeries.coe_one, PowerSeries.coe_mul, PowerSeries.coe_C,
    map_intCast]
  rfl

theorem P_lift : P = 1 - 24 * liftSeries (divisorSeries 1) := by
  simpa only [P, e2, Int.cast_neg, Int.cast_ofNat, neg_mul, sub_eq_add_neg] using
    eisenstein_lift (-24) 1

theorem Q_lift : Q = 1 + 240 * liftSeries (divisorSeries 3) := by
  simpa only [Q, e4, Int.cast_ofNat] using eisenstein_lift 240 3

theorem R_lift : R = 1 - 504 * liftSeries (divisorSeries 5) := by
  simpa only [R, e6, Int.cast_neg, Int.cast_ofNat, neg_mul, sub_eq_add_neg] using
    eisenstein_lift (-504) 5

theorem delta_lift : liftSeries deltaInt = Δ := by
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  apply mul_left_cancel₀ (by norm_num : (1728 : L) ≠ 0)
  rw [← discriminant_relation, Q_lift, R_lift, deltaInt, divisorSeries_five]
  simp only [map_sub, map_add, map_mul, map_ofNat, map_pow]
  ring

theorem map_deltaInt : PowerSeries.map (Int.castRingHom ℚ) deltaInt = delta :=
  HahnSeries.ofPowerSeries_injective (Γ := ℤ) delta_lift

theorem coeff_delta (n : ℕ) : (deltaInt.coeff n : ℚ) = delta.coeff n := by
  rw [← map_deltaInt, PowerSeries.coeff_map]
  rfl

theorem delta_integral (n : ℕ) : ∃ z : ℤ, (z : ℚ) = delta.coeff n :=
  ⟨deltaInt.coeff n, coeff_delta n⟩

theorem delta_mem : Δ ∈ power := ⟨deltaInt, delta_lift⟩

theorem divisor_mem (k : ℕ) : liftSeries (divisorSeries k) ∈ power :=
  ⟨divisorSeries k, rfl⟩

theorem P_unit : UnitSeries P := by
  apply UnitSeries.of_one
  · rw [P_lift]
    exact power.sub_mem power.one_mem (power.mul_mem (ofNat_mem _ _) (divisor_mem _))
  rw [P, PowerSeries.coeff_coe]
  simp [e2, coeff_eisenstein]

theorem Q_unit : UnitSeries Q := by
  apply UnitSeries.of_one
  · rw [Q_lift]
    exact power.add_mem power.one_mem (power.mul_mem (ofNat_mem _ _) (divisor_mem _))
  rw [Q, PowerSeries.coeff_coe]
  simp [e4, coeff_eisenstein]

theorem R_unit : UnitSeries R := by
  apply UnitSeries.of_one
  · rw [R_lift]
    exact power.sub_mem power.one_mem (power.mul_mem (ofNat_mem _ _) (divisor_mem _))
  rw [R, PowerSeries.coeff_coe]
  simp [e6, coeff_eisenstein]

theorem B_unit : UnitSeries B := by
  apply UnitSeries.of_one
  · have h : B = 2 * dbl P - P := by
      rw [B, P, dbl_coe, Duplication.b, PowerSeries.coe_sub, PowerSeries.coe_mul]
      rw [show ((2 : ℚ⟦X⟧) : L) = 2 from map_ofNat (HahnSeries.ofPowerSeries ℤ ℚ) 2]
    rw [h]
    exact power.sub_mem (power.mul_mem (ofNat_mem _ _)
      (expand_mem_power P_unit.mem (by decide : (0 : ℤ) < 2))) P_unit.mem
  change (Duplication.b : L).coeff ((0 : ℕ) : ℤ) = 1
  rw [LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact Duplication.init_b.1

theorem delta_div_q_unit : UnitSeries (Δ / q) := by
  apply UnitSeries.of_one
  · refine mem_power.mpr ⟨?_, ?_⟩
    · rw [div_eq_mul_inv]
      exact laurent.mul_mem (power_le delta_mem) q_inv_mem
    intro n hn
    rw [coeff_div_q]
    exact coeff_eq_zero_of_lt_order (by rw [order_delta]; omega)
  rw [coeff_div_q, zero_add, Δ, PowerSeries.coeff_coe]
  simpa using coeff_delta_one

theorem dbl_q : dbl q = q ^ 2 := by
  rw [q_eq_X, dbl_coe, Duplication.twice, PowerSeries.expand_X, PowerSeries.coe_pow]

theorem x_div_q_eq : x / q = dbl (Δ / q) / (Δ / q) := by
  rw [x, map_div₀, dbl_q]
  field_simp [q_ne, delta_ne_zero]

theorem x_div_q_unit : UnitSeries (x / q) := by
  rw [x_div_q_eq]
  exact (delta_div_q_unit.expand (by decide : (0 : ℤ) < 2)).div delta_div_q_unit

theorem j_mul_q_unit : UnitSeries (j * q) := by
  have h : j * q = Q ^ 3 / (Δ / q) := by
    rw [j]
    field_simp [q_ne, delta_ne_zero]
  rw [h]
  exact (Q_unit.pow 3).div delta_div_q_unit

theorem M_mul_q_unit : UnitSeries (M * q) := by
  have h : M * q = -(Q ^ 2 * R) / (Δ / q) := by
    rw [M_formula]
    field_simp [q_ne, delta_ne_zero]
  rw [h]
  exact ((Q_unit.pow 2).mul R_unit).neg.div delta_div_q_unit

theorem x_mem : x ∈ power := by
  have h := power.mul_mem x_div_q_unit.mem q_mem_power
  rwa [div_mul_cancel₀ _ q_ne] at h

theorem x_inv_mem : x⁻¹ ∈ laurent := by
  have h := laurent.mul_mem (power_le x_div_q_unit.inv_mem) q_inv_mem
  rwa [inv_div, div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ q_ne, one_mul] at h

theorem integral_of_normalized {f : L} (hf : UnitSeries (f * q)) :
    f ∈ laurent ∧ f⁻¹ ∈ power := by
  constructor
  · have h := laurent.mul_mem (power_le hf.mem) q_inv_mem
    rwa [mul_inv_cancel_right₀ q_ne] at h
  have h := power.mul_mem q_mem_power hf.inv_mem
  rwa [mul_inv_rev, mul_inv_cancel_left₀ q_ne] at h

theorem j_mem : j ∈ laurent := (integral_of_normalized j_mul_q_unit).1

theorem M_mem : M ∈ laurent := (integral_of_normalized M_mul_q_unit).1

theorem j_inv_mem : j⁻¹ ∈ power := (integral_of_normalized j_mul_q_unit).2

theorem M_inv_mem : M⁻¹ ∈ power := (integral_of_normalized M_mul_q_unit).2

theorem u_mem : u ∈ laurent := by
  rw [u, div_eq_mul_inv]
  exact laurent.mul_mem (laurent.mul_mem (power_le M_inv_mem) (theta_mem M_mem))
    (power_le M_inv_mem)

theorem DZ_mem : DZ x ∈ laurent := by
  have h := laurent.mul_mem M_mem (power_le B_unit.inv_mem)
  rwa [← DZ_x, mul_inv_cancel_right₀ B_ne] at h

theorem DZ_inv_mem : (DZ x)⁻¹ ∈ power := by
  have h := power.mul_mem B_unit.mem M_inv_mem
  rwa [← DZ_x, mul_inv_rev, mul_inv_cancel_left₀ B_ne] at h

theorem delta_multiplier_mem : j * (j - 1728) / M ∈ laurent := by
  rw [div_eq_mul_inv]
  exact laurent.mul_mem (laurent.mul_mem j_mem (laurent.sub_mem j_mem (ofNat_mem _ _)))
    (power_le M_inv_mem)

#print axioms cube_fifth_mod
#print axioms sigma_mod
#print axioms divisorSeries
#print axioms correction
#print axioms divisorSeries_five
#print axioms deltaInt
#print axioms eisenstein_lift
#print axioms P_lift
#print axioms Q_lift
#print axioms R_lift
#print axioms delta_lift
#print axioms map_deltaInt
#print axioms coeff_delta
#print axioms delta_integral
#print axioms delta_mem
#print axioms divisor_mem
#print axioms P_unit
#print axioms Q_unit
#print axioms R_unit
#print axioms B_unit
#print axioms delta_div_q_unit
#print axioms dbl_q
#print axioms x_div_q_eq
#print axioms x_div_q_unit
#print axioms j_mul_q_unit
#print axioms M_mul_q_unit
#print axioms x_mem
#print axioms x_inv_mem
#print axioms integral_of_normalized
#print axioms j_mem
#print axioms M_mem
#print axioms j_inv_mem
#print axioms M_inv_mem
#print axioms u_mem
#print axioms DZ_mem
#print axioms DZ_inv_mem
#print axioms delta_multiplier_mem

end DyadicNine.DeltaIntegral
end
