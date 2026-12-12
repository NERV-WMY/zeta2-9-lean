module

public import DyadicNine.Ramanujan
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.NormNum

/-!
The leading terms of j and θj, and the embedding of the rational function field.
-/

@[expose] public noncomputable section
namespace DyadicNine.Ramanujan

open HahnSeries LaurentEuler
open scoped PowerSeries

theorem order_coe_of_coeff {f : ℚ⟦X⟧} {n : ℕ} (hn : f.coeff n ≠ 0)
    (hz : ∀ m < n, f.coeff m = 0) : (f : LaurentSeries ℚ).order = n := by
  have hc : (f : LaurentSeries ℚ).coeff n ≠ 0 := by
    rw [LaurentSeries.coeff_coe_powerSeries]
    exact hn
  refine le_antisymm (order_le_of_coeff_ne_zero hc) ?_
  by_contra! hlt
  apply coeff_order_eq_zero.not.mpr (ne_zero_of_coeff_ne_zero hc)
  rw [PowerSeries.coeff_coe]
  split
  · rfl
  · apply hz
    omega

theorem order_Q : Q.order = 0 := by
  change (e4 : LaurentSeries ℚ).order = ((0 : ℕ) : ℤ)
  exact order_coe_of_coeff (by simp [e4, coeff_eisenstein]) (by simp)

theorem order_delta : Δ.order = 1 := by
  change (delta : LaurentSeries ℚ).order = ((1 : ℕ) : ℤ)
  refine order_coe_of_coeff (by rw [coeff_delta_one]; exact one_ne_zero) ?_
  intro m hm
  rw [show m = 0 by omega, coeff_delta_zero]

theorem leadingCoeff_Q : Q.leadingCoeff = 1 := by
  rw [leadingCoeff_eq, order_Q, Q, PowerSeries.coeff_coe]
  simp [e4, coeff_eisenstein]

theorem leadingCoeff_delta : Δ.leadingCoeff = 1 := by
  rw [leadingCoeff_eq, order_delta, Δ, PowerSeries.coeff_coe]
  simpa using coeff_delta_one

theorem j_ne_zero : j ≠ 0 :=
  div_ne_zero (pow_ne_zero 3 Q_ne_zero) delta_ne_zero

theorem j_mul_delta : j * Δ = Q ^ 3 := div_mul_cancel₀ _ delta_ne_zero

theorem order_j : j.order = -1 := by
  have h := congrArg order j_mul_delta
  rw [order_mul j_ne_zero delta_ne_zero, order_delta, order_pow, order_Q, smul_zero] at h
  omega

theorem coeff_j_neg_one : j.coeff (-1) = 1 := by
  have h := congrArg leadingCoeff j_mul_delta
  rw [pow_succ, pow_two, leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_mul,
    leadingCoeff_delta, leadingCoeff_Q, mul_one, mul_one, mul_one, leadingCoeff_eq, order_j] at h
  exact h

theorem order_M : M.order = -1 :=
  (order_iterate_theta_eq (f := j) (by rw [order_j]; decide) 1).trans order_j

theorem coeff_M_neg_one : M.coeff (-1) = -1 := by
  rw [M, coeff_theta, coeff_j_neg_one]
  norm_num

theorem transcendental_j : Transcendental ℚ j := by
  let A := (inferInstance : Algebra ℚ (LaurentSeries ℚ))
  have hl := (theta (K := ℚ)).leibniz
  let : CharZero (LaurentSeries ℚ) :=
    charZero_of_injective_algebraMap (algebraMap ℚ (LaurentSeries ℚ)).injective
  let T := ModularRiccati.ratDerivation (thetaLinear (K := ℚ)).toAddMonoidHom hl
  have hd : (M⁻¹ • T) j = 1 := inv_mul_cancel₀ M_ne_zero
  have ht := Riccati.coord_transcendental hd
  have hA : A = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  rw [← hA] at ht
  exact ht

#print axioms order_coe_of_coeff
#print axioms order_Q
#print axioms order_delta
#print axioms leadingCoeff_Q
#print axioms leadingCoeff_delta
#print axioms j_ne_zero
#print axioms j_mul_delta
#print axioms order_j
#print axioms coeff_j_neg_one
#print axioms order_M
#print axioms coeff_M_neg_one
#print axioms transcendental_j

end DyadicNine.Ramanujan
end
