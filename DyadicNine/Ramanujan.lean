module

public import DyadicNine.RamanujanComplex
public import DyadicNine.ModularRiccati
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Rational Fourier expansions and the projective equation at the level-one cusp.
The q-expansion equations descend by the injective rational inclusion.
-/

@[expose] public noncomputable section
namespace DyadicNine.Ramanujan

open scoped PowerSeries ArithmeticFunction.sigma

def eisenstein (a : ℚ) (k : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => if n = 0 then 1 else a * (σ k n : ℚ)

theorem coeff_eisenstein (a : ℚ) (k n : ℕ) :
    (eisenstein a k).coeff n = if n = 0 then 1 else a * (σ k n : ℚ) :=
  PowerSeries.coeff_mk _ _

def e2 := eisenstein (-24) 1
def e4 := eisenstein 240 3
def e6 := eisenstein (-504) 5
def delta : ℚ⟦X⟧ := PowerSeries.C (1728 : ℚ)⁻¹ * (e4 ^ 3 - e6 ^ 2)

section Descent
open UpperHalfPlane hiding I
open EisensteinSeries ModularForm

theorem map_e2 : PowerSeries.map (Rat.castHom ℂ) e2 = qExpansion 1 E2 := by
  ext n
  rw [PowerSeries.coeff_map, e2, coeff_eisenstein, coeff_E2]
  split <;> simp

theorem map_e4 : PowerSeries.map (Rat.castHom ℂ) e4 = qExpansion 1 E₄ := by
  ext n
  rw [PowerSeries.coeff_map, e4, coeff_eisenstein, coeff_E4]
  split <;> simp

theorem map_e6 : PowerSeries.map (Rat.castHom ℂ) e6 = qExpansion 1 E₆ := by
  ext n
  rw [PowerSeries.coeff_map, e6, coeff_eisenstein, coeff_E6]
  split <;> simp

theorem map_delta : PowerSeries.map (Rat.castHom ℂ) delta = qExpansion 1 discriminant := by
  rw [delta, map_mul, PowerSeries.map_C, map_inv₀, map_ofNat, map_sub,
    map_pow, map_e4, map_pow, map_e6, qExpansion_discriminant]

theorem map_euler {K F : Type*} [CommRing K] [CommRing F]
    (ι : K →+* F) (f : K⟦X⟧) :
    PowerSeries.map ι (euler f) = euler (PowerSeries.map ι f) := by
  ext n
  rw [PowerSeries.coeff_map, coeff_euler, map_mul, map_natCast, coeff_euler,
    PowerSeries.coeff_map]

theorem euler_e2 : euler e2 = PowerSeries.C (12 : ℚ)⁻¹ * (e2 ^ 2 - e4) := by
  apply PowerSeries.map_injective (Rat.castHom ℂ) (Rat.castHom ℂ).injective
  rw [map_euler, map_e2, map_mul, PowerSeries.map_C, map_inv₀, map_ofNat,
    map_sub, map_pow, map_e2, map_e4, euler_E2]

theorem euler_e4 : euler e4 = PowerSeries.C (3 : ℚ)⁻¹ * (e2 * e4 - e6) := by
  apply PowerSeries.map_injective (Rat.castHom ℂ) (Rat.castHom ℂ).injective
  rw [map_euler, map_e4, map_mul, PowerSeries.map_C, map_inv₀, map_ofNat,
    map_sub, map_mul, map_e2, map_e4, map_e6, euler_E4]

theorem euler_e6 : euler e6 = PowerSeries.C (2 : ℚ)⁻¹ * (e2 * e6 - e4 ^ 2) := by
  apply PowerSeries.map_injective (Rat.castHom ℂ) (Rat.castHom ℂ).injective
  rw [map_euler, map_e6, map_mul, PowerSeries.map_C, map_inv₀, map_ofNat,
    map_sub, map_mul, map_pow, map_e2, map_e6, map_e4, euler_E6]

theorem coeff_delta_zero : delta.coeff 0 = 0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, delta, map_mul, map_sub, map_pow, map_pow,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply e4,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply e6, e4, e6, coeff_eisenstein, coeff_eisenstein]
  norm_num

theorem coeff_delta_one : delta.coeff 1 = 1 := by
  apply (Rat.castHom ℂ).injective
  rw [← PowerSeries.coeff_map, map_delta, discriminant_qExpansion_coeff_one, map_one]

end Descent

open LaurentEuler
open scoped Differential

def P : LaurentSeries ℚ := e2
def Q : LaurentSeries ℚ := e4
def R : LaurentSeries ℚ := e6
def Δ : LaurentSeries ℚ := delta

theorem Q_ne_zero : Q ≠ 0 := by
  apply HahnSeries.ne_zero_of_coeff_ne_zero (g := ((0 : ℕ) : ℤ))
  rw [Q, LaurentSeries.coeff_coe_powerSeries, e4, coeff_eisenstein, ite_eq_left rfl]
  exact one_ne_zero

theorem R_ne_zero : R ≠ 0 := by
  apply HahnSeries.ne_zero_of_coeff_ne_zero (g := ((0 : ℕ) : ℤ))
  rw [R, LaurentSeries.coeff_coe_powerSeries, e6, coeff_eisenstein, ite_eq_left rfl]
  exact one_ne_zero

theorem delta_ne_zero : Δ ≠ 0 := by
  apply HahnSeries.ne_zero_of_coeff_ne_zero (g := ((1 : ℕ) : ℤ))
  rw [Δ, LaurentSeries.coeff_coe_powerSeries, coeff_delta_one]
  exact one_ne_zero

theorem theta_P : theta P = (P ^ 2 - Q) / 12 := by
  rw [P, Q, theta_coe_powerSeries]
  change (↑(euler e2) : LaurentSeries ℚ) = _
  rw [euler_e2, PowerSeries.coe_mul, PowerSeries.coe_C, PowerSeries.coe_sub, PowerSeries.coe_pow,
    map_inv₀, map_ofNat, div_eq_mul_inv, mul_comm]

theorem theta_Q : theta Q = (P * Q - R) / 3 := by
  rw [P, Q, R, theta_coe_powerSeries]
  change (↑(euler e4) : LaurentSeries ℚ) = _
  rw [euler_e4, PowerSeries.coe_mul, PowerSeries.coe_C, PowerSeries.coe_sub, PowerSeries.coe_mul,
    map_inv₀, map_ofNat, div_eq_mul_inv, mul_comm]

theorem theta_R : theta R = (P * R - Q ^ 2) / 2 := by
  rw [P, Q, R, theta_coe_powerSeries]
  change (↑(euler e6) : LaurentSeries ℚ) = _
  rw [euler_e6, PowerSeries.coe_mul, PowerSeries.coe_C, PowerSeries.coe_sub, PowerSeries.coe_mul,
    PowerSeries.coe_pow, map_inv₀, map_ofNat, div_eq_mul_inv, mul_comm]

theorem delta_eq : Δ = (Q ^ 3 - R ^ 2) / 1728 := by
  rw [Δ, Q, R, delta, PowerSeries.coe_mul, PowerSeries.coe_C, PowerSeries.coe_sub,
    PowerSeries.coe_pow, PowerSeries.coe_pow, map_inv₀, map_ofNat, div_eq_mul_inv, mul_comm]

theorem discriminant_relation : Q ^ 3 - R ^ 2 = 1728 * Δ := by
  let : CharZero (LaurentSeries ℚ) :=
    charZero_of_injective_algebraMap (algebraMap ℚ (LaurentSeries ℚ)).injective
  rw [delta_eq, mul_div_cancel₀ _ (by norm_num : (1728 : LaurentSeries ℚ) ≠ 0)]

theorem deriv_discriminant {L : Type*} [Field L] [CharZero L]
    {T : Derivation ℚ L L} {p q r : L}
    (hq : T q = (p * q - r) / 3) (hr : T r = (p * r - q ^ 2) / 2) :
    T ((q ^ 3 - r ^ 2) / 1728) = p * ((q ^ 3 - r ^ 2) / 1728) := by
  have h : T 1728 = 0 := T.map_natCast 1728
  rw [T.leibniz_div_const _ _ h, map_sub, T.leibniz_pow, T.leibniz_pow, hq, hr]
  norm_num [smul_eq_mul, nsmul_eq_mul]
  ring

theorem theta_delta : theta Δ = P * Δ := by
  have hl := (theta (K := ℚ)).leibniz
  let : CharZero (LaurentSeries ℚ) :=
    charZero_of_injective_algebraMap (algebraMap ℚ (LaurentSeries ℚ)).injective
  let T := ModularRiccati.ratDerivation (thetaLinear (K := ℚ)).toAddMonoidHom hl
  rw [delta_eq]
  exact deriv_discriminant (T := T) (p := P) (q := Q) (r := R) theta_Q theta_R

def j : LaurentSeries ℚ := Q ^ 3 / Δ
def M : LaurentSeries ℚ := theta j
def u : LaurentSeries ℚ := M⁻¹ * theta M / M

theorem M_formula : M = -(Q ^ 2 * R) / Δ := by
  have hl := (theta (K := ℚ)).leibniz
  let : CharZero (LaurentSeries ℚ) :=
    charZero_of_injective_algebraMap (algebraMap ℚ (LaurentSeries ℚ)).injective
  let T := ModularRiccati.ratDerivation (thetaLinear (K := ℚ)).toAddMonoidHom hl
  exact ModularRiccati.theta_j (θ := T) (P := P) (Q := Q) (R := R) (Δ := Δ)
    theta_Q theta_delta delta_ne_zero

theorem M_ne_zero : M ≠ 0 := by
  rw [M_formula]
  exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 Q_ne_zero) R_ne_zero))
    delta_ne_zero

theorem deriv_j :
    letI := normalized M
    j′ = 1 :=
  normalized_coordinate M_ne_zero

theorem riccati :
    letI := normalized M
    (2 * u′ + u ^ 2) * (j * (j - 1728)) ^ 2 = Polynomial.aeval j Riccati.potential :=
  (ModularRiccati.laurent_riccati_and_transcendental theta_P theta_Q theta_R theta_delta
    discriminant_relation Q_ne_zero R_ne_zero delta_ne_zero).1

theorem transcendental_u : Transcendental (IntermediateField.adjoin ℚ {j}) u :=
  ModularRiccati.laurent_transcendental theta_P theta_Q theta_R theta_delta
    discriminant_relation Q_ne_zero R_ne_zero delta_ne_zero

#print axioms eisenstein
#print axioms coeff_eisenstein
#print axioms e2
#print axioms e4
#print axioms e6
#print axioms delta
#print axioms map_e2
#print axioms map_e4
#print axioms map_e6
#print axioms map_delta
#print axioms map_euler
#print axioms euler_e2
#print axioms euler_e4
#print axioms euler_e6
#print axioms coeff_delta_zero
#print axioms coeff_delta_one
#print axioms P
#print axioms Q
#print axioms R
#print axioms Δ
#print axioms Q_ne_zero
#print axioms R_ne_zero
#print axioms delta_ne_zero
#print axioms theta_P
#print axioms theta_Q
#print axioms theta_R
#print axioms delta_eq
#print axioms discriminant_relation
#print axioms deriv_discriminant
#print axioms theta_delta
#print axioms j
#print axioms M
#print axioms u
#print axioms M_formula
#print axioms M_ne_zero
#print axioms deriv_j
#print axioms riccati
#print axioms transcendental_u

end DyadicNine.Ramanujan
end
