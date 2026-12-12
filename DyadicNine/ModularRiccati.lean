module

public import DyadicNine.RiccatiField
public import DyadicNine.LaurentEuler
public import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
The projective equation in the j coordinate from the Ramanujan system.
The inputs P, Q, R and Δ stand for E₂, E₄, E₆ and the discriminant.
The Laurent specialization uses the Euler derivation and the obstruction
at exponent zero.
-/

@[expose] public noncomputable section
namespace DyadicNine.ModularRiccati

open Polynomial IntermediateField

variable {L : Type*} [Field L] [CharZero L]
variable {θ : Derivation ℚ L L} {P Q R Δ : L}

theorem theta_j (h4 : θ Q = (P * Q - R) / 3) (hd : θ Δ = P * Δ)
    (hΔ : Δ ≠ 0) : θ (Q ^ 3 / Δ) = -(Q ^ 2 * R) / Δ := by
  rw [θ.leibniz_div, θ.leibniz_pow, h4, hd]
  norm_num [smul_eq_mul, nsmul_eq_mul]
  field_simp
  ring

theorem theta_j_ne_zero (h4 : θ Q = (P * Q - R) / 3) (hd : θ Δ = P * Δ)
    (hQ : Q ≠ 0) (hR : R ≠ 0) (hΔ : Δ ≠ 0) : θ (Q ^ 3 / Δ) ≠ 0 := by
  rw [theta_j h4 hd hΔ]
  exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hQ) hR)) hΔ

omit [CharZero L] in
theorem j_sub (he : Q ^ 3 - R ^ 2 = 1728 * Δ) (hΔ : Δ ≠ 0) :
    Q ^ 3 / Δ - 1728 = R ^ 2 / Δ := by
  rw [div_sub' hΔ, mul_comm Δ, ← he, sub_sub_cancel]

/-- The logarithmic derivative of M in the q coordinate. -/
def velocity (P Q R : L) : L :=
  (P * Q * R - 4 * R ^ 2 - 3 * Q ^ 3) / (6 * Q * R)

theorem theta_M (h4 : θ Q = (P * Q - R) / 3) (h6 : θ R = (P * R - Q ^ 2) / 2)
    (hd : θ Δ = P * Δ) (hQ : Q ≠ 0) (hR : R ≠ 0) (hΔ : Δ ≠ 0) :
    θ (θ (Q ^ 3 / Δ)) = θ (Q ^ 3 / Δ) * velocity P Q R := by
  rw [theta_j h4 hd hΔ, θ.leibniz_div, map_neg, θ.leibniz, θ.leibniz_pow, h4, h6, hd]
  norm_num [velocity, smul_eq_mul, nsmul_eq_mul]
  field_simp
  ring

/-- The E₂ terms cancel in the projective combination. -/
theorem velocity_identity (h2 : θ P = (P ^ 2 - Q) / 12)
    (h4 : θ Q = (P * Q - R) / 3) (h6 : θ R = (P * R - Q ^ 2) / 2)
    (hQ : Q ≠ 0) (hR : R ≠ 0) :
    2 * θ (velocity P Q R) - velocity P Q R ^ 2 =
      (-32 * R ^ 4 - 27 * Q ^ 6 + 23 * Q ^ 3 * R ^ 2) / (6 * Q * R) ^ 2 := by
  have h₃ : θ 3 = 0 := θ.map_natCast 3
  have h₄ : θ 4 = 0 := θ.map_natCast 4
  have h₆ : θ 6 = 0 := θ.map_natCast 6
  simp only [velocity, θ.leibniz_div, θ.leibniz, map_sub, θ.leibniz_pow, h2, h4, h6,
    h₃, h₄, h₆, smul_eq_mul, nsmul_eq_mul]
  norm_num
  field_simp
  ring

/-- Transfer the projective combination to differentiation with respect to j. -/
theorem change_variable {M v : L} (hM : M ≠ 0) (hv : θ M = M * v) :
    let D := M⁻¹ • θ
    let u := D M / M
    2 * D u + u ^ 2 = (2 * θ v - v ^ 2) / M ^ 2 := by
  change 2 * (M⁻¹ * θ ((M⁻¹ * θ M) / M)) + ((M⁻¹ * θ M) / M) ^ 2 = _
  rw [hv, inv_mul_cancel_left₀ hM, θ.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, hv]
  field_simp
  ring

theorem potential_eval (j : L) :
    aeval j Riccati.potential =
      -8 / 9 * (j - 1728) ^ 2 - 3 / 4 * j ^ 2 + 23 / 36 * j * (j - 1728) := by
  simp only [Riccati.potential, Riccati.barX, map_add, map_mul, map_sub, aeval_X, aeval_C,
    map_div₀, map_neg, map_ofNat]
  ring

/-- The cleared identity in the normalization of Riccati.transcendental_log_derivative. -/
theorem riccati (h2 : θ P = (P ^ 2 - Q) / 12)
    (h4 : θ Q = (P * Q - R) / 3) (h6 : θ R = (P * R - Q ^ 2) / 2)
    (hd : θ Δ = P * Δ) (he : Q ^ 3 - R ^ 2 = 1728 * Δ)
    (hQ : Q ≠ 0) (hR : R ≠ 0) (hΔ : Δ ≠ 0) :
    let j := Q ^ 3 / Δ
    let M := θ j
    let D := M⁻¹ • θ
    let u := D M / M
    (2 * D u + u ^ 2) * (j * (j - 1728)) ^ 2 = aeval j Riccati.potential := by
  have hM := theta_j_ne_zero h4 hd hQ hR hΔ
  have hv := theta_M h4 h6 hd hQ hR hΔ
  dsimp only
  rw [change_variable hM hv, velocity_identity h2 h4 h6 hQ hR, potential_eval,
    j_sub he hΔ, theta_j h4 hd hΔ]
  field_simp
  ring

theorem transcendental_of_no_primitive (h2 : θ P = (P ^ 2 - Q) / 12)
    (h4 : θ Q = (P * Q - R) / 3) (h6 : θ R = (P * R - Q ^ 2) / 2)
    (hd : θ Δ = P * Δ) (he : Q ^ 3 - R ^ 2 = 1728 * Δ)
    (hQ : Q ≠ 0) (hR : R ≠ 0) (hΔ : Δ ≠ 0) (hn : ∀ f, θ f ≠ 1) :
    let j := Q ^ 3 / Δ
    let M := θ j
    let D := M⁻¹ • θ
    Transcendental (adjoin ℚ {j}) (D M / M) := by
  let j := Q ^ 3 / Δ
  let M := θ j
  let D := M⁻¹ • θ
  have hM : M ≠ 0 := theta_j_ne_zero h4 hd hQ hR hΔ
  have hj : D j = 1 := inv_mul_cancel₀ hM
  refine Riccati.transcendental_log_derivative hj hM rfl
    (riccati h2 h4 h6 hd he hQ hR hΔ) ?_
  rintro ⟨f, hf⟩
  change M * (M⁻¹ * θ f) = 1 at hf
  rw [mul_inv_cancel_left₀ hM] at hf
  exact hn f hf

/-- Use the rational scalar action on a characteristic zero field. -/
def ratDerivation (T : L →+ L) (h : ∀ x y, T (x * y) = x * T y + y * T x) :
    Derivation ℚ L L :=
  Derivation.mk' T.toRatLinearMap h

/-- The evaluation and transcendence conclusions agree for any presentation
    of the rational algebra structure on the field. -/
theorem with_rat_algebra {j u V : L}
    (hr : V = aeval j Riccati.potential) (ht : Transcendental (adjoin ℚ {j}) u)
    (A : Algebra ℚ L) :
    letI := A
    V = aeval j Riccati.potential ∧ Transcendental (adjoin ℚ {j}) u := by
  have hA : A = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  rw [hA]
  exact ⟨hr, ht⟩

section Laurent

open LaurentEuler
open scoped Differential

variable {P Q R Δ : LaurentSeries ℚ}

theorem laurent_riccati_and_transcendental (h2 : theta P = (P ^ 2 - Q) / 12)
    (h4 : theta Q = (P * Q - R) / 3) (h6 : theta R = (P * R - Q ^ 2) / 2)
    (hd : theta Δ = P * Δ) (he : Q ^ 3 - R ^ 2 = 1728 * Δ)
    (hQ : Q ≠ 0) (hR : R ≠ 0) (hΔ : Δ ≠ 0) :
    let j := Q ^ 3 / Δ
    let M := theta j
    letI := normalized M
    let u := M′ / M
    (2 * u′ + u ^ 2) * (j * (j - 1728)) ^ 2 = aeval j Riccati.potential ∧
      Transcendental (adjoin ℚ {j}) u := by
  let alg := (inferInstance : Algebra ℚ (LaurentSeries ℚ))
  let : CharZero (LaurentSeries ℚ) :=
    charZero_of_injective_algebraMap (algebraMap ℚ (LaurentSeries ℚ)).injective
  let T := ratDerivation (thetaLinear (K := ℚ)).toAddMonoidHom (theta (K := ℚ)).leibniz
  have hr := riccati (θ := T) (P := P) (Q := Q) (R := R) (Δ := Δ) h2 h4 h6 hd he hQ hR hΔ
  have ht := transcendental_of_no_primitive (θ := T) (P := P) (Q := Q) (R := R) (Δ := Δ)
    h2 h4 h6 hd he hQ hR hΔ theta_ne_one
  exact with_rat_algebra (j := Q ^ 3 / Δ) hr ht alg

theorem laurent_transcendental (h2 : theta P = (P ^ 2 - Q) / 12)
    (h4 : theta Q = (P * Q - R) / 3) (h6 : theta R = (P * R - Q ^ 2) / 2)
    (hd : theta Δ = P * Δ) (he : Q ^ 3 - R ^ 2 = 1728 * Δ)
    (hQ : Q ≠ 0) (hR : R ≠ 0) (hΔ : Δ ≠ 0) :
    let j := Q ^ 3 / Δ
    let M := theta j
    letI := normalized M
    Transcendental (adjoin ℚ {j}) (M′ / M) :=
  (laurent_riccati_and_transcendental h2 h4 h6 hd he hQ hR hΔ).2

end Laurent

#print axioms theta_j
#print axioms theta_j_ne_zero
#print axioms j_sub
#print axioms velocity
#print axioms theta_M
#print axioms velocity_identity
#print axioms change_variable
#print axioms potential_eval
#print axioms riccati
#print axioms transcendental_of_no_primitive
#print axioms ratDerivation
#print axioms with_rat_algebra
#print axioms laurent_riccati_and_transcendental
#print axioms laurent_transcendental

end DyadicNine.ModularRiccati
end
