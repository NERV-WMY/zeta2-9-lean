module

public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
The differential equations satisfied by the three differences in the
level-two modular identities. All equations are cleared over the integers.
-/

@[expose] public noncomputable section

namespace DyadicNine.Duplication

variable {A : Type*} [CommRing A]

def U (B Q R : A) := 4 * B^3 - 3 * B * Q - R
def V (B Q Q₂ : A) := 4 * Q₂ - 5 * B^2 + Q
def W (B Q R₂ : A) := 8 * R₂ - 11 * B^3 + 3 * B * Q

variable {D : Derivation ℤ A A} {B P Q R P₂ Q₂ R₂ : A}

theorem deriv_B (hB : B = 2 * P₂ - P)
    (hp : 12 * D P = P^2-Q) (hp₂ : 6 * D P₂ = P₂^2-Q₂) :
    12 * D B = 2*P*B - 4*B^2 + 2*Q - V B Q Q₂ := by
  subst B
  unfold V
  rw [map_sub, Derivation.leibniz, show D 2 = 0 from D.map_natCast 2,
    smul_eq_mul, smul_eq_mul]
  linear_combination 4 * hp₂ - hp

theorem deriv_U (hb : 12 * D B = 2*P*B - 4*B^2 + 2*Q - V B Q Q₂)
    (hq : 3 * D Q = P*Q-R) (hr : 2 * D R = P*R-Q^2) :
    12 * D (U B Q R) =
      (6*P-12*B)*U B Q R - 3*(4*B^2-Q)*V B Q Q₂ := by
  unfold U
  simp only [map_sub, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul,
    nsmul_eq_mul, show D 4 = 0 from D.map_natCast 4, show D 3 = 0 from D.map_natCast 3]
  norm_num
  linear_combination (12*B^2-3*Q)*hb - 12*B*hq - 6*hr

theorem deriv_V (hB : B = 2 * P₂ - P)
    (hb : 12 * D B = 2*P*B - 4*B^2 + 2*Q - V B Q Q₂)
    (hq : 3 * D Q = P*Q-R) (hq₂ : 3 * D Q₂ = 2*(P₂*Q₂-R₂)) :
    6 * D (V B Q Q₂) =
      2*U B Q R + (2*P+7*B)*V B Q Q₂ - 2*W B Q R₂ := by
  unfold U V W
  unfold V at hb
  simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul,
    nsmul_eq_mul, show D 4 = 0 from D.map_natCast 4, show D 5 = 0 from D.map_natCast 5]
  norm_num
  subst B
  linear_combination 8*hq₂ - 5*(2*P₂-P)*hb + 2*hq

theorem deriv_W (hB : B = 2 * P₂ - P)
    (hb : 12 * D B = 2*P*B - 4*B^2 + 2*Q - V B Q Q₂)
    (hq : 3 * D Q = P*Q-R) (hr₂ : D R₂ = P₂*R₂-Q₂^2) :
    4 * D (W B Q R₂) =
      4*B*U B Q R + ((-9)*B^2+3*Q-2*V B Q Q₂)*V B Q Q₂ +
        2*(P+B)*W B Q R₂ := by
  unfold U V W
  unfold V at hb
  simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul,
    nsmul_eq_mul, show D 8 = 0 from D.map_natCast 8, show D 11 = 0 from D.map_natCast 11,
    show D 3 = 0 from D.map_natCast 3]
  norm_num
  subst B
  linear_combination 32*hr₂ + (-11*(2*P₂-P)^2+Q)*hb + 4*(2*P₂-P)*hq

/-- The coefficient matrix is invertible at all integral exponents above two. -/
theorem coefficient_kernel {x u v w : ℚ} (hx : 2 < x)
    (h1 : 12*(x*u) = (-6)*u-9*v)
    (h2 : 6*(x*v) = 2*u+9*v-2*w)
    (h3 : 4*(x*w) = 4*u+(-6)*v+4*w) :
    u = 0 ∧ v = 0 ∧ w = 0 := by
  have he : w = (4*x^2-4*x-2)*u := by
    linear_combination (1/2)*h2 + (3-2*x)/6*h1
  have hz : (x-2)*(2*x^2)*u = 0 := by
    linear_combination h3/8 - h1/12 - (x-1)/2*he
  have hpos : (x-2)*(2*x^2) ≠ 0 :=
    (mul_pos (sub_pos.mpr hx) (by nlinarith)).ne'
  have hu := (mul_eq_zero.mp hz).resolve_left hpos
  rw [hu] at he h1
  exact ⟨hu, by linarith only [h1], by simpa only [mul_zero] using he⟩

#print axioms deriv_B
#print axioms deriv_U
#print axioms deriv_V
#print axioms deriv_W
#print axioms coefficient_kernel

end DyadicNine.Duplication
end
