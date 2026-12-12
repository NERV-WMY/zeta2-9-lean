module

public import DyadicNine.DuplicationInduction
public import DyadicNine.Ramanujan
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
The exact duplication identities on the rational Fourier expansions.
-/

@[expose] public noncomputable section

namespace DyadicNine.Duplication

open PowerSeries
open scoped PowerSeries ArithmeticFunction.sigma
open Ramanujan (e2 e4 e6 eisenstein coeff_eisenstein)

def b : ℚ⟦X⟧ := 2 * twice e2 - e2

theorem eisenstein_initial (a : ℚ) (k : ℕ) : Initial (eisenstein a k) a (a * (1 + 2^k)) := by
  have hs : σ k 2 = 1 + 2^k := by
    have h := ArithmeticFunction.sigma_apply_prime_pow (k := k) (i := 1) Nat.prime_two
    simpa [Finset.sum_range_succ] using h
  unfold Initial
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [coeff_eisenstein, hs, ArithmeticFunction.sigma_one]

theorem init_e2 : Initial e2 (-24) (-72) := by
  simpa only [e2, show (-24 : ℚ) * (1+2^1) = -72 by norm_num] using eisenstein_initial (-24) 1

theorem init_e4 : Initial e4 240 2160 := by
  simpa only [e4, show (240 : ℚ) * (1+2^3) = 2160 by norm_num] using eisenstein_initial 240 3

theorem init_e6 : Initial e6 (-504) (-16632) := by
  simpa only [e6, show (-504 : ℚ) * (1+2^5) = -16632 by norm_num] using eisenstein_initial (-504) 5

theorem init_b : Initial b 24 24 := B_initial init_e2

theorem clear {a : ℚ} (ha : a ≠ 0) (f : ℚ⟦X⟧) :
    C a * (C a⁻¹ * f) = f := by
  rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul]

theorem euler_e2 : 12 * euler e2 = e2^2 - e4 := by
  change 12 * Ramanujan.euler e2 = _
  rw [Ramanujan.euler_e2]
  simpa only [map_ofNat] using clear (a := 12) (by norm_num) (e2^2 - e4)

theorem euler_e4 : 3 * euler e4 = e2*e4 - e6 := by
  change 3 * Ramanujan.euler e4 = _
  rw [Ramanujan.euler_e4]
  simpa only [map_ofNat] using clear (a := 3) (by norm_num) (e2*e4 - e6)

theorem euler_e6 : 2 * euler e6 = e2*e6 - e4^2 := by
  change 2 * Ramanujan.euler e6 = _
  rw [Ramanujan.euler_e6]
  simpa only [map_ofNat] using clear (a := 2) (by norm_num) (e2*e6 - e4^2)

theorem euler_twice_e2 : 6 * euler (twice e2) = (twice e2)^2 - twice e4 := by
  have h := congrArg twice euler_e2
  rw [map_mul, map_ofNat, map_sub, map_pow] at h
  rw [euler_twice]
  linear_combination h

theorem euler_twice_e4 : 3 * euler (twice e4) = 2*(twice e2 * twice e4 - twice e6) := by
  have h := congrArg twice euler_e4
  rw [map_mul, map_ofNat, map_sub, map_mul] at h
  rw [euler_twice]
  linear_combination 2*h

theorem euler_twice_e6 : euler (twice e6) = twice e2 * twice e6 - (twice e4)^2 := by
  have h := congrArg twice euler_e6
  rw [map_mul, map_ofNat, map_sub, map_mul, map_pow] at h
  rw [euler_twice]
  exact h

theorem combined {A : Type*} [CommRing A] (d : A →+ A)
    (hl : ∀ a b, d (a*b) = a*d b + b*d a)
    {B P Q R P₂ Q₂ R₂ : A} (h : B = 2*P₂-P)
    (hp : 12*d P = P^2-Q) (hp₂ : 6*d P₂ = P₂^2-Q₂)
    (hq : 3*d Q = P*Q-R) (hq₂ : 3*d Q₂ = 2*(P₂*Q₂-R₂))
    (hr : 2*d R = P*R-Q^2) (hr₂ : d R₂ = P₂*R₂-Q₂^2) :
    12*d (U B Q R) = (6*P-12*B)*U B Q R - 3*(4*B^2-Q)*V B Q Q₂ ∧
    6*d (V B Q Q₂) = 2*U B Q R + (2*P+7*B)*V B Q Q₂ - 2*W B Q R₂ ∧
    4*d (W B Q R₂) = 4*B*U B Q R + ((-9)*B^2+3*Q-2*V B Q Q₂)*V B Q Q₂ +
      2*(P+B)*W B Q R₂ := by
  let D : Derivation ℤ A A := Derivation.mk' d.toIntLinearMap hl
  have hd := deriv_B (D := D) (Q := Q) (Q₂ := Q₂) h hp hp₂
  exact ⟨deriv_U (R := R) hd hq hr, deriv_V (R := R) (R₂ := R₂) h hd hq hq₂,
    deriv_W (R := R) (R₂ := R₂) h hd hq hr₂⟩

set_option maxHeartbeats 600000 in
theorem identities :
    U b e4 e6 = 0 ∧ V b e4 (twice e4) = 0 ∧ W b e4 (twice e6) = 0 := by
  have h : b = 2 * twice e2 - e2 := rfl
  have hd := combined euler.toLinearMap.toAddMonoidHom (fun a t => euler.leibniz a t)
    (Q := e4) (Q₂ := twice e4) (R := e6) (R₂ := twice e6)
    h euler_e2 euler_twice_e2 euler_e4 euler_twice_e4 euler_e6 euler_twice_e6
  exact vanishing init_b.1 init_e2.1 init_e4.1 hd.1 hd.2.1 hd.2.2
    (start init_b init_e4 init_e6 (twice_initial init_e4) (twice_initial init_e6))

theorem cubic : e6 = 4*b^3 - 3*b*e4 := (sub_eq_zero.mp identities.1).symm

theorem doubled_four : 4 * twice e4 = 5*b^2 - e4 := by
  have h := identities.2.1
  unfold V at h
  linear_combination h

theorem doubled_six : 8 * twice e6 = 11*b^3 - 3*b*e4 := by
  have h := identities.2.2
  unfold W at h
  linear_combination h

#print axioms eisenstein_initial
#print axioms init_e2
#print axioms init_e4
#print axioms init_e6
#print axioms init_b
#print axioms clear
#print axioms euler_e2
#print axioms euler_e4
#print axioms euler_e6
#print axioms euler_twice_e2
#print axioms euler_twice_e4
#print axioms euler_twice_e6
#print axioms combined
#print axioms identities
#print axioms cubic
#print axioms doubled_four
#print axioms doubled_six

end DyadicNine.Duplication
end
