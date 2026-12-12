module

public import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
A differential-field criterion for an algebraic logarithmic derivative
satisfying a Riccati equation to belong to the base field.
-/

open Polynomial Differential

@[expose] public noncomputable section
namespace DyadicNine.Darboux

variable {K E : Type*} [Field K] [Field E]

section PolynomialAction
variable [Differential K]

/-- Twice the derivation on polynomials determined by the Riccati equation. -/
def transport (v : K) (p : K[X]) : K[X] :=
  C 2 * mapCoeffs p + (C v - X ^ 2) * derivative p

theorem derivative_mapCoeffs (p : K[X]) :
    derivative (mapCoeffs p) = mapCoeffs (derivative p) := by
  ext i
  simp [coeff_derivative, mul_comm]

theorem derivative_transport (v : K) (p : K[X]) :
    derivative (transport v p) = transport v (derivative p) - C 2 * X * derivative p := by
  unfold transport
  rw [derivative_add, derivative_C_mul, derivative_mapCoeffs, derivative_mul,
    derivative_sub, derivative_C, derivative_X_sq]
  ring

omit [Differential K] in
theorem coeff_euler (p : K[X]) (i : ℕ) :
    (X * derivative p).coeff i = (i : K) * p.coeff i := by
  cases i with
  | zero => simp
  | succ i => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]

/-- Adding the Euler term cancels the only possible coefficient above degree n. -/
theorem natDegree_corrected (v : K) (p : K[X]) :
    (transport v p + C (p.natDegree : K) * X * p).natDegree ≤ p.natDegree := by
  rw [show transport v p + C (p.natDegree : K) * X * p =
      C 2 * mapCoeffs p + C v * derivative p +
      X * (C (p.natDegree : K) * p - X * derivative p) by unfold transport; ring]
  refine natDegree_le_iff_coeff_eq_zero.mpr ?_
  intro j hj
  cases j with
  | zero => omega
  | succ i =>
    have hd := (natDegree_derivative_le p).trans (Nat.sub_le _ 1)
    rw [coeff_add, coeff_add, coeff_C_mul, coeff_mapCoeffs, coeff_eq_zero_of_natDegree_lt hj,
      map_zero, coeff_C_mul, coeff_eq_zero_of_natDegree_lt (hd.trans_lt hj),
      coeff_X_mul, coeff_sub, coeff_C_mul, coeff_euler]
    rcases (Nat.le_of_lt_succ hj).eq_or_lt with h | h
    · rw [h]
      ring
    · rw [coeff_eq_zero_of_natDegree_lt h]
      ring

variable [Algebra K E] [Differential E] [DifferentialAlgebra K E] {u : E} {v : K}

theorem aeval_transport (hv : algebraMap K E v = 2 * u′ + u ^ 2) (p : K[X]) :
    aeval u (transport v p) = 2 * (aeval u p)′ := by
  simp only [transport, map_add, map_mul, map_sub, map_pow, aeval_C, aeval_X,
    map_ofNat, hv, deriv_aeval_eq]
  ring

/-- The linear factor multiplying the minimal polynomial has slope minus its degree. -/
theorem transport_minpoly (hv : algebraMap K E v = 2 * u′ + u ^ 2) (ha : IsAlgebraic K u) :
    ∃ b : K, transport v (minpoly K u) =
      (C b - C ((minpoly K u).natDegree : K) * X) * minpoly K u := by
  let p := minpoly K u
  have hp : aeval u p = 0 := minpoly.aeval K u
  have hz : aeval u (transport v p + C (p.natDegree : K) * X * p) = 0 := by
    rw [map_add, aeval_transport hv, map_mul, hp, map_zero, mul_zero, mul_zero, add_zero]
  obtain ⟨q, hq⟩ := minpoly.dvd K u hz
  have hd : q.natDegree = 0 := by
    by_cases h : q = 0
    · rw [h, natDegree_zero]
    have hle := natDegree_corrected v p
    rw [hq, natDegree_mul (minpoly.ne_zero ha.isIntegral) h] at hle
    change p.natDegree + q.natDegree ≤ p.natDegree at hle
    omega
  refine ⟨q.coeff 0, ?_⟩
  rw [← eq_C_of_natDegree_eq_zero hd]
  change transport v p = (q - C (p.natDegree : K) * X) * p
  change transport v p + C (p.natDegree : K) * X * p = p * q at hq
  linear_combination hq

end PolynomialAction

section Quotient
variable [Differential E] [CharZero E]

theorem ratio_deriv {a b q u n : E} (ha : a ≠ 0)
    (h₁ : 2 * a′ - 2 * u * a = q * a)
    (h₂ : 2 * b′ - 4 * u * b - 2 * a = q * b - 2 * n * a) :
    (b / a)′ = u * (b / a) + (1 - n) := by
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp
  apply mul_left_cancel₀ (two_ne_zero : (2 : E) ≠ 0)
  linear_combination a * h₂ - b * h₁

theorem degree_one_of_no_primitive {r M u : E} {n : ℕ}
    (hM : M ≠ 0) (hu : u = M′ / M)
    (hn : ¬ ∃ h : E, M * h′ = 1) (hr : r′ = u * r + (1 - (n : E))) :
    n = 1 := by
  by_contra h
  have hc : 1 - (n : E) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm h)
  have hd : (1 - (n : E))′ = 0 := by simp
  apply hn
  refine ⟨(r / M) / (1 - (n : E)), ?_⟩
  rw [Derivation.leibniz_div_const _ _ _ hd, Derivation.leibniz_div,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hr, hu]
  field_simp
  ring

end Quotient

section Descent
variable [CharZero K] [CharZero E] [Algebra K E] [Differential E] {M u : E}

/-- Differentiate the polynomial identity twice at the simple root. -/
theorem minpoly_ratio [Differential K] [DifferentialAlgebra K E] {v : K}
    (hv : algebraMap K E v = 2 * u′ + u ^ 2) (ha : IsAlgebraic K u) :
    let p := minpoly K u
    let r := aeval u (derivative (derivative p)) / aeval u (derivative p)
    r′ = u * r + (1 - (p.natDegree : E)) := by
  obtain ⟨b, hb⟩ := transport_minpoly hv ha
  let p := minpoly K u
  have hp : aeval u p = 0 := minpoly.aeval K u
  have hd : aeval u (derivative p) ≠ 0 :=
    (minpoly.irreducible ha.isIntegral).separable.aeval_derivative_ne_zero hp
  change transport v p = (C b - C (p.natDegree : K) * X) * p at hb
  have h₁ := congrArg (fun f : K[X] => aeval u (derivative f)) hb
  have h₂ := congrArg (fun f : K[X] => aeval u (derivative (derivative f))) hb
  simp only [derivative_transport, derivative_sub, derivative_add, derivative_mul,
    derivative_C, derivative_X, derivative_zero, derivative_one] at h₁ h₂
  simp only [map_zero, map_one, map_mul, map_add, map_sub,
    aeval_transport hv, aeval_C, aeval_X, map_ofNat, map_natCast, hp] at h₁ h₂
  apply ratio_deriv (q := algebraMap K E b - (p.natDegree : E) * u) hd
  · linear_combination h₁
  · linear_combination h₂

/-- Descent for a differential extension. -/
theorem mem_range_of_differentialAlgebra [Differential K] [DifferentialAlgebra K E]
    (hM : M ≠ 0) (hu : u = M′ / M)
    (hv : 2 * u′ + u ^ 2 ∈ (algebraMap K E).range)
    (hn : ¬ ∃ h : E, M * h′ = 1) (ha : IsAlgebraic K u) :
    u ∈ (algebraMap K E).range := by
  obtain ⟨v, hv⟩ := hv
  rw [← minpoly.natDegree_eq_one_iff]
  exact degree_one_of_no_primitive hM hu hn (minpoly_ratio hv ha)

/-- It suffices that the derivation on E preserve the image of K. -/
theorem mem_range_of_isAlgebraic
    (hs : ∀ x : K, (algebraMap K E x)′ ∈ (algebraMap K E).range)
    (hM : M ≠ 0) (hu : u = M′ / M)
    (hv : 2 * u′ + u ^ 2 ∈ (algebraMap K E).range)
    (hn : ¬ ∃ h : E, M * h′ = 1) (ha : IsAlgebraic K u) :
    u ∈ (algebraMap K E).range := by
  have hs' : ∀ x : K, ∃ y : K, algebraMap K E y = (algebraMap K E x)′ := hs
  choose d hd using hs'
  have hi := (algebraMap K E).injective
  let f : K →+ K := {
    toFun := d
    map_zero' := hi (by simp only [hd, map_zero])
    map_add' := fun a b => hi (by simp only [hd, map_add]) }
  let : Differential K := ⟨Derivation.mk' f.toIntLinearMap (by
    intro a b
    change d (a * b) = a • d b + b • d a
    apply hi
    simp only [smul_eq_mul, hd, map_add, map_mul, Derivation.leibniz])⟩
  let : DifferentialAlgebra K E := ⟨fun x => (hd x).symm⟩
  exact mem_range_of_differentialAlgebra hM hu hv hn ha

end Descent

#print axioms derivative_mapCoeffs
#print axioms derivative_transport
#print axioms coeff_euler
#print axioms natDegree_corrected
#print axioms aeval_transport
#print axioms transport_minpoly
#print axioms ratio_deriv
#print axioms degree_one_of_no_primitive
#print axioms minpoly_ratio
#print axioms mem_range_of_differentialAlgebra
#print axioms mem_range_of_isAlgebraic

end DyadicNine.Darboux
end
