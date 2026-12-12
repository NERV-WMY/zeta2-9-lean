module

public import DyadicNine.Riccati
public import DyadicNine.Darboux
public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
From the polynomial obstruction to transcendence in a differential extension.
The coordinate j has derivative one, so it is automatically transcendental.
-/

@[expose] public noncomputable section
open Polynomial IntermediateField

namespace DyadicNine.Riccati

variable {L : Type*} [Field L] [CharZero L] {D : Derivation ℚ L L} {j u M : L}

theorem coord_transcendental (hd : D j = 1) : Transcendental ℚ j := by
  intro ha
  have hm := minpoly.aeval ℚ j
  have h := congrArg D hm
  rw [D.comp_aeval_eq, hd, smul_eq_mul, mul_one, map_zero] at h
  exact (minpoly.irreducible ha.isIntegral).separable.aeval_derivative_ne_zero hm h

theorem eval_mem (j : L) (P : ℚ[X]) : aeval j P ∈ adjoin ℚ {j} := by
  exact (mem_adjoin_simple_iff ℚ _).mpr ⟨P, 1, by rw [map_one, div_one]⟩

/-- Clear a denominator and cancel its common divisor with the numerator. -/
theorem exists_reduced {x : L} (hx : x ∈ adjoin ℚ {j}) :
    ∃ A B : ℚ[X], IsCoprime A B ∧ aeval j B ≠ 0 ∧ x * aeval j B = aeval j A := by
  by_cases hzero : x = 0
  · exact ⟨0, 1, isCoprime_one_right, by simp, by simp [hzero]⟩
  obtain ⟨r, s, he⟩ := (mem_adjoin_simple_iff ℚ _).mp hx
  have hs : aeval j s ≠ 0 := by
    intro h
    rw [h, div_zero] at he
    exact hzero he
  have heq := (eq_div_iff hs).mp he
  let g := EuclideanDomain.gcd r s
  obtain ⟨A, hA⟩ := EuclideanDomain.gcd_dvd_left r s
  obtain ⟨B, hB⟩ := EuclideanDomain.gcd_dvd_right r s
  change r = g * A at hA
  change s = g * B at hB
  have hne : aeval j g * aeval j B ≠ 0 := by rw [← map_mul, ← hB]; exact hs
  have hg : g ≠ 0 := by
    intro h
    exact left_ne_zero_of_mul hne (by rw [h, map_zero])
  refine ⟨A, B, ?_, right_ne_zero_of_mul hne, ?_⟩
  · refine ⟨EuclideanDomain.gcdA r s, EuclideanDomain.gcdB r s, ?_⟩
    apply mul_left_cancel₀ hg
    calc
      _ = r * EuclideanDomain.gcdA r s + s * EuclideanDomain.gcdB r s := by
        linear_combination -EuclideanDomain.gcdA r s * hA - EuclideanDomain.gcdB r s * hB
      _ = g * 1 := by rw [mul_one]; exact (EuclideanDomain.gcd_eq_gcd_ab r s).symm
  · apply mul_left_cancel₀ (left_ne_zero_of_mul hne)
    rw [mul_left_comm, ← map_mul, ← map_mul, ← hB, ← hA]
    exact heq

theorem deriv_mem (hd : D j = 1) {x : L} (hx : x ∈ adjoin ℚ {j}) :
    D x ∈ adjoin ℚ {j} := by
  obtain ⟨A, B, _, hn, h⟩ := exists_reduced hx
  have h' := congrArg D h
  simp only [D.leibniz, D.comp_aeval_eq, hd, smul_eq_mul, mul_one] at h'
  have he : D x = (aeval j A.derivative - x * aeval j B.derivative) / aeval j B := by
    apply (eq_div_iff hn).mpr
    linear_combination h'
  rw [he]
  exact div_mem (sub_mem (eval_mem _ _) (mul_mem hx (eval_mem _ _))) (eval_mem _ _)

theorem pole_mem (j : L) : j * (j - 1728) ∈ adjoin ℚ {j} := by
  have hj := mem_adjoin_simple_self ℚ j
  exact mul_mem hj (sub_mem hj (ofNat_mem _ 1728))

theorem pole_ne_zero (hd : D j = 1) : j * (j - 1728) ≠ 0 := by
  have ht := coord_transcendental hd
  intro hz
  apply mul_ne_zero (X_ne_zero : (X : ℚ[X]) ≠ 0) (X_sub_C_ne_zero 1728)
  apply (transcendental_iff_injective.mp ht)
  rw [map_mul, map_sub, aeval_C, aeval_X, map_ofNat, map_zero, hz]

theorem not_mem_adjoin (hd : D j = 1)
    (hR : (2 * D u + u^2) * (j * (j - 1728))^2 = aeval j potential) :
    u ∉ adjoin ℚ {j} := by
  intro hu
  obtain ⟨A, B, hcop, hn, h⟩ := exists_reduced (mul_mem hu (pole_mem j))
  have hb : B ≠ 0 := fun hB => hn (by rw [hB, map_zero])
  have h1728 : D 1728 = 0 := D.map_natCast 1728
  have h' := congrArg D h
  simp only [D.leibniz, D.comp_aeval_eq, map_sub, hd, h1728, smul_eq_mul,
    sub_zero, mul_one] at h'
  apply no_solution hcop hb
  unfold Equation
  apply (transcendental_iff_injective.mp (coord_transcendental hd))
  simp only [barX, euler, map_add, map_sub, map_mul, aeval_X, map_ofNat]
  rw [← h, ← hR, ← h']
  ring

/-- In a differential field with no primitive of 1/M, the logarithmic
derivative of M solving the given projective equation is transcendental. -/
theorem transcendental_log_derivative (hd : D j = 1) (hM : M ≠ 0)
    (hu : u = D M / M)
    (hR : (2 * D u + u^2) * (j * (j - 1728))^2 = aeval j potential)
    (hn : ¬ ∃ h : L, M * D h = 1) :
    Transcendental (adjoin ℚ {j}) u := by
  let K := adjoin ℚ {j}
  let : Differential L := ⟨D.restrictScalars ℤ⟩
  have hV : 2 * D u + u^2 ∈ K := by
    rw [(eq_div_iff (pow_ne_zero 2 (pole_ne_zero hd))).mpr hR]
    exact div_mem (eval_mem j _) (pow_mem (pole_mem _) _)
  intro ha
  have hs : ∀ x : K, D (algebraMap K L x) ∈ (algebraMap K L).range :=
    fun x => ⟨⟨_, deriv_mem hd x.property⟩, rfl⟩
  have hv : 2 * D u + u^2 ∈ (algebraMap K L).range := ⟨⟨_, hV⟩, rfl⟩
  obtain ⟨x, hx⟩ := Darboux.mem_range_of_isAlgebraic hs hM hu hv hn ha
  exact not_mem_adjoin hd hR (hx ▸ x.property : u ∈ K)

#print axioms coord_transcendental
#print axioms eval_mem
#print axioms exists_reduced
#print axioms deriv_mem
#print axioms pole_mem
#print axioms pole_ne_zero
#print axioms not_mem_adjoin
#print axioms transcendental_log_derivative

end DyadicNine.Riccati
end
