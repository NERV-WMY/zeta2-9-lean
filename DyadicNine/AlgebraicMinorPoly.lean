module

public import Mathlib.Algebra.Polynomial.Degree.Domain
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
The algebraic columns multiplied by x^(b-1) are ordinary polynomials.
Order the columns by k, then a. Select the low endpoint when a = 0,
and the high endpoint when a = 1 or 2.
-/

@[expose] public noncomputable section
namespace DyadicNine.AlgebraicMinor

open Polynomial
abbrev Index (b : ℕ) := Fin 3 × Fin b
abbrev Size (b : ℕ) := Fin (3*b)

variable {b : ℕ}

def low (i : Index b) := b - 1 - i.2.val + i.1.val

def lin : ℚ[X] := C 256 * X + C 1

def poly (i : Index b) : ℚ[X] := X^(low i) * lin^(3*i.2.val)

theorem lin_pow_degree (n : ℕ) : (lin^n).natDegree = n := by
  rw [lin, natDegree_pow, natDegree_linear (by norm_num : (256:ℚ) ≠ 0), mul_one]

theorem poly_degree_le (i : Index b) : (poly i).natDegree ≤ 3*i.2.val + low i := by
  rw [poly]
  exact natDegree_mul_le.trans (by rw [natDegree_X_pow, lin_pow_degree, add_comm])

theorem poly_degree_lt (i : Index b) : (poly i).natDegree < 3*b := by
  apply lt_of_le_of_lt (poly_degree_le i)
  unfold low
  omega

theorem low_coeff (i : Index b) : (poly i).coeff (low i) = 1 := by
  rw [poly, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, ← constantCoeff_apply,
    map_pow]
  simp [lin]

theorem high_coeff (i : Index b) :
    (poly i).coeff (3*i.2.val + low i) = 256^(3*i.2.val) := by
  rw [poly, coeff_X_pow_mul]
  calc
    _ = (lin^(3*i.2.val)).leadingCoeff := by rw [leadingCoeff, lin_pow_degree]
    _ = _ := by rw [leadingCoeff_pow, lin, leadingCoeff_linear (by norm_num : (256:ℚ) ≠ 0)]

def key (i : Index b) : Size b := ⟨3*i.2.val + i.1.val, by omega⟩

def pivot (i : Index b) : Size b :=
  ⟨if i.1.val = 0 then b - 1 - i.2.val else b - 1 + 2*i.2.val + i.1.val,
    by split <;> omega⟩

theorem key_bijective (b : ℕ) : Function.Bijective (key (b := b)) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp [Index, Size]⟩
  intro i j hij
  have h := congrArg Fin.val hij
  simp only [key] at h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem pivot_bijective (b : ℕ) : Function.Bijective (pivot (b := b)) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp [Index, Size]⟩
  intro i j hij
  have h := congrArg Fin.val hij
  simp only [pivot] at h
  split_ifs at h <;> exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

def keyEquiv (b : ℕ) : Index b ≃ Size b := Equiv.ofBijective key (key_bijective b)
def pivotEquiv (b : ℕ) : Index b ≃ Size b := Equiv.ofBijective pivot (pivot_bijective b)

theorem below (i j : Index b) (h : key j < key i) :
    (poly j).coeff (pivot i).val = 0 := by
  change 3*j.2.val + j.1.val < 3*i.2.val + i.1.val at h
  by_cases hi : i.1.val = 0
  · rw [poly, coeff_X_pow_mul', ite_eq_right]
    simp only [pivot, ite_eq_left hi, low]
    omega
  · apply coeff_eq_zero_of_natDegree_lt
    apply lt_of_le_of_lt (poly_degree_le j)
    simp only [pivot, ite_eq_right hi, low]
    omega

theorem diagonal (i : Index b) :
    (poly i).coeff (pivot i).val = if i.1.val = 0 then 1 else 256^(3*i.2.val) := by
  by_cases hi : i.1.val = 0
  · rw [ite_eq_left hi, show (pivot i).val = low i by simp [pivot, low, hi], low_coeff]
  · rw [ite_eq_right hi, show (pivot i).val = 3*i.2.val + low i by
      simp only [pivot, ite_eq_right hi, low]; omega, high_coeff]

def coefficients (b : ℕ) : Matrix (Size b) (Size b) ℚ :=
  Matrix.of fun m n => (poly (finProdFinEquiv.symm n)).coeff m.val

def ordered (b : ℕ) : Matrix (Size b) (Size b) ℚ :=
  (coefficients b).submatrix ((keyEquiv b).symm.trans (pivotEquiv b))
    ((keyEquiv b).symm.trans finProdFinEquiv)

theorem ordered_apply (i j : Index b) :
    ordered b (keyEquiv b i) (keyEquiv b j) = (poly j).coeff (pivot i).val := by
  simp only [ordered, coefficients, Matrix.submatrix_apply, Matrix.of_apply, Equiv.trans_apply,
    Equiv.symm_apply_apply]
  rfl

theorem upper (b : ℕ) : (ordered b).IsUpperTriangular := by
  intro m n h
  obtain ⟨i, rfl⟩ := (keyEquiv b).surjective m
  obtain ⟨j, rfl⟩ := (keyEquiv b).surjective n
  rw [ordered_apply]
  exact below i j h

theorem triple (k : Fin b) : (∏ a : Fin 3, (poly (a,k)).coeff (pivot (a,k)).val) =
    (2 : ℚ)^(48*k.val) := by
  rw [Fin.prod_univ_three, diagonal, diagonal, diagonal]
  change 1 * (256:ℚ)^(3*k.val) * 256^(3*k.val) = _
  rw [one_mul, ← pow_add, show (256:ℚ) = 2^8 by norm_num, ← pow_mul]
  congr 1
  omega

theorem ordered_det (b : ℕ) : (ordered b).det = (2:ℚ)^(24*b*(b-1)) := by
  rw [Matrix.det_of_isUpperTriangular (upper b)]
  calc
    _ = ∏ i : Index b, (poly i).coeff (pivot i).val := by
      apply Fintype.prod_equiv (keyEquiv b).symm
      intro n
      obtain ⟨i,rfl⟩ := (keyEquiv b).surjective n
      rw [Equiv.symm_apply_apply, ordered_apply]
    _ = ∏ k : Fin b, (2:ℚ)^(48*k.val) := by
      rw [Fintype.prod_prod_type_right]
      exact Finset.prod_congr rfl fun k _ => triple k
    _ = _ := by
      rw [Fin.prod_univ_eq_prod_range (fun k => (2:ℚ)^(48*k)), Finset.prod_pow_eq_pow_sum,
        ← Finset.mul_sum, mul_assoc 24 b _, ← Finset.sum_range_id_mul_two]
      congr 1
      ring

theorem abs_det_coefficients (b : ℕ) : |(coefficients b).det| = (2:ℚ)^(24*b*(b-1)) := by
  have h : |(ordered b).det| = |(coefficients b).det| :=
    Matrix.abs_det_submatrix_equiv_equiv _ _ _
  rw [← h, ordered_det, abs_of_nonneg (pow_nonneg (by norm_num) _)]

#print axioms lin_pow_degree
#print axioms poly_degree_le
#print axioms poly_degree_lt
#print axioms low_coeff
#print axioms high_coeff
#print axioms key_bijective
#print axioms pivot_bijective
#print axioms below
#print axioms diagonal
#print axioms ordered_apply
#print axioms upper
#print axioms triple
#print axioms ordered_det
#print axioms abs_det_coefficients

end DyadicNine.AlgebraicMinor
end
