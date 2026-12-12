module

public import DyadicNine.LaurentBounds
public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Tactic.Ring

/-!
At a simple pole in q = r², a polynomial in the base coordinate
has order minus twice its degree.
-/

@[expose] public noncomputable section
namespace DyadicNine

open Polynomial
local notation "L" => LaurentSeries ℚ

variable {K : Type*} [Field K] [Algebra ℚ K] [Algebra K L]

theorem map_rat_C (a : ℚ) :
    algebraMap K L (algebraMap ℚ K a) = HahnSeries.C a := by
  rw [RingHom.map_rat_algebraMap, LaurentSeries.algebraMap_apply]

theorem poly_term {J : K} (hJ : ExactOrder (-2) (algebraMap K L J))
    {a : ℚ} (ha : a ≠ 0) (i : ℕ) :
    ExactOrder (-2*(i : ℤ)) (algebraMap K L (a • J^i)) := by
  rw [Algebra.smul_def, map_mul, map_rat_C, map_pow, show -2*(i : ℤ) = 0 + i*(-2) by ring]
  exact (exactOrder_rat ha).mul (hJ.pow i)

theorem poly_order {J : K} (hJ : ExactOrder (-2) (algebraMap K L J))
    {p : ℚ[X]} (hp : p ≠ 0) :
    ExactOrder (-2*(p.natDegree : ℤ)) (algebraMap K L (aeval J p)) := by
  have ht := poly_term hJ (show p.coeff p.natDegree ≠ 0 from leadingCoeff_ne_zero.mpr hp)
    p.natDegree
  rw [aeval_eq_sum_range, Finset.sum_range_succ, map_add, map_sum, add_comm,
    ← sub_neg_eq_add]
  apply ht.sub (m := -2*(p.natDegree : ℤ)+1) _ (by omega)
  apply AtLeast.neg
  apply AtLeast.sum
  intro i hi
  have h := Finset.mem_range.mp hi
  by_cases hz : p.coeff i = 0
  · rw [hz, zero_smul, map_zero]
    exact AtLeast.zero _
  exact (poly_term hJ hz i).lower.mono (by omega)

theorem order_of_poly_mem {J t : K} (hJ : ExactOrder (-2) (algebraMap K L J))
    (ht : t ∈ (aeval J : ℚ[X] →ₐ[ℚ] K).range) (hn : t ≠ 0) :
    ∃ n : ℤ, n ≤ 0 ∧ ExactOrder n (algebraMap K L t) := by
  obtain ⟨p, rfl⟩ := ht
  have hp : p ≠ 0 := fun h => hn (by rw [h, map_zero])
  exact ⟨-2*(p.natDegree : ℤ), by omega, poly_order hJ hp⟩

#print axioms map_rat_C
#print axioms poly_term
#print axioms poly_order
#print axioms order_of_poly_mem

end DyadicNine
end
