module

public import DyadicNine.CoordinateOrders
public import DyadicNine.ConnectionSeries
public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
The two diagonal blocks of the twelve-map determinant.
Indices are raw basis vectors on rows and evaluations on columns.
-/

@[expose] public noncomputable section
namespace DyadicNine

open JetConnection Polynomial LevelTwo LaurentSign
local notation "L" => LaurentSeries ℚ
attribute [local instance] LevelTwo.charL

theorem ExactOrder.prod {ι : Type*} (s : Finset ι) (f : ι → L) (n : ι → ℤ)
    (h : ∀ i ∈ s, ExactOrder (n i) (f i)) :
    ExactOrder (∑ i ∈ s, n i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ExactOrder]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

namespace DoubleParameter

def cubicBlock (x₀ x₁ x₂ : L) : Matrix (Fin 3) (Fin 3) L :=
  Matrix.of fun i => ![x₀^i.val, x₂^i.val - x₁^i.val, x₁^i.val]

theorem cubicBlock_det (x₀ x₁ x₂ : L) :
    (cubicBlock x₀ x₁ x₂).det = -((x₁-x₀)*(x₂-x₀)*(x₂-x₁)) := by
  rw [Matrix.det_fin_three]
  norm_num [cubicBlock]
  ring

theorem cubicBlock_order :
    ExactOrder (-3) (cubicBlock (dbl x) (dual x) (sign (dual x))).det := by
  rw [cubicBlock_det, ExactOrder, HahnSeries.orderTop_neg]
  exact (ord_diff₁₀.mul ord_diff₂₀).mul ord_diff₂₁

def jetBlock : Matrix (Fin 9) (Fin 9) L :=
  Matrix.of fun i j => jet (K := base) b₄ H z j.val (X ^ i.val)

theorem jetBlock_lower : jetBlock.IsLowerTriangular := by
  intro i j hij
  change i.val < j.val at hij
  change jet (K := base) b₄ H z j.val (X ^ i.val) = 0
  rw [jet_apply, iterate_derivative_eq_zero (by rw [natDegree_X_pow]; exact hij :
    (X ^ i.val : base[X]).natDegree < j.val), map_zero, mul_zero]

theorem jetBlock_diagonal (i : Fin 9) :
    jetBlock i i = b₄ * H ^ i.val / (denom i.val : L) * (i.val.factorial : L) := by
  change jet (K := base) b₄ H z i.val (X ^ i.val) = _
  rw [jet_apply, iterate_derivative_X_pow_eq_C_mul, Nat.sub_self, pow_zero, mul_one,
    Nat.descFactorial_self, aeval_C, map_natCast]
  rfl

theorem jetBlock_entry_order (i : Fin 9) :
    ExactOrder (-8 - 2*(i.val : ℤ)) (jetBlock i i) := by
  rw [jetBlock_diagonal]
  have h := ((ord_b₄.mul (ord_H.pow i.val)).div
    (exactOrder_nat (denom_pos (n := i.val) (by omega)).ne')).mul
      (exactOrder_nat (Nat.factorial_ne_zero i.val))
  convert h using 1
  ring

theorem jetBlock_order : ExactOrder (-144) jetBlock.det := by
  rw [Matrix.det_of_isLowerTriangular _ jetBlock_lower]
  have h := ExactOrder.prod Finset.univ (fun i => jetBlock i i)
    (fun i => -8 - 2*(i.val : ℤ)) (fun i _ => jetBlock_entry_order i)
  have he : (∑ i : Fin 9, (-8 - 2*(i.val : ℤ))) = -144 := by
    norm_num [Fin.sum_univ_succ]
  rw [he] at h
  exact h

theorem block_order (C : Matrix (Fin 9) (Fin 3) L) :
    ExactOrder (-147) (Matrix.fromBlocks (cubicBlock (dbl x) (dual x) (sign (dual x)))
      0 C jetBlock).det := by
  rw [Matrix.det_fromBlocks_zero₁₂]
  exact cubicBlock_order.mul jetBlock_order

end DoubleParameter

#print axioms ExactOrder.prod
#print axioms DoubleParameter.cubicBlock_det
#print axioms DoubleParameter.cubicBlock_order
#print axioms DoubleParameter.jetBlock_lower
#print axioms DoubleParameter.jetBlock_diagonal
#print axioms DoubleParameter.jetBlock_entry_order
#print axioms DoubleParameter.jetBlock_order
#print axioms DoubleParameter.block_order

end DyadicNine
end
