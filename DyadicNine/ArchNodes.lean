module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Ring

/-!
The unnormalized Lagrange basis in degree below d. Its squared volume
is the exponential of the sum over ordered pairs of distinct indices.
-/

@[expose] public noncomputable section
namespace DyadicNine.Arch

open Polynomial Finset Matrix Real
set_option maxHeartbeats 700000

variable {d : ℕ}

def nodal (β : Fin d → ℂ) (j : Fin d) : ℂ[X] :=
  ∏ k ∈ univ.erase j, (X - C (β k))

def full (β : Fin d → ℂ) : ℂ[X] := ∏ k, (X - C (β k))

def nodeMatrix (β : Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => (nodal β j).coeff i.val

def pairSum (β : Fin d → ℂ) : ℝ :=
  ∑ i : Fin d, ∑ j ∈ univ.erase i, log ‖β i - β j‖

theorem nodal_degree (β : Fin d → ℂ) (j : Fin d) : (nodal β j).natDegree < d := by
  have := j.isLt
  rw [nodal, natDegree_finsetProd_X_sub_C_eq_card, card_erase_of_mem (mem_univ _),
    card_univ, Fintype.card_fin]
  omega

theorem full_degree (β : Fin d → ℂ) : (full β).natDegree = d := by simp [full]

theorem full_monic (β : Fin d → ℂ) : (full β).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem nodal_eval (β : Fin d → ℂ) (i : Fin d) (z : ℂ) :
    (nodal β i).eval z = ∏ j ∈ univ.erase i, (z - β j) := by
  simp [nodal, eval_prod]

theorem full_eval (β : Fin d → ℂ) (z : ℂ) :
    (full β).eval z = ∏ j, (z - β j) := by simp [full, eval_prod]

theorem node_product (β : Fin d → ℂ) :
    Matrix.vandermonde β * nodeMatrix β =
      diagonal fun i => ∏ j ∈ univ.erase i, (β i - β j) := by
  ext i j
  have he : (Matrix.vandermonde β * nodeMatrix β) i j = (nodal β j).eval (β i) := by
    rw [eval_eq_sum_range' (nodal_degree β j), ← Fin.sum_univ_eq_sum_range, Matrix.mul_apply]
    refine sum_congr rfl fun k _ => ?_
    rw [vandermonde_apply, mul_comm]
    rfl
  rw [he, nodal_eval]
  by_cases h : i = j
  · subst j
    rw [diagonal_apply_eq]
  rw [diagonal_apply_ne _ h]
  exact prod_eq_zero (mem_erase.mpr ⟨h, mem_univ _⟩) (sub_self _)

theorem ordered_product (β : Fin d → ℂ) :
    (∏ i : Fin d, ∏ j ∈ univ.erase i, ‖β i - β j‖) =
      ‖(Matrix.vandermonde β).det‖^2 := by
  let w := fun i j : Fin d => if i < j then ‖β j - β i‖ else (1 : ℝ)
  have ht : ‖(Matrix.vandermonde β).det‖ = ∏ i, ∏ j, w i j := by
    rw [Matrix.det_vandermonde, norm_prod]
    refine prod_congr rfl fun i _ => ?_
    rw [norm_prod]
    change _ = ∏ j : Fin d, if i < j then ‖β j - β i‖ else (1 : ℝ)
    rw [← prod_filter]
    congr 1
    ext j
    simp
  rw [ht, sq]
  conv_rhs => rhs; rw [prod_comm]
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_mul_distrib, ← mul_prod_erase _ _ (mem_univ i)]
  simp only [show w i i = 1 by simp [w], one_mul]
  refine prod_congr rfl fun j hj => ?_
  rcases (mem_erase.mp hj).1.lt_or_gt with h | h
  · simp [w, h, h.not_gt]
  simp [w, h, h.not_gt, norm_sub_rev (β i) (β j)]

theorem square_volume (β : Fin d → ℂ) (hb : Function.Injective β) :
    ‖(nodeMatrix β).det‖^2 = exp (pairSum β) := by
  have hv : ‖(Matrix.vandermonde β).det‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hb)
  have he := congrArg (fun A => ‖Matrix.det A‖) (node_product β)
  rw [Matrix.det_mul, norm_mul, det_diagonal, norm_prod] at he
  simp_rw [norm_prod] at he
  rw [ordered_product, sq] at he
  rw [mul_left_cancel₀ hv he, ← ordered_product, pairSum, Real.exp_sum]
  refine prod_congr rfl fun i _ => ?_
  rw [Real.exp_sum]
  refine prod_congr rfl fun j hj => ?_
  exact (Real.exp_log (norm_pos_iff.mpr (sub_ne_zero.mpr (hb.ne (mem_erase.mp hj).1.symm)))).symm

#print axioms nodal_degree
#print axioms full_degree
#print axioms full_monic
#print axioms nodal_eval
#print axioms full_eval
#print axioms node_product
#print axioms ordered_product
#print axioms square_volume

end DyadicNine.Arch
end

