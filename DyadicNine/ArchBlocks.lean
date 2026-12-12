module

public import DyadicNine.ArchData
public import DyadicNine.ArchNodes
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

/-!
Append twelve monic polynomials to each of the three longer blocks.
The resulting transformation has the same determinant in every block.
-/

@[expose] public noncomputable section
namespace DyadicNine.Arch

open Polynomial Finset Matrix DoubleParameter Real
set_option maxHeartbeats 800000

variable {d n m : ℕ}

def extraPoly (β : Fin d → ℂ) (j : Fin 12) : ℂ[X] := X ^ j.val * full β

def extended (β : Fin d → ℂ) (j : Fin (d+12)) : ℂ[X] :=
  Sum.elim (nodal β) (extraPoly β) (finSumFinEquiv.symm j)

def longer (β : Fin d → ℂ) : Matrix (Fin (d+12)) (Fin (d+12)) ℂ :=
  Matrix.of fun i j => (extended β j).coeff i.val

theorem extra_degree (β : Fin d → ℂ) (j : Fin 12) :
    (extraPoly β j).natDegree = d + j.val := by
  rw [extraPoly, natDegree_X_pow_mul j.val (full_monic β).ne_zero, full_degree]

theorem extra_monic (β : Fin d → ℂ) (j : Fin 12) : (extraPoly β j).Monic :=
  (monic_X_pow _).mul (full_monic β)

theorem extended_degree (β : Fin d → ℂ) (j : Fin (d+12)) : (extended β j).natDegree < d+12 := by
  unfold extended
  cases finSumFinEquiv.symm j with
  | inl a => exact (nodal_degree β a).trans (by omega)
  | inr b => simpa only [Sum.elim_inr, extra_degree, Nat.add_lt_add_iff_left] using b.isLt

theorem det_longer (β : Fin d → ℂ) : (longer β).det = (nodeMatrix β).det := by
  let e : Fin d ⊕ Fin 12 ≃ Fin (d+12) := finSumFinEquiv
  let T : Matrix (Fin d) (Fin 12) ℂ := Matrix.of fun i j => (extraPoly β j).coeff i.val
  let D : Matrix (Fin 12) (Fin 12) ℂ := Matrix.of fun i j => (extraPoly β j).coeff (d+i.val)
  have ht : D.IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    apply coeff_eq_zero_of_natDegree_lt
    rw [extra_degree]
    exact Nat.add_lt_add_left hij d
  have hd : D.det = 1 := by
    rw [det_of_isUpperTriangular ht]
    refine prod_eq_one fun i _ => ?_
    change (extraPoly β i).coeff (d+i.val) = 1
    rw [← extra_degree, (extra_monic β i).coeff_natDegree]
  have he : (longer β).submatrix e e = Matrix.fromBlocks (nodeMatrix β) T 0 D := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [longer, extended, e, T, D, nodeMatrix, submatrix_apply, of_apply,
        Sum.elim_inl, Sum.elim_inr, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right, Fin.val_castAdd, Fin.val_natAdd,
        finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
        fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂]
    exact coeff_eq_zero_of_natDegree_lt ((nodal_degree β j).trans_le (Nat.le_add_right _ _))
  rw [← det_submatrix_equiv_self e (longer β), he, det_fromBlocks_zero₂₁, hd, mul_one]

def copies (m : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
  (blockDiagonal (fun _ : Fin m => A)).submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _)

theorem det_copies (m : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) : (copies m A).det = A.det ^ m := by
  rw [copies, det_submatrix_equiv_self, det_blockDiagonal, prod_const, card_univ, Fintype.card_fin]

theorem apply_copies (A : Matrix (Fin n) (Fin n) ℂ) (v : Fin m × Fin n → ℂ)
    (a : Fin m) (k : Fin n) : (copies m A *ᵥ v) (a,k) = ∑ l, A k l * v (a,l) := by
  simp [copies, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply, ite_mul]

def basisChange (β : Fin d → ℂ) : Matrix (Column d) (Column d) ℂ :=
  Matrix.fromBlocks (copies 3 (longer β)) 0 0 (copies 9 (nodeMatrix β))

theorem volume (β : Fin d → ℂ) (hb : Function.Injective β) :
    ‖(basisChange β).det‖ = exp (6 * pairSum β) := by
  rw [basisChange, det_fromBlocks_zero₂₁, det_copies, det_copies, det_longer,
    ← pow_add, norm_pow, show 3+9 = 2*6 by decide, pow_mul, square_volume β hb,
    ← Real.exp_nat_mul]
  norm_num

theorem power_sum (p : Fin n → ℂ[X]) (hp : ∀ j, (p j).natDegree < n)
    (w : Fin n → ℂ) (z : ℂ) :
    (∑ k : Fin n, (∑ j, (p j).coeff k.val * w j) * z^k.val) =
      ∑ j, w j * (p j).eval z := by
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [eval_eq_sum_range' (hp j), ← Fin.sum_univ_eq_sum_range, mul_sum]
  exact sum_congr rfl fun k _ => by ring

theorem power_left (β : Fin d → ℂ) (v : Vec d) (a : Fin 3) (z : ℂ) :
    power d (basisChange β *ᵥ v) (.inl a) z =
      ∑ j : Fin (d+12), v (.inl (a,j)) * (extended β j).eval z := by
  rw [basisChange, Matrix.fromBlocks_mulVec, zero_mulVec, add_zero, power]
  simp only [Sum.elim_inl, apply_copies, Function.comp_apply, longer, of_apply]
  exact power_sum (extended β) (extended_degree β) (fun j => v (.inl (a,j))) z

theorem power_right (β : Fin d → ℂ) (v : Vec d) (a : Fin 9) (z : ℂ) :
    power d (basisChange β *ᵥ v) (.inr a) z =
      ∑ j : Fin d, v (.inr (a,j)) * (nodal β j).eval z := by
  rw [basisChange, Matrix.fromBlocks_mulVec, zero_mulVec, zero_mulVec, zero_add, power]
  simp only [Sum.elim_inr, apply_copies, Function.comp_apply, nodeMatrix, of_apply]
  exact power_sum (nodal β) (nodal_degree β) (fun j => v (.inr (a,j))) z

#print axioms extra_degree
#print axioms extra_monic
#print axioms extended_degree
#print axioms det_longer
#print axioms det_copies
#print axioms apply_copies
#print axioms volume
#print axioms power_sum
#print axioms power_left
#print axioms power_right

end DyadicNine.Arch
end

