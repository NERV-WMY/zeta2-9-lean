module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
For the complex row matrix in any ordered list of coordinates,
orthonormalization supplies one vector per row annihilating all its
predecessors. There is no combinatorial loss in the product of the
leading values.
-/

@[expose] public noncomputable section
namespace DyadicNine.Arch

open Module InnerProductSpace Matrix
open scoped ComplexConjugate
set_option maxHeartbeats 700000

variable {n : ℕ}

theorem exterior_fin (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ v : Fin n → Fin n → ℂ, (∀ i j, ‖v i j‖ ≤ 1) ∧
      (∀ i k, k < i → A k ⬝ᵥ v i = 0) ∧
      ‖A.det‖ = ∏ i, ‖A i ⬝ᵥ v i‖ := by
  let f : Fin n → EuclideanSpace ℂ (Fin n) := fun i => WithLp.toLp 2 (A i)
  let e := EuclideanSpace.basisFun (Fin n) ℂ
  have h : finrank ℂ (EuclideanSpace ℂ (Fin n)) = Fintype.card (Fin n) :=
    finrank_euclideanSpace
  let b := gramSchmidtOrthonormalBasis h f
  let v := fun i j => conj (b i j)
  have hi (i k) : A k ⬝ᵥ v i = inner ℂ (b i) (f k) := by
    rw [PiLp.inner_apply, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [RCLike.inner_apply]
  refine ⟨v, ?_, ?_, ?_⟩
  · intro i j
    rw [show v i j = conj (b i j) from rfl, Complex.norm_conj]
    exact (PiLp.norm_apply_le (b i) j).trans (b.orthonormal.1 i).le
  · intro i k hk
    rw [hi]
    exact gramSchmidtOrthonormalBasis_inv_triangular h f hk
  · have he : e.toBasis.toMatrix f = Aᵀ := by
      ext i j
      rw [Basis.toMatrix_apply]
      rfl
    have hb : ‖(e.toBasis.toMatrix b.toBasis).det‖ = 1 := e.det_to_matrix_orthonormalBasis b
    have hd : (b.toBasis.toMatrix f).det = ∏ i, A i ⬝ᵥ v i := by
      simp_rw [hi]
      exact gramSchmidtOrthonormalBasis_det h f
    rw [← det_transpose, ← he, ← Basis.toMatrix_mul_toMatrix e.toBasis b.toBasis f,
      det_mul, norm_mul, hb, one_mul, hd, norm_prod]

theorem exterior {ι : Type*} [Fintype ι] [DecidableEq ι] (pos : ι ≃ Fin n)
    (A : Matrix ι ι ℂ) :
    ∃ v : ι → ι → ℂ, (∀ i j, ‖v i j‖ ≤ 1) ∧
      (∀ i k, pos k < pos i → A k ⬝ᵥ v i = 0) ∧
      ‖A.det‖ = ∏ i, ‖A i ⬝ᵥ v i‖ := by
  obtain ⟨w,hw,hz,hd⟩ := exterior_fin (A.submatrix pos.symm pos.symm)
  let v := fun i j => w (pos i) (pos j)
  have he (i k) : A k ⬝ᵥ v i = (A.submatrix pos.symm pos.symm) (pos k) ⬝ᵥ w (pos i) := by
    unfold dotProduct
    rw [← Equiv.sum_comp pos (fun j => (A.submatrix pos.symm pos.symm) (pos k) j * w (pos i) j)]
    simp only [submatrix_apply, Equiv.symm_apply_apply, v]
  refine ⟨v, fun i j => hw _ _, fun i k hk => (he i k).trans (hz _ _ hk), ?_⟩
  rw [Matrix.det_submatrix_equiv_self, ← Equiv.prod_comp pos] at hd
  simp_rw [he]
  exact hd

#print axioms exterior_fin
#print axioms exterior

end DyadicNine.Arch
end

