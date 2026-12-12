module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-!
Change of columns by scalar-valued linear maps. A coordinate
representation suffices, without first proving a basis theorem.
-/

@[expose] public noncomputable section
namespace DyadicNine.RowDet

open Matrix

variable {ι K V L : Type*} [Fintype ι] [DecidableEq ι]
  [Field K] [AddCommGroup V] [Module K V] [Field L] [Algebra K L]

def lin (b : ι → V) : (ι → K) →ₗ[K] V where
  toFun x := ∑ i, x i • b i
  map_add' x y := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' k x := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

theorem det_ne (b v : ι → V) (A : Matrix ι ι K)
    (hv : LinearIndependent K v) (ha : ∀ i, v i = ∑ j, A i j • b j) :
    A.det ≠ 0 := by
  have h : LinearIndependent K A.row := by
    apply LinearIndependent.of_comp (lin b)
    rw [show lin (K := K) b ∘ A.row = v from funext fun i => (ha i).symm]
    exact hv
  exact ((Matrix.isUnit_iff_isUnit_det A).mp (Matrix.linearIndependent_row_iff_isUnit.mp h)).ne_zero

def applyRows (f : ι → V →ₗ[K] L) (v : ι → V) : Matrix ι ι L :=
  Matrix.of fun i j => f j (v i)

theorem applyRows_eq (f : ι → V →ₗ[K] L) (b v : ι → V) (A : Matrix ι ι K)
    (ha : ∀ i, v i = ∑ j, A i j • b j) :
    applyRows f v = (algebraMap K L).mapMatrix A * applyRows f b := by
  ext i j
  rw [Matrix.mul_apply, applyRows, Matrix.of_apply, ha, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, Algebra.smul_def]
  rfl

theorem det_applyRows (f : ι → V →ₗ[K] L) (b v : ι → V) (A : Matrix ι ι K)
    (ha : ∀ i, v i = ∑ j, A i j • b j) :
    (applyRows f v).det = algebraMap K L A.det * (applyRows f b).det := by
  rw [applyRows_eq f b v A ha, Matrix.det_mul, RingHom.map_det]

theorem det_mem {R : Type*} [CommRing R] [Algebra R K]
    (S : Subalgebra R K) (A : Matrix ι ι K) (ha : ∀ i j, A i j ∈ S) : A.det ∈ S := by
  let P : Matrix ι ι S := Matrix.of fun i j => ⟨A i j, ha i j⟩
  have h : S.val.toRingHom.mapMatrix P = A := by ext; rfl
  have he : S.val P.det = A.det := (S.val.toRingHom.map_det P).trans (congrArg Matrix.det h)
  rw [← he]
  exact P.det.property

theorem factor {R : Type*} [CommRing R] [Algebra R K] (S : Subalgebra R K)
    (f : ι → V →ₗ[K] L) (b v : ι → V) (hv : LinearIndependent K v)
    (ha : ∀ i, ∃ w : ι → K, (∀ j, w j ∈ S) ∧ v i = ∑ j, w j • b j) :
    ∃ t : K, t ∈ S ∧ t ≠ 0 ∧
      (applyRows f v).det = algebraMap K L t * (applyRows f b).det := by
  choose w hm he using ha
  let A : Matrix ι ι K := Matrix.of w
  exact ⟨A.det, det_mem S A hm, det_ne b v A hv he, det_applyRows f b v A he⟩

#print axioms det_ne
#print axioms applyRows_eq
#print axioms det_applyRows
#print axioms det_mem
#print axioms factor

end DyadicNine.RowDet
end
