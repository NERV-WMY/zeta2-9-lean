module

public import DyadicNine.InverseCubic
public import DyadicNine.AlgebraicMinor
public import DyadicNine.WindowParityBounds
import Mathlib.Algebra.Algebra.Rat

/-!
A finite interpolation theorem on the cubic cover. An upper bound and
a lower order at the first sheet characterize the algebraic span needed
to eliminate the initial rows. All three embeddings then agree.
-/

@[expose] public noncomputable section
namespace DyadicNine.DoubleParameter

open LevelTwo LaurentSign Ramanujan
local notation "L" => LaurentSeries ℚ
local notation "ξ" => AdjoinRoot.root (CubicCover.cover J)
local notation "ι" => algebraMap base E
local instance charEC : CharZero E :=
  charZero_of_injective_algebraMap (algebraMap base E).injective
set_option synthInstance.maxHeartbeats 175000
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

def algebraicSum (d : ℕ) (w : AlgebraicIndex d → ℚ) : E :=
  ∑ a, algebraMap ℚ E (w a) * ((ι J)^a.2.val * ξ^a.1.val)

theorem upper_sum (d : ℕ) (w : AlgebraicIndex d → ℚ) :
    Upper ξ (2*(d+12)) (algebraicSum d w) :=
  Upper.sum fun a _ => (Upper.rat ξ (w a)).mul_left (upper_algebraic d a.1 a.2)

theorem image_sum (σ : E →ₐ[base] L) (d : ℕ) (w : AlgebraicIndex d → ℚ) :
    σ (algebraicSum d w) = ∑ a, w a • ((dbl j)^a.2.val * (σ ξ)^a.1.val) := by
  rw [algebraicSum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have he : σ (algebraMap ℚ E (w a)) = algebraMap ℚ L (w a) :=
    σ.toRingHom.map_rat_algebraMap _
  rw [map_mul, he, map_mul, map_pow, map_pow, σ.commutes, map_J,
    LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul]

theorem image₀_sum (d : ℕ) (s : ℚ) (w : AlgebraicIndex d → ℚ) :
    σ₀ (algebraicSum d w) = ∑ a, w a • row₀ s (column d (.inl a)) := by
  rw [image_sum, root₀]
  refine Finset.sum_congr rfl fun a _ => ?_
  change _ = w a • row₀ s (DeltaIntegral.algebraicColumn a.1.val a.2.val)
  rw [DeltaIntegral.row₀_algebraic, map_mul, map_pow, map_pow]

theorem image₁_sum (d : ℕ) (s : ℚ) (w : AlgebraicIndex d → ℚ) :
    σ₂ (algebraicSum d w) - σ₁ (algebraicSum d w) =
      ∑ a, w a • row₁ s (column d (.inl a)) := by
  rw [image_sum, image_sum, ← swap, root₁, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  change _ = w a • row₁ s (DeltaIntegral.algebraicColumn a.1.val a.2.val)
  rw [DeltaIntegral.row₁_algebraic, map_pow, mul_sub, smul_sub]

theorem coeff_sum₀ (d : ℕ) (s : ℚ) (w : AlgebraicIndex d → ℚ) (n : ℤ) :
    (σ₀ (algebraicSum d w)).coeff n =
      ∑ a, (row₀ s (column d (.inl a))).coeff n * w a := by
  rw [image₀_sum d s, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [HahnSeries.coeff_smul, smul_eq_mul, mul_comm]

theorem order_sum₀ (d : ℕ) (w : AlgebraicIndex d → ℚ) :
    AtLeast (2*start d) (σ₀ (algebraicSum d w)) := by
  apply atLeast_iff.mpr
  intro n hn
  rw [coeff_sum₀ d 0]
  exact Finset.sum_eq_zero fun a _ => by rw [(lower_row₀_column 0 (.inl a)).coeff hn, zero_mul]

theorem interpolate {d : ℕ} {e : E} (hu : Upper ξ (2*(d+12)) e)
    (hl : AtLeast (2*start d) (σ₀ e)) :
    ∃ w : AlgebraicIndex d → ℚ, algebraicSum d w = e := by
  have hs := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det (algebraicMinor d 0)).mpr
      (isUnit_iff_ne_zero.mpr (det_algebraicMinor_ne d 0)))
  obtain ⟨w,hw⟩ := hs (fun i => (σ₀ e).coeff (2*(start d+(finProdFinEquiv i).val)))
  have he (t : ℕ) (ht : t < 3*(d+12)) :
      (σ₀ (algebraicSum d w - e)).coeff (2*(start d+t)) = 0 := by
    rw [map_sub, HahnSeries.coeff_sub, coeff_sum₀ d 0, sub_eq_zero]
    let i : Fin (3*(d+12)) := ⟨t,ht⟩
    have h := congrFun hw (finProdFinEquiv.symm i)
    rw [Equiv.apply_symm_apply, Matrix.mulVec, dotProduct] at h
    simp only [algebraicMinor_apply, Equiv.apply_symm_apply] at h
    exact h
  have h₀ : AtLeast (2*start d) (σ₀ (algebraicSum d w - e)) := by
    rw [map_sub]
    exact (order_sum₀ d w).sub hl
  have h := even_window (fixed₀ _) h₀ he
  exact ⟨w, sub_eq_zero.mp (upper_rigid ((upper_sum d w).sub hu)
    (h.mono (by unfold start; omega)))⟩

#print axioms upper_sum
#print axioms image_sum
#print axioms image₀_sum
#print axioms image₁_sum
#print axioms coeff_sum₀
#print axioms order_sum₀
#print axioms interpolate

end DyadicNine.DoubleParameter
end
