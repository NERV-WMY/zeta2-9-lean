module

public import DyadicNine.InverseCubic
public import DyadicNine.TracePrecision
public import DyadicNine.SourceRowsHigh
import Mathlib.FieldTheory.Perfect
import Mathlib.Algebra.Polynomial.Degree.Support

/-!
Split the polynomial trace at exponent 2(d+12) of the cover coordinate.
The lower part and the inverse column are elements of the same cubic field.
-/

@[expose] public noncomputable section
namespace DyadicNine.DoubleParameter

open LevelTwo LaurentSign Ramanujan Polynomial Differential FiniteTrace NewtonTrace SourceRows
local notation "L" => LaurentSeries ℚ
local notation "ξ" => AdjoinRoot.root (CubicCover.cover J)
local notation "ι" => algebraMap base E
attribute [local instance] diffL diffK diffKL diffE diffKE
local instance charES : CharZero E :=
  charZero_of_injective_algebraMap (algebraMap base E).injective
set_option synthInstance.maxHeartbeats 175000
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

theorem map_rat_sheet (σ : E →ₐ[base] L) (r : ℚ) :
    σ (algebraMap ℚ E r) = algebraMap ℚ L r := σ.toRingHom.map_rat_algebraMap _

theorem image_invColumn (σ : E →ₐ[base] L) (b : ℕ → ℚ) (N i k : ℕ) :
    σ (invColumn b N i k) = approxColumn i k (piece b N (dbl j) (invRoot (σ ξ))) := by
  rw [invColumn, approxColumn, map_mul, map_pow, σ.commutes, map_J]
  apply congrArg (_ * ·)
  induction i with
  | zero =>
    simp only [Function.iterate_zero_apply, piece, BinaryTrace.term, invRoot,
      map_mul, map_pow, map_add, map_sub, map_inv₀, map_sum, map_one, map_ofNat,
      map_rat_sheet, σ.commutes, map_J]
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      algHom_deriv' σ σ.injective, ih]

def lowElement (d l : ℕ) : E :=
  ∑ i ∈ (Finset.range (3*l+1)).filter (fun i => ¬ l+2*(d+12) < i),
    algebraMap ℚ E (↑(Nat.choose (3*l) i) * 256^i) * ξ^((i:ℤ)-l)

theorem upper_lowElement (d l : ℕ) : Upper ξ (2*(d+12)) (lowElement d l) := by
  apply Upper.sum
  intro i hi
  rw [Finset.mem_filter] at hi
  exact (Upper.rat ξ _).mul_left (Upper.zpow lattice_root_ne _ (by omega))

theorem image_lowElement (σ : E →ₐ[base] L) (d l : ℕ) :
    σ (lowElement d l) = Low d l (σ ξ) := by
  simp only [lowElement, Low, map_sum, map_mul, map_rat_sheet, map_zpow₀]

theorem rat_lower (r : ℚ) : AtLeast 0 (algebraMap ℚ L r) := by
  by_cases hr : r = 0
  · rw [hr, map_zero]
    exact AtLeast.zero _
  rw [LaurentSeries.algebraMap_apply]
  exact (exactOrder_rat hr).lower

theorem high_lower (d l : ℕ) : AtLeast (4*(d+12:ℤ)+2) (High d l (dbl x)) := by
  apply AtLeast.sum
  intro i hi
  rw [Finset.mem_filter] at hi
  have hp := (ord_x₀.pow ((i:ℤ)-l).toNat).lower
  rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)] at hp
  exact ((rat_lower _).mul hp).mono (by omega)

def lowPart (d : ℕ) (p : ℚ[X]) : E :=
  ∑ l ∈ p.support, algebraMap ℚ E (p.coeff l) * lowElement d l

def highPart (d : ℕ) (p : ℚ[X]) : L :=
  ∑ l ∈ p.support, algebraMap ℚ L (p.coeff l) * High d l (dbl x)

theorem upper_lowPart (d : ℕ) (p : ℚ[X]) :
    Upper ξ (2*(d+12)) (lowPart d p) :=
  Upper.sum fun l _ => (Upper.rat ξ _).mul_left (upper_lowElement d l)

theorem lower_highPart (d : ℕ) (p : ℚ[X]) :
    AtLeast (4*(d+12:ℤ)+2) (highPart d p) :=
  AtLeast.sum _ _ fun l _ => ((rat_lower _).mul (high_lower d l)).mono (by omega)

theorem image_lowPart (σ : E →ₐ[base] L) (d : ℕ) (p : ℚ[X]) :
    σ (lowPart d p) = ∑ l ∈ p.support, algebraMap ℚ L (p.coeff l) * Low d l (σ ξ) := by
  simp only [lowPart, map_sum, map_mul, map_rat_sheet, image_lowElement]

theorem eval_split (d : ℕ) (p : ℚ[X]) :
    aeval (dbl j) p = highPart d p + σ₀ (lowPart d p) := by
  conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
  rw [map_sum, highPart, image_lowPart, root₀, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, aeval_C, map_pow, aeval_X, ← mul_add, high_add_low d l ord_x₀.ne,
    Z₀, map_J]

#print axioms map_rat_sheet
#print axioms image_invColumn
#print axioms upper_lowElement
#print axioms image_lowElement
#print axioms rat_lower
#print axioms high_lower
#print axioms upper_lowPart
#print axioms lower_highPart
#print axioms image_lowPart
#print axioms eval_split

end DyadicNine.DoubleParameter
end
