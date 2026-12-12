module

public import DyadicNine.AlgebraicMinorPoly
public import DyadicNine.WindowParity
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
The first 3(d+12) even coefficients of the first cusp map.
The Laurent substitution from x to q is unit lower triangular.
-/

@[expose] public noncomputable section
namespace DyadicNine.DoubleParameter

open AlgebraicMinor LevelTwo LaurentSign Ramanujan Polynomial
local notation "L" => LaurentSeries ℚ
attribute [local instance] LevelTwo.charL
set_option synthInstance.maxHeartbeats 175000
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

theorem minor_lead_x : x.leadingCoeff = 1 := by
  have h := congrArg HahnSeries.leadingCoeff x_delta
  rw [HahnSeries.leadingCoeff_mul, leadingCoeff_delta, mul_one,
    HahnSeries.leadingCoeff_eq (x := dbl Δ), dbl, order_expand_two, LaurentEuler.coeff_expand,
    ← HahnSeries.leadingCoeff_eq, leadingCoeff_delta] at h
  exact h

theorem minor_lead_pow (m : ℕ) : (x^m).leadingCoeff = 1 := by
  induction m with
  | zero => rw [pow_zero, HahnSeries.leadingCoeff_one]
  | succ m ih => rw [pow_succ, HahnSeries.leadingCoeff_mul, ih, minor_lead_x, one_mul]

def minorMonomial (b n : ℕ) : L := x^n / x^(b-1)

theorem minor_monomial_order (b n : ℕ) :
    ExactOrder ((n:ℤ) - ↑(b-1)) (minorMonomial b n) := by
  simpa only [mul_one, minorMonomial] using (ord_x.pow n).div (ord_x.pow (b-1))

theorem minor_monomial_coeff (b n : ℕ) :
    (minorMonomial b n).coeff ((n:ℤ) - ↑(b-1)) = 1 := by
  have h : minorMonomial b n * x^(b-1) = x^n :=
    div_mul_cancel₀ _ (pow_ne_zero _ x_ne)
  have he := congrArg HahnSeries.leadingCoeff h
  rw [HahnSeries.leadingCoeff_mul, minor_lead_pow, minor_lead_pow, mul_one,
    HahnSeries.leadingCoeff_eq, (minor_monomial_order b n).eq] at he
  exact he

def minorChange (b : ℕ) : Matrix (Size b) (Size b) ℚ :=
  Matrix.of fun i j => (minorMonomial b j.val).coeff ((i.val:ℤ) - ↑(b-1))

theorem minorChange_lower (b : ℕ) : (minorChange b).IsLowerTriangular := by
  intro i j h
  change i.val < j.val at h
  exact (minor_monomial_order b j.val).lower.coeff
    (show (i.val:ℤ) - ↑(b-1) < (j.val:ℤ) - ↑(b-1) by omega)

theorem minorChange_det (b : ℕ) : (minorChange b).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ (minorChange_lower b)]
  exact Finset.prod_eq_one fun i _ => minor_monomial_coeff b i.val

variable {b : ℕ}

theorem minor_eval (i : Index b) :
    aeval x (poly i) / x^(b-1) = j^i.2.val * x^i.1.val := by
  have hz : (256*x + 1)^3 = j*x := by
    rw [add_comm]
    exact (div_eq_iff x_ne).mp Z_x
  apply (div_eq_iff (pow_ne_zero _ x_ne)).mpr
  rw [poly, map_mul, map_pow, aeval_X, map_pow, lin, map_add, map_mul, aeval_C, aeval_X,
    aeval_C, map_ofNat, map_one, pow_mul, hz, mul_pow, low, pow_add]
  calc
    _ = j^i.2.val * x^i.1.val * (x^(b-1-i.2.val) * x^i.2.val) := by ring
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel (by omega : i.2.val ≤ b-1)]

theorem minor_expansion (i : Index b) :
    j^i.2.val * x^i.1.val =
      ∑ n : Size b, (poly i).coeff n.val • minorMonomial b n.val := by
  rw [← minor_eval, aeval_eq_sum_range' (poly_degree_lt i), Finset.sum_div,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [minorMonomial, ← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, mul_div_assoc]

theorem minor_product_apply (m : Size b) (i : Index b) :
    (minorChange b * coefficients b) m (finProdFinEquiv i) =
      (j^i.2.val * x^i.1.val).coeff ((m.val:ℤ) - ↑(b-1)) := by
  rw [Matrix.mul_apply, minor_expansion i, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [minorChange, coefficients, Matrix.of_apply, Matrix.of_apply, Equiv.symm_apply_apply,
    HahnSeries.coeff_smul, smul_eq_mul, mul_comm]

abbrev AlgebraicIndex (d : ℕ) := Fin 3 × Fin (d+12)

def algebraicMinor (d : ℕ) (s : ℚ) : Matrix (AlgebraicIndex d) (AlgebraicIndex d) ℚ :=
  Matrix.of fun i j => (row₀ s (column d (.inl j))).coeff
    (2 * (start d + (finProdFinEquiv i).val))

theorem algebraicMinor_apply (d : ℕ) (s : ℚ) (i j : AlgebraicIndex d) :
    algebraicMinor d s i j = (row₀ s (column d (.inl j))).coeff
      (2 * (start d + (finProdFinEquiv i).val)) := rfl

theorem algebraicMinor_eq (d : ℕ) (s : ℚ) :
    algebraicMinor d s = (minorChange (d+12) * coefficients (d+12)).submatrix
      finProdFinEquiv finProdFinEquiv := by
  ext i z
  rw [Matrix.submatrix_apply, minor_product_apply]
  change (row₀ s (DeltaIntegral.algebraicColumn z.1.val z.2.val)).coeff
    (2 * (start d + (finProdFinEquiv i).val)) = _
  rw [DeltaIntegral.row₀_algebraic, dbl, LaurentEuler.coeff_expand,
    show start d + (finProdFinEquiv i).val =
      ((finProdFinEquiv i).val:ℤ) - ↑(d+12-1) by unfold start; omega]

theorem abs_det_algebraicMinor (d : ℕ) (s : ℚ) :
    |(algebraicMinor d s).det| = (2:ℚ)^(24*(d+12)*(d+12-1)) := by
  rw [algebraicMinor_eq, Matrix.det_submatrix_equiv_self, Matrix.det_mul,
    minorChange_det, one_mul, abs_det_coefficients]

theorem det_algebraicMinor_ne (d : ℕ) (s : ℚ) : (algebraicMinor d s).det ≠ 0 := by
  intro h
  have he := abs_det_algebraicMinor d s
  rw [h, abs_zero] at he
  exact pow_ne_zero _ (by norm_num : (2:ℚ) ≠ 0) he.symm

theorem algebraicMinor_rows (d : ℕ) (s : ℚ) :
    LinearIndependent ℚ (algebraicMinor d s).row :=
  Matrix.linearIndependent_rows_of_det_ne_zero (det_algebraicMinor_ne d s)

theorem algebraicMinor_cols (d : ℕ) (s : ℚ) :
    LinearIndependent ℚ (algebraicMinor d s).col :=
  Matrix.linearIndependent_cols_of_det_ne_zero (det_algebraicMinor_ne d s)

theorem algebraicMinor_kernel (d : ℕ) (s : ℚ) (w : AlgebraicIndex d → ℚ)
    (hw : (algebraicMinor d s).mulVec w = 0) : w = 0 := by
  apply Matrix.mulVec_injective_of_det_ne_zero (det_algebraicMinor_ne d s)
  rw [hw, Matrix.mulVec_zero]

theorem algebraicMinor_offset_rows (d : ℕ) (s : ℚ) :
    LinearIndependent ℚ (fun t : Fin (3*(d+12)) => fun i : AlgebraicIndex d =>
      (row₀ s (column d (.inl i))).coeff (2 * (start d + t.val))) := by
  have h := (algebraicMinor_rows d s).comp finProdFinEquiv.symm finProdFinEquiv.symm.injective
  convert h using 1
  funext t i
  change _ = algebraicMinor d s (finProdFinEquiv.symm t) i
  rw [algebraicMinor_apply, Equiv.apply_symm_apply]

theorem firstRows_independent (d : ℕ) (s : ℚ) :
    LinearIndependent ℚ (fun t : Fin (3*(d+12)) => fun i : Column d =>
      (row₀ s (column d i)).coeff (2 * (start d + t.val))) := by
  let R : (Column d → ℚ) →ₗ[ℚ] (AlgebraicIndex d → ℚ) :=
    { toFun := fun w i => w (.inl i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply LinearIndependent.of_comp R
  exact algebraicMinor_offset_rows d s

theorem algebraicMinor_fits {d : ℕ} (hd : 16 ≤ d) : 3*(d+12) ≤ OddRound.l₀ d := by
  unfold OddRound.l₀ OddRound.window
  omega

theorem algebraicMinor_zero_of_sums {d : ℕ} (hd : 16 ≤ d) (s : ℚ)
    (w : AlgebraicIndex d → ℚ) (hw : ∀ t : ℕ, t < OddRound.l₀ d →
      ∑ i, (row₀ s (column d (.inl i))).coeff (2 * (start d + t)) * w i = 0) :
    w = 0 := by
  apply algebraicMinor_kernel d s
  funext i
  exact hw (finProdFinEquiv i).val ((finProdFinEquiv i).isLt.trans_le (algebraicMinor_fits hd))

theorem zero_of_jet_zero_and_first_sums {d : ℕ} (hd : 16 ≤ d) (s : ℚ)
    (w : Column d → ℚ) (hj : ∀ i, w (.inr i) = 0)
    (hw : ∀ t : ℕ, t < OddRound.l₀ d →
      ∑ i, (row₀ s (column d i)).coeff (2 * (start d + t)) * w i = 0) :
    w = 0 := by
  have ha : (fun i => w (.inl i)) = 0 := by
    apply algebraicMinor_zero_of_sums hd s
    intro t ht
    have h := hw t ht
    rw [Fintype.sum_sum_type] at h
    simpa only [hj, mul_zero, Finset.sum_const_zero, add_zero] using h
  funext i
  rcases i with a | j
  · exact congrFun ha a
  · exact hj j

#print axioms minor_lead_x
#print axioms minor_lead_pow
#print axioms minor_monomial_order
#print axioms minor_monomial_coeff
#print axioms minorChange_lower
#print axioms minorChange_det
#print axioms minor_eval
#print axioms minor_expansion
#print axioms minor_product_apply
#print axioms algebraicMinor_apply
#print axioms algebraicMinor_eq
#print axioms abs_det_algebraicMinor
#print axioms det_algebraicMinor_ne
#print axioms algebraicMinor_rows
#print axioms algebraicMinor_cols
#print axioms algebraicMinor_kernel
#print axioms algebraicMinor_offset_rows
#print axioms firstRows_independent
#print axioms algebraicMinor_fits
#print axioms algebraicMinor_zero_of_sums
#print axioms zero_of_jet_zero_and_first_sums

end DyadicNine.DoubleParameter
end
