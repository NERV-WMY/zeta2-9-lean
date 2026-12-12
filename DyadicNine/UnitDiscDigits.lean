module

public import DyadicNine.UnitDiscBound
public import DyadicNine.TraceExpansion
import Mathlib.Tactic.Ring

/-!
Extract coefficients in x by subtracting the term of degree zero and
dividing by x. This preserves uniform dyadic precision because the
Laurent coefficients of the inverse of x are integral.
-/

@[expose] public noncomputable section
namespace DyadicNine.UnitDisc

open LevelTwo DeltaIntegral TraceTail TraceExpansion Polynomial
open DoubleParameter (ord_x)
local notation "L" => LaurentSeries ℚ

def step (f : L) : L := (f-HahnSeries.C (f.coeff 0))/x

def digits (f : L) (n : ℕ) : ℚ := (step^[n] f).coeff 0

variable {f g : L} {t : ℤ}

theorem remainder_order (h : AtLeast 0 f) :
    AtLeast 1 (f-HahnSeries.C (f.coeff 0)) := by
  apply atLeast_iff.mpr
  intro i hi
  rw [HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single]
  by_cases hz : i = 0
  · simp [hz]
  rw [h.coeff (by omega), ite_eq_right (by omega), sub_zero]

theorem step_order (h : AtLeast 0 f) : AtLeast 0 (step f) := by
  rw [step, div_eq_mul_inv]
  exact ((remainder_order h).mul ord_x.inv.lower).mono (by decide)

theorem iterate_order (h : AtLeast 0 f) (n : ℕ) : AtLeast 0 (step^[n] f) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact step_order ih

theorem Bound.step_bound (h : Bound t f) : Bound t (step f) := by
  rw [step, div_eq_mul_inv]
  exact (h.sub (Bound.rat (h 0))).mul_right (Bound.integral x_inv_mem)

theorem Bound.digit (h : Bound t f) (n : ℕ) : V2 t (digits f n) := by
  have hs : Bound t (step^[n] f) := by
    induction n with
    | zero => exact h
    | succ n ih => rw [Function.iterate_succ_apply']; exact ih.step_bound
  exact hs 0

theorem step_sub (u v : L) : step (u-v) = step u-step v := by
  rw [step, step, step, HahnSeries.coeff_sub, map_sub]
  ring

theorem digits_sub (u v : L) (n : ℕ) : digits (u-v) n = digits u n - digits v n := by
  have he : step^[n] (u-v) = step^[n] u-step^[n] v := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, step_sub,
        Function.iterate_succ_apply', Function.iterate_succ_apply']
  rw [digits, he, HahnSeries.coeff_sub]
  rfl

theorem head_mul (hf : AtLeast 0 f) (hg : AtLeast 0 g) :
    (f*g).coeff 0 = f.coeff 0 * g.coeff 0 := by
  have h := ((remainder_order hf).mul hg).coeff (show (0:ℤ) < 1+0 by decide)
  rw [sub_mul, HahnSeries.coeff_sub, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
    smul_eq_mul, sub_eq_zero] at h
  exact h

theorem head_pow (h : f ∈ power) (n : ℕ) : (f^n).coeff 0 = (f.coeff 0)^n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, HahnSeries.coeff_one, ite_eq_left rfl]
  | succ n ih =>
    rw [pow_succ, pow_succ, head_mul (atLeast_iff.mpr (mem_power.mp (pow_mem h n)).2)
      (atLeast_iff.mpr (mem_power.mp h).2), ih]

theorem eval_order (p : ℚ[X]) : AtLeast 0 (aeval x p) := by
  induction p using Polynomial.induction_on with
  | C c =>
    rw [aeval_C, LaurentSeries.algebraMap_apply]
    by_cases h : c = 0
    · rw [h, map_zero]
      exact .zero _
    exact (exactOrder_rat h).lower
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | monomial n c ih =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    exact (ih.mul ord_x.lower).mono (by decide)

theorem head_eval (p : ℚ[X]) : (aeval x p).coeff 0 = p.coeff 0 := by
  have h := ((eval_order p.divX).mul ord_x.lower).coeff (show (0:ℤ) < 0+1 by decide)
  conv_lhs => rw [← p.divX_mul_X_add]
  rw [map_add, map_mul, aeval_X, aeval_C, LaurentSeries.algebraMap_apply,
    HahnSeries.coeff_add, h, zero_add, HahnSeries.C_apply, HahnSeries.coeff_single_same]

theorem step_eval (p : ℚ[X]) : step (aeval x p) = aeval x p.divX := by
  rw [step, head_eval]
  have h := congrArg (aeval x : ℚ[X] →ₐ[ℚ] L) p.divX_mul_X_add
  rw [map_add, map_mul, aeval_X, aeval_C, LaurentSeries.algebraMap_apply] at h
  rw [← h, add_sub_cancel_right, mul_div_cancel_right₀ _ x_ne]

theorem digits_eval (p : ℚ[X]) (n : ℕ) : digits (aeval x p) n = p.coeff n := by
  induction n generalizing p with
  | zero => exact head_eval p
  | succ n ih =>
    rw [digits, Function.iterate_succ_apply, step_eval, ← coeff_divX]
    exact ih p.divX

theorem remainder (u : L) (n : ℕ) :
    u - (∑ i ∈ Finset.range n, algebraMap ℚ L (digits u i) * x^i) =
      step^[n] u * x^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← sub_sub, ih, LaurentSeries.algebraMap_apply, ← sub_mul,
      Function.iterate_succ_apply', pow_succ' x n, ← mul_assoc, step, div_mul_cancel₀ _ x_ne]
    rfl

theorem cut_order (h : AtLeast 0 f) (N : ℕ) :
    AtLeast ((N:ℤ)+1) (f-aeval x (cut (digits f) N)) := by
  rw [eval_cut, remainder]
  exact ((iterate_order h (N+1)).mul (ord_x.pow _).lower).mono (by omega)

def Approximable (u : L) : Prop := ∀ s : ℤ, ∃ p : ℚ[X], Bound s (u-aeval x p)

theorem Approximable.fades (h : Approximable f) : Fades (digits f) := by
  intro s
  obtain ⟨p,hp⟩ := h s
  refine ⟨p.natDegree+1, fun n hn => ?_⟩
  have hb := hp.digit n
  rw [digits_sub, digits_eval, coeff_eq_zero_of_natDegree_lt (by omega), sub_zero] at hb
  exact hb

#print axioms remainder_order
#print axioms step_order
#print axioms iterate_order
#print axioms Bound.step_bound
#print axioms Bound.digit
#print axioms step_sub
#print axioms digits_sub
#print axioms head_mul
#print axioms head_pow
#print axioms eval_order
#print axioms head_eval
#print axioms step_eval
#print axioms digits_eval
#print axioms remainder
#print axioms cut_order
#print axioms Approximable.fades

end DyadicNine.UnitDisc
end
