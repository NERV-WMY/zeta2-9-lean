module

public import DyadicNine.ThirdMap
public import DyadicNine.CoordinateOrders
import Mathlib.Tactic.NormNum

/-!
Propagation of all twelve lower bounds. The extra component uses
the eighth jet and the regularity of the plus forcing.
-/

@[expose] public noncomputable section
namespace DyadicNine.DoubleParameter

open LevelTwo LaurentSign Ramanujan Differential
local notation "L" => LaurentSeries ℚ
attribute [local instance] LevelTwo.charL diffL diffK diffKL diffE diffKE
set_option synthInstance.maxHeartbeats 175000
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

theorem residual_order : AtLeast 0 LevelTwo.residual := by
  have hq : AtLeast 0 (dbl Q) := (AtLeast.powerSeries e4).dbl_zero
  have hr : AtLeast 0 (dbl R) := (AtLeast.powerSeries e6).dbl_zero
  have hn : AtLeast 0 (31 : L) := (exactOrder_nat (n := 31) (by decide)).lower
  exact (((hn.mul hq).mul hr).neg).div_nat (n := 4096) (by decide)

theorem iter_bound {f : L} {b : ℤ} (hf : AtLeast b f) (k : ℕ) :
    AtLeast b (Θ^[k] f) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply', Θ_half]
    exact ih.half

theorem plus_order : AtLeast 0 plusRhs := by
  rw [plusRhs, ← factor_nine 0]
  exact (residual_order.sub (iter_bound (shift_order 0) 9)).div_nat (n := 2) (by decide)

theorem deriv_bound {f : L} {b : ℤ} (hf : AtLeast b f) : AtLeast (b-2) f′ := by
  rw [scaled]
  exact (ord_H.lower.mul hf.half).mono (by omega)

theorem row_bound (R : V →ₗ[base] L) (hR : ∀ w, R (nabla w) = (R w)′)
    {v : V} {b : ℤ} (hf : AtLeast b (R v)) (k : ℕ) :
    AtLeast (b-2*k) (R (nabla^[k] v)) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rw [Function.iterate_succ_apply', hR]
    exact (deriv_bound ih).mono (by omega)

theorem all_logs_bound {v : V} {b : Fin 9 → ℤ} (hb : Antitone b)
    (hq : ∀ i, AtLeast (b i) (logs v i)) (k : ℕ) (i : Fin 9) :
    AtLeast (b i-2*k) (logs (nabla^[k] v) i) := by
  induction k generalizing i with
  | zero => simpa using hq i
  | succ k ih =>
    rw [Function.iterate_succ_apply', logs_step, Pi.smul_apply, smul_eq_mul, JetSpan.step]
    apply AtLeast.mono (n := -2 + (b i - 2*k)) _ (by omega)
    apply ord_H.lower.mul
    rw [Θ_half]
    apply (ih i).half.add
    unfold JetSpan.shift
    split
    · rename_i hi
      let j : Fin 9 := ⟨i.val-1, by omega⟩
      have hij := hb (show j ≤ i from Nat.sub_le _ _)
      exact (ih j).mono (by omega)
    · exact AtLeast.zero _

theorem extra_bound {v : V} {b : Fin 9 → ℤ} {w : ℤ} (hb : Antitone b)
    (hq : ∀ i, AtLeast (b i) (logs v i)) (hw : AtLeast w (extra v)) (hle : w ≤ b 8) (k : ℕ) :
    AtLeast (w-2*k) (extra (nabla^[k] v)) := by
  induction k with
  | zero => simpa using hw
  | succ k ih =>
    rw [Function.iterate_succ_apply', extra_step]
    apply (AtLeast.mono (deriv_bound ih) (by omega)).add
    exact ((ord_H.lower.mul (all_logs_bound hb hq k 8)).mul plus_order).mono (by omega)

#print axioms residual_order
#print axioms iter_bound
#print axioms plus_order
#print axioms deriv_bound
#print axioms row_bound
#print axioms all_logs_bound
#print axioms extra_bound

end DyadicNine.DoubleParameter
end
