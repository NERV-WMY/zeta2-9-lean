module

public import DyadicNine.ArchExtractColumns
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
Define each multiplier intrinsically from the q-series at d = 1.
Its Laurent expression is valid for every square root of q.
-/

@[expose] public noncomputable section
namespace DyadicNine.Arch

open DoubleParameter Retention CircleEnergy Metric
set_option maxHeartbeats 750000

def multiplier (x : ℚ) (b : Block) (a : Family) (q : ℂ) : ℂ :=
  (∑' n : ℕ, (RowLabel.eval 1 x (offset b n) (seedColumn a) : ℂ) * q^n) / q^12

variable {x : ℚ} {b : Block} {a : Family}

theorem multiplier_at {q r v : ℂ} (hq : q ≠ 0) (hr : r ≠ 0) (he : r^2 = q)
    (hs : HasSum (fun n : ℤ => ((rawRow x b a).coeff n : ℂ) * r^n) v) :
    multiplier x b a q = (if side b then r else 1) * v := by
  have ht := (extract_column x b (seedColumn a) hr he hs).tsum_eq
  rw [multiplier, ht, mul_assoc]
  exact mul_div_cancel_left₀ _ (pow_ne_zero 12 hq)

theorem multiplier_series
    (hs : ∀ r : ℂ, r ≠ 0 → ‖r‖ < 1 →
      Summable (fun n : ℤ => ((rawRow x b a).coeff n : ℂ) * r^n))
    (q : ℂ) (hq : q ≠ 0) (h1 : ‖q‖ < 1) :
    HasSum (fun n : ℕ => (RowLabel.eval 1 x (offset b n) (seedColumn a) : ℂ) * q^n)
      (q^12 * multiplier x b a q) := by
  obtain ⟨r,he⟩ := IsAlgClosed.exists_pow_nat_eq q zero_lt_two
  obtain ⟨hr,hr'⟩ := sqrt_disc hq h1 he
  have hv := (hs r hr hr').hasSum
  rw [multiplier_at hq hr he hv, ← mul_assoc]
  exact extract_column x b (seedColumn a) hr he hv

theorem continuous_multiplier
    (hs : ∀ r : ℂ, r ≠ 0 → ‖r‖ < 1 →
      Summable (fun n : ℤ => ((rawRow x b a).coeff n : ℂ) * r^n))
    (i : Fin 4) : ContinuousOn (multiplier x b a) (sphere 0 (radius i)) :=
  multiplier_continuous (fun n => (RowLabel.eval 1 x (offset b n) (seedColumn a) : ℂ))
    _ (multiplier_series hs) i

#print axioms multiplier_at
#print axioms multiplier_series
#print axioms continuous_multiplier

end DyadicNine.Arch
end

