module

public import DyadicNine.ArchBands
public import DyadicNine.ArchAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A bound independent of the eligible retained set, with explicit losses
from truncation, the longer polynomial blocks and omitted labels.
-/

@[expose] public noncomputable section
namespace DyadicNine.Arch

open DoubleParameter Retention Real MeasureTheory Finset
set_option maxHeartbeats 700000

def estimate (d A : ℕ) (H : ℝ) : ℝ :=
  (∑ b, windowCost d (height b)) + 107 * (d * loss) +
    (12 * (d : ℝ) + 36) * (overhead d A H + d * 0.001) - 6 * (d * ((d : ℝ) - 1) * mean)

theorem exponent_le (d A : ℕ) (H : ℝ) (r : RowLabel) :
    exponentCost d r (band d (index r)) + overhead d A H +
      d * (potentialMean (band d (index r)) + 0.001) ≤
    fee d (index r) + (overhead d A H + d * 0.001) := by
  unfold exponentCost start fee linearCost
  push_cast
  linarith only [CircleCost.t_pos (band d (index r))]

theorem finite_bound {x : ℚ} (D : Data x) {A : ℕ}
    (hc : ∀ i j, (∫ w, potential D A i w ∂D.μ j) ≤ energy i j + 0.001)
    {d : ℕ} (hd : 1 ≤ d) {f : Column d → RowLabel} (hf : Certificate d x f) :
    log |((RowLabel.matrix d x f).det : ℝ)| ≤ estimate d A D.H := by
  have ha := average D hc hd hf (fun j => band d (index (f j)))
  have hb := sum_le_sum (s := univ) (fun j _ => exponent_le d A D.H (f j))
  conv_rhs at hb => rw [sum_add_distrib, sum_const, card_univ, column_card, nsmul_eq_mul]
  push_cast at hb
  have hr := retained_fees hf
  simp only [fee_window] at hr
  exact ha.trans (sub_le_sub (hb.trans (add_le_add hr le_rfl)) le_rfl)

#print axioms exponent_le
#print axioms finite_bound

end DyadicNine.Arch
end

