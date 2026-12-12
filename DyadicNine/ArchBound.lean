module

public import DyadicNine.ArchConstant
public import DyadicNine.ArchEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Eventual archimedean bound for the same determinant as the arithmetic
estimates. A fixed truncation error of 1/1000 per unit mass contributes
12/1000 to the limit of the upper bound.
-/

@[expose] public noncomputable section
namespace DyadicNine.Arch

open Filter Real DoubleParameter Retention
open scoped Topology
set_option maxHeartbeats 1000000

theorem overhead_limit (A : ℕ) (H : ℝ) :
    Tendsto (fun d : ℕ => overhead d A H / d) atTop (𝓝 0) := by
  have ht := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-12) 1 one_ne_zero).comp
    (tendsto_atTop_add_const_right atTop (12 : ℝ) tendsto_natCast_atTop_atTop)
  have hh : Tendsto (fun d : ℕ => log ((d : ℝ)+12) / d) atTop (𝓝 0) := by
    simpa only [Function.comp_def, pow_one, one_mul, add_neg_cancel_right] using ht
  simpa only [overhead, add_div, add_zero] using
    (hh.add (tendsto_const_div_atTop_nhds_zero_nat (13 * H))).add
      (tendsto_const_div_atTop_nhds_zero_nat (A : ℝ))

theorem normalize_estimate (d A : ℕ) (H : ℝ) (hd : 0 < d) :
    estimate d A H / (d : ℝ)^2 =
    (∑ b, windowCost d (height b)) / (d : ℝ)^2 + (107 * loss) / d +
      (12 + 36 / (d : ℝ)) * (overhead d A H / d + 0.001) -
      6 * ((1 - 1 / (d : ℝ)) * mean) := by
  unfold estimate
  have hp : 0 < (d : ℝ) := by exact_mod_cast hd
  field_simp

theorem estimate_limit (A : ℕ) (H : ℝ) :
    Tendsto (fun d : ℕ => estimate d A H / (d : ℝ)^2) atTop (𝓝 (CircleCost.U + 0.012)) := by
  have hl := tendsto_const_div_atTop_nhds_zero_nat (107 * loss)
  have hn := (tendsto_const_div_atTop_nhds_zero_nat (36 : ℝ)).const_add 12
  have hm := ((tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))).mul_const mean
  have h := ((total_limit.add hl).add (hn.mul ((overhead_limit A H).add_const 0.001))).sub
    (hm.const_mul 6)
  simp only [add_zero, zero_add, sub_zero, one_mul] at h
  rw [← cost_identity, show (∑ b, windowMain (height b)) - 6 * mean + 0.012 =
    (∑ b, windowMain (height b)) + 12 * 0.001 - 6 * mean by ring]
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with d hd using (normalize_estimate d A H hd).symm

theorem eventual {x : ℚ} (D : Data x) :
    ∀ᶠ d : ℕ in atTop, ∀ f : Column d → RowLabel, Certificate d x f →
      log |((RowLabel.matrix d x f).det : ℝ)| ≤ 38.70 * (d : ℝ)^2 := by
  obtain ⟨A,hc⟩ := common_cutoff D
  have hlt : CircleCost.U + 0.012 < 38.70 := by linarith only [CircleCost.U_lt]
  filter_upwards [eventually_gt_atTop 0, (estimate_limit A D.H).eventually (ge_mem_nhds hlt)]
    with d hd he
  intro f hf
  exact (finite_bound D hc hd hf).trans ((div_le_iff₀ (by positivity : 0 < (d : ℝ)^2)).mp he)

#print axioms overhead_limit
#print axioms normalize_estimate
#print axioms estimate_limit
#print axioms eventual

end DyadicNine.Arch
end

