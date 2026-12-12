module

public import Mathlib.Analysis.Complex.JensenFormula

/-!
An analytic function with nonzero central value satisfies the
logarithmic mean inequality for an arbitrary integrable upper envelope.
At boundary zeros, change the logarithm on the discrete exceptional set.
-/

@[expose] public noncomputable section
namespace DyadicNine.Arch

open Filter MeasureTheory MeromorphicOn Metric Real Set Topology
set_option maxHeartbeats 600000

variable {R : ℝ} {g : ℂ → ℂ}

theorem mean_lower (hR : 0 < R) (hg : AnalyticOnNhd ℂ g (closedBall 0 |R|))
    (hz : g 0 ≠ 0) :
    log ‖g 0‖ ≤ circleAverage (fun q => log ‖g q‖) 0 R := by
  rw [hg.circleAverage_log_norm hz]
  refine le_add_of_nonneg_left (finsum_nonneg fun q => ?_)
  by_cases hq : q ∈ closedBall (0 : ℂ) |R|
  · refine mul_nonneg (mod_cast hg.divisor_nonneg ..) ?_
    by_cases h0 : q = 0
    · simp [h0]
    rw [zero_sub, norm_neg, ← div_eq_mul_inv]
    have hp := norm_pos_iff.mpr h0
    apply log_nonneg
    rw [one_le_div hp]
    simpa only [mem_closedBall, dist_zero_right, abs_of_pos hR] using hq
  · simp only [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hq, Int.cast_zero,
      zero_mul, le_refl]

theorem mean_majorized (hR : 0 < R) (hg : AnalyticOnNhd ℂ g (closedBall 0 |R|))
    (hz : g 0 ≠ 0) (B : ℂ → ℝ) (hi : CircleIntegrable B 0 R)
    (hb : ∀ q ∈ sphere (0 : ℂ) |R|, ‖g q‖ ≤ exp (B q)) :
    log ‖g 0‖ ≤ circleAverage B 0 R := by
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) |R| := by simp
  have hc : IsConnected (closedBall (0 : ℂ) |R|) :=
    ⟨⟨0, h0⟩, (convex_closedBall _ _).isPreconnected⟩
  let F (q : ℂ) := if g q = 0 then B q else log ‖g q‖
  have he : (fun q => log ‖g q‖) =ᶠ[codiscreteWithin (sphere (0 : ℂ) |R|)] F := by
    filter_upwards [codiscreteWithin_mono sphere_subset_closedBall
      (hg.preimage_zero_mem_codiscreteWithin hz h0 hc)] with q hq
    exact (ite_eq_right (show g q ≠ 0 from hq) : F q = _).symm
  have his := (hg.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
  refine (mean_lower hR hg hz).trans ?_
  rw [circleAverage_congr_codiscreteWithin he hR.ne']
  apply circleAverage_mono (CircleIntegrable.congr_codiscreteWithin he his) hi
  intro q hq
  unfold F
  split
  · exact le_rfl
  · exact (log_le_iff_le_exp (norm_pos_iff.mpr (by assumption))).mpr (hb q hq)

#print axioms mean_lower
#print axioms mean_majorized

end DyadicNine.Arch
end

