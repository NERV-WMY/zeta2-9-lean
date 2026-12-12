module

public import DyadicNine.ArchData
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Clip the logarithm at a fixed depth, so the upper envelopes are
continuous even at a node. Pairwise integrability gives one depth
for all sixteen pairs of circles before any degree is chosen.
-/

@[expose] public noncomputable section
namespace DyadicNine.Arch

open MeasureTheory Real Filter
open scoped Topology
set_option maxHeartbeats 700000

def clip (A : ℕ) (w : ℂ × ℂ) := log (max (exp (-(A : ℝ))) ‖w.1 - w.2‖)

theorem clip_continuous (A : ℕ) : Continuous (clip A) :=
  (continuous_const.max (continuous_fst.sub continuous_snd).norm).log
    (fun _ => (lt_of_lt_of_le (exp_pos _) (le_max_left _ _)).ne')

theorem clip_exp (A : ℕ) (z w : ℂ) :
    exp (clip A (z,w)) = max (exp (-(A : ℝ))) ‖z - w‖ :=
  exp_log ((exp_pos _).trans_le (le_max_left _ _))

theorem clip_lower (A : ℕ) (z w : ℂ) : -(A : ℝ) ≤ clip A (z,w) := by
  rw [← Real.exp_le_exp, clip_exp]
  exact le_max_left _ _

theorem clip_le (A : ℕ) (w : ℂ × ℂ) (hw : w.1 ≠ w.2) : ‖clip A w‖ ≤ ‖kernel w‖ := by
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hw)
  rcases le_total (exp (-(A : ℝ))) ‖w.1-w.2‖ with h | h
  · rw [clip, max_eq_right h, kernel]
  rw [clip, max_eq_left h, log_exp, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (Nat.cast_nonneg _), kernel]
  have he := (Real.log_le_iff_le_exp hp).mpr h
  exact (show (A : ℝ) ≤ -log ‖w.1-w.2‖ by linarith).trans (neg_le_abs _)

theorem clip_limit (w : ℂ × ℂ) (hw : w.1 ≠ w.2) :
    Tendsto (fun A : ℕ => clip A w) atTop (𝓝 (kernel w)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (-kernel w))] with A h
  have he : exp (-(A : ℝ)) ≤ ‖w.1-w.2‖ := by
    rw [← Real.le_log_iff_exp_le (norm_pos_iff.mpr (sub_ne_zero.mpr hw))]
    exact neg_le.mp h
  rw [clip, max_eq_right he, kernel]

theorem ae_distinct (μ ν : Measure ℂ) [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    ∀ᵐ w ∂μ.prod ν, w.1 ≠ w.2 := by
  apply (Measure.ae_prod_iff_ae_ae (p := fun w : ℂ × ℂ => w.1 ≠ w.2)
    (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
  refine ae_of_all _ fun z => ?_
  exact (ν.ae_ne z).mono fun _ h => h.symm

variable {x : ℚ} (D : Data x)

theorem clip_integrable (A : ℕ) (i j : Fin 4) : Integrable (clip A) ((D.μ i).prod (D.μ j)) := by
  have := D.prob j
  have := D.diffuse j
  exact (D.integrable i j).mono (clip_continuous A).aestronglyMeasurable
    ((ae_distinct (D.μ i) (D.μ j)).mono (clip_le A))

theorem clip_converges (i j : Fin 4) :
    Tendsto (fun A : ℕ => ∫ w, clip A w ∂(D.μ i).prod (D.μ j)) atTop (𝓝 (energy i j)) := by
  have := D.prob j
  have := D.diffuse j
  rw [← D.pair]
  exact tendsto_integral_of_dominated_convergence (fun w => ‖kernel w‖)
    (fun A => (clip_continuous A).aestronglyMeasurable) (D.integrable i j).norm
    (fun A => (ae_distinct (D.μ i) (D.μ j)).mono (clip_le A))
    ((ae_distinct (D.μ i) (D.μ j)).mono clip_limit)

def potential (A : ℕ) (i : Fin 4) (w : ℂ) := ∫ z, clip A (z,w) ∂D.μ i

theorem potential_integrable (A : ℕ) (i j : Fin 4) :
    Integrable (potential D A i) (D.μ j) := by
  have := D.prob i
  have := D.prob j
  exact (clip_integrable D A i j).integral_prod_right

theorem common_cutoff :
    ∃ A : ℕ, ∀ i j : Fin 4, (∫ w, potential D A i w ∂D.μ j) ≤ energy i j + 0.001 := by
  suffices h : ∀ᶠ A : ℕ in atTop, ∀ i j : Fin 4,
      (∫ w, potential D A i w ∂D.μ j) ≤ energy i j + 0.001 from h.exists
  apply Filter.eventually_all.mpr
  intro i
  apply Filter.eventually_all.mpr
  intro j
  have := D.prob i
  have := D.prob j
  filter_upwards [(clip_converges D i j).eventually
    (ge_mem_nhds (show energy i j < energy i j + 0.001 by linarith))] with A ha
  rw [integral_prod_symm _ (clip_integrable D A i j)] at ha
  exact ha

theorem integral_on_ball (i : Fin 4) {L : ℂ → ℝ} (hL : Continuous L) : Integrable L (D.μ i) := by
  have := D.prob i
  have hh : ∀ᵐ z ∂D.μ i, z ∈ Metric.closedBall (0 : ℂ) (exp D.H) := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using D.support i
  have he : IntegrableOn L (Metric.closedBall (0 : ℂ) (exp D.H)) (D.μ i) :=
    hL.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hh] at he

#print axioms clip_continuous
#print axioms clip_exp
#print axioms clip_lower
#print axioms clip_le
#print axioms clip_limit
#print axioms ae_distinct
#print axioms clip_integrable
#print axioms clip_converges
#print axioms potential_integrable
#print axioms common_cutoff
#print axioms integral_on_ball

end DyadicNine.Arch
end

