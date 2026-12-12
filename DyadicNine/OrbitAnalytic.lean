module

public import DyadicNine.CircleEnergyData
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.DiscreteSubset

/-!
The analytic ingredients for separation. For the pullback of a
normalized q-coordinate, openness holds even at critical points.
The possible exceptions to local injectivity have countable image.
-/

@[expose] public noncomputable section
namespace DyadicNine.OrbitAnalytic

open Filter Set Topology UpperHalfPlane CircleEnergy Function.Periodic Metric
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

theorem inj_local {f : ℂ → ℂ} {x : ℂ} (h : AnalyticAt ℂ f x) (hd : deriv f x ≠ 0) :
    ∃ U : Set ℂ, IsOpen U ∧ x ∈ U ∧ InjOn f U := by
  have hi := h.hasStrictDerivAt.eventually_left_inverse hd
  obtain ⟨U,hu,ho,hx⟩ := _root_.mem_nhds_iff.mp hi
  refine ⟨U,ho,hx,?_⟩
  intro a ha b hb he
  exact (hu ha : HasStrictDerivAt.localInverse f _ x h.hasStrictDerivAt hd (f a) = a).symm.trans
    ((congrArg (HasStrictDerivAt.localInverse f _ x h.hasStrictDerivAt hd) he).trans (hu hb))

theorem critical_countable {f : ℂ → ℂ} {U : Set ℂ} (h : AnalyticOnNhd ℂ f U)
    (ho : IsOpen U) (hc : IsPreconnected U) (hn : ¬∃ a, ∀ x ∈ U, f x = a) :
    (f '' {x ∈ U | deriv f x = 0}).Countable := by
  apply Set.Countable.image
  apply (isLindelof_iff_lindelofSpace.mpr (by infer_instance)).countable_of_isDiscrete
  rw [isDiscrete_iff_nhdsNE]
  intro x hx
  by_contra ne
  have hh := frequently_mem_iff_neBot.mpr (Filter.neBot_iff.mpr ne)
  have he := h.deriv.eqOn_zero_of_preconnected_of_frequently_eq_zero hc hx.1
    (hh.mono fun _ hy => hy.2)
  exact hn (ho.exists_is_const_of_deriv_eq_zero hc h.differentiableOn he)

def pull (J : ℂ → ℂ) (z : ℂ) := numerator J (qParam 1 z) / qParam 1 z
def val (J : ℂ → ℂ) (z : ℍ) := J (qParam 1 z)

variable {J : ℂ → ℂ}

theorem pull_eq (J : ℂ → ℂ) (z : ℍ) : pull J z = val J z := by
  rw [pull, val, numerator, ite_eq_right (qParam_ne_zero _), mul_div_cancel_left₀ _ (qParam_ne_zero _)]

theorem pull_analytic (h : AnalyticOnNhd ℂ (numerator J) (ball 0 1)) :
    AnalyticOnNhd ℂ (pull J) upperHalfPlaneSet := by
  intro z hz
  have hz' : qParam 1 z ∈ ball (0:ℂ) 1 :=
    mem_ball_zero_iff.mpr (Function.Periodic.norm_qParam_lt_one one_pos hz)
  have hq : AnalyticAt ℂ (qParam 1) z := differentiable_qParam.analyticAt _
  exact ((h _ hz').comp hq).div hq (qParam_ne_zero _)

theorem pull_varies (ht : Tendsto (fun z => ‖val J z‖) atImInfty atTop) :
    ¬∃ a, ∀ x ∈ upperHalfPlaneSet, pull J x = a := by
  rintro ⟨a,ha⟩
  obtain ⟨z,hz⟩ := (ht.eventually (eventually_gt_atTop ‖a‖)).exists
  have he := ha z z.im_pos
  rw [pull_eq] at he
  change ‖a‖ < ‖val J z‖ at hz
  rw [he] at hz
  exact lt_irrefl _ hz

theorem plane_connected : IsPreconnected upperHalfPlaneSet :=
  range_coe ▸ isPreconnected_range continuous_coe

theorem open_val (h : AnalyticOnNhd ℂ (numerator J) (ball 0 1))
    (ht : Tendsto (fun z => ‖val J z‖) atImInfty atTop) : IsOpenMap (val J) := by
  have hh := ((pull_analytic h).is_constant_or_isOpen plane_connected).resolve_left
    (pull_varies ht)
  intro V hv
  have he : val J '' V = pull J '' (UpperHalfPlane.coe '' V) := by
    rw [image_image]
    simp only [pull_eq]
  rw [he]
  exact hh _ (fun _ ⟨z,_,he⟩ => he ▸ z.im_pos) (isOpenEmbedding_coe.isOpenMap _ hv)

theorem continuous_val (h : AnalyticOnNhd ℂ (numerator J) (ball 0 1)) :
    Continuous (val J) := by
  have hc := (pull_analytic h).continuousOn.comp_continuous continuous_coe
    (fun z => show (z:ℂ) ∈ upperHalfPlaneSet from z.im_pos)
  simpa only [Function.comp_def, pull_eq] using hc

theorem regular_val (h : AnalyticOnNhd ℂ (numerator J) (ball 0 1))
    (ht : Tendsto (fun z => ‖val J z‖) atImInfty atTop) :
    ∃ C : Set ℂ, C.Countable ∧ ∀ z, val J z ∉ C →
      ∃ U : Set ℍ, IsOpen U ∧ z ∈ U ∧ InjOn (val J) U := by
  have ha := pull_analytic h
  refine ⟨_, critical_countable ha isOpen_upperHalfPlaneSet plane_connected
    (pull_varies ht), ?_⟩
  intro z hz
  have hd : deriv (pull J) z ≠ 0 := fun e => hz ⟨z, ⟨z.im_pos, e⟩, pull_eq J z⟩
  obtain ⟨U,ho,hu,hi⟩ := inj_local (ha z z.im_pos) hd
  refine ⟨UpperHalfPlane.coe ⁻¹' U, ho.preimage continuous_coe, hu, ?_⟩
  intro a ha b hb e
  exact isEmbedding_coe.injective (hi ha hb (by rwa [pull_eq, pull_eq]))

#print axioms inj_local
#print axioms critical_countable
#print axioms pull_eq
#print axioms pull_analytic
#print axioms pull_varies
#print axioms plane_connected
#print axioms open_val
#print axioms continuous_val
#print axioms regular_val

end DyadicNine.OrbitAnalytic
end
