module

public import DyadicNine.CircleEnergyMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
Jensen's formula on a single circle, including zeros on the circle.
The uniform upper bound together with the nonnegative mean controls
the integral of the absolute value of the logarithm.
-/

@[expose] public noncomputable section
namespace DyadicNine.CircleEnergy

open MeasureTheory Metric Set Real Filter MeromorphicOn
open scoped Topology

set_option maxHeartbeats 750000
set_option maxRecDepth 4096

variable {J : ℂ → ℂ}

def potential (J : ℂ → ℂ) (i : Fin 4) (z : ℂ) : ℝ :=
  ∫ y, Arch.kernel (z,y) ∂μ J i

def term (J : ℂ → ℂ) (i : Fin 4) (z q : ℂ) : ℝ :=
  (divisor (test J z) (disc i) q : ℝ) * log (radius i * ‖q‖⁻¹)

theorem radial_average (i : Fin 4) (f : ℂ → ℝ) :
    (∫ u, f (point i u) ∂angle) = circleAverage f 0 (radius i) := by
  rw [angle, ← intervalIntegral.integral_of_le zero_le_one, circleAverage]
  simpa only [point, mul_zero, mul_one] using
    intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
      (fun t => f (circleMap 0 (radius i) t)) two_pi_pos.ne'

theorem test_integrable (h : Coordinate J) (i : Fin 4) (z : ℂ) :
    Integrable (fun u => log ‖test J z (point i u)‖) angle := by
  have ha : MeromorphicOn (test J z) (sphere 0 |radius i|) :=
    fun q hq => (test_analytic h z i).meromorphicOn q (sphere_subset_closedBall hq)
  have hc : IntervalIntegrable
      (fun t => log ‖test J z (circleMap 0 (radius i) t)‖) volume 0 (2*π) :=
    ha.circleIntegrable_log_norm
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
  simpa only [point, zero_div, div_self two_pi_pos.ne'] using hc.comp_mul_left (c := 2*π)

theorem kernel_measurable : Measurable Arch.kernel := by
  unfold Arch.kernel
  fun_prop

theorem section_measurable (z : ℂ) : Measurable (fun y => Arch.kernel (z,y)) :=
  kernel_measurable.comp (measurable_const.prodMk measurable_id)

theorem test_ae (h : Coordinate J) (i : Fin 4) (z : ℂ) :
    (fun u => Arch.kernel (z, J (point i u))) =ᵐ[angle]
      (fun u => log ‖test J z (point i u)‖ + CircleCost.t i) := by
  let : NullSingletonClass (μ J i) := diffuse h i
  have he : ∀ᵐ u ∂angle, J (point i u) ≠ z :=
    ae_of_ae_map (continuous_curve h i).measurable.aemeasurable ((μ J i).ae_ne z)
  filter_upwards [he] with u hu
  change log ‖z - J (point i u)‖ = _
  rw [norm_sub_rev, test_eq J z (point_ne i u), norm_mul,
    log_mul (norm_ne_zero_iff.mpr (point_ne i u)) (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hu)),
    norm_point, radius_log]
  ring

theorem section_integrable (h : Coordinate J) (i : Fin 4) (z : ℂ) :
    Integrable (fun y => Arch.kernel (z,y)) (μ J i) := by
  let : IsProbabilityMeasure angle := angle_prob
  rw [μ, integrable_map_measure (section_measurable z).aestronglyMeasurable
    (continuous_curve h i).measurable.aemeasurable]
  exact ((test_integrable h i z).add (integrable_const (CircleCost.t i))).congr
    (test_ae h i z).symm

theorem test_divisor_zero (h : Coordinate J) (i : Fin 4) (z : ℂ) {q : ℂ}
    (he : test J z q ≠ 0) : divisor (test J z) (disc i) q = 0 := by
  by_cases hq : q ∈ disc i
  · rw [(test_analytic h z i).divisor_apply hq, analyticOrderAt_eq_zero.mpr (Or.inr he)]
    simp
  exact Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hq

theorem jensen (h : Coordinate J) (i : Fin 4) (z : ℂ) :
    potential J i z = (∑ᶠ q, term J i z q) + CircleCost.t i := by
  let : IsProbabilityMeasure angle := angle_prob
  rw [potential, μ, integral_map (continuous_curve h i).measurable.aemeasurable
    (section_measurable z).aestronglyMeasurable, integral_congr_ae (test_ae h i z),
    integral_add (test_integrable h i z) (integrable_const _)]
  have h0 : test J z 0 ≠ 0 := by rw [test_zero]; exact one_ne_zero
  have ht := (test_analytic h z i 0 (center i)).meromorphicTrailingCoeffAt_of_ne_zero h0
  have hv : divisor (test J z) (closedBall (0:ℂ) |radius i|) (0:ℂ) = 0 :=
    test_divisor_zero h i z h0
  rw [radial_average i (fun q => log ‖test J z q‖), MeromorphicOn.circleAverage_log_norm
    (radius_pos i).ne' (test_analytic h z i).meromorphicOn, ht, test_zero]
  simp [term, disc, hv]
  rfl

theorem term_nonneg (h : Coordinate J) (i : Fin 4) (z q : ℂ) :
    0 ≤ term J i z q := by
  unfold term
  by_cases hq : q ∈ disc i
  · have hn : 0 ≤ divisor (test J z) (disc i) q := (test_analytic h z i).divisor_nonneg q
    refine mul_nonneg (by exact_mod_cast hn) ?_
    by_cases h0 : q = 0
    · simp [h0]
    apply log_nonneg
    rw [← div_eq_mul_inv]
    exact (one_le_div (norm_pos_iff.mpr h0)).mpr ((mem_disc_iff i q).mp hq)
  rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hq, Int.cast_zero, zero_mul]

theorem potential_nonneg (h : Coordinate J) (i : Fin 4) (z : ℂ) : 0 ≤ potential J i z := by
  rw [jensen h]
  exact add_nonneg (finsum_nonneg (term_nonneg h i z)) (CircleCost.t_pos i).le

theorem integrable (h : Coordinate J) (i j : Fin 4) :
    Integrable Arch.kernel ((μ J i).prod (μ J j)) := by
  let : IsProbabilityMeasure (μ J i) := prob h i
  let : IsProbabilityMeasure (μ J j) := prob h j
  obtain ⟨H,_,hs⟩ := support h
  have hm : AEStronglyMeasurable Arch.kernel ((μ J i).prod (μ J j)) :=
    kernel_measurable.aestronglyMeasurable
  apply (integrable_prod_iff hm).mpr
  refine ⟨ae_of_all _ (section_integrable h j), ?_⟩
  refine (integrable_const (4 * exp H)).mono' hm.norm.integral_prod_right' ?_
  filter_upwards [hs i] with z hz
  have hs' := section_integrable h j z
  have hbound : (∫ y, ‖Arch.kernel (z,y)‖ ∂μ J j) ≤
      ∫ y, 4 * exp H - Arch.kernel (z,y) ∂μ J j := by
    apply integral_mono_ae hs'.norm ((integrable_const _).sub hs')
    filter_upwards [hs j] with y hy
    have hu : Arch.kernel (z,y) ≤ 2 * exp H :=
      (log_le_self (norm_nonneg (z-y))).trans ((norm_sub_le z y).trans (by linarith))
    change ‖Arch.kernel (z,y)‖ ≤ 4*exp H - Arch.kernel (z,y)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [exp_pos H]
  rw [integral_sub (integrable_const _) hs', integral_const, probReal_univ, one_smul] at hbound
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  exact hbound.trans (sub_le_self _ (potential_nonneg h j z))

theorem term_eq (h : Coordinate J) {i : Fin 4} {z q : ℂ} (hz : z ∉ exceptions J i)
    (hq : q ≠ 0) (he : J q = z) :
    term J i z q = max (-log ‖q‖ - CircleCost.t i) 0 := by
  have hq' := norm_pos_iff.mpr hq
  unfold term
  by_cases hd : q ∈ disc i
  · have h0 : test J z q = 0 := by rw [test_eq J z hq, he, sub_self, mul_zero]
    have h₁ : divisor (test J z) (disc i) q = 1 := by
      rw [(test_analytic h z i).divisor_apply hd, regular h hz hd h0]
      simp
    have hh := log_le_log hq' ((mem_disc_iff i q).mp hd)
    rw [radius_log] at hh
    rw [h₁, Int.cast_one, one_mul, log_mul (radius_pos i).ne' (inv_ne_zero hq'.ne'),
      radius_log, log_inv, max_eq_left (by linarith)]
    ring
  have hh := log_le_log (radius_pos i) (le_of_not_ge (mt (mem_disc_iff i q).mpr hd))
  rw [radius_log] at hh
  rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hd,
    Int.cast_zero, zero_mul, max_eq_right (by linarith)]

theorem finite_jensen (h : Coordinate J) {i : Fin 4} {z : ℂ} (hz : z ∉ exceptions J i)
    {ι : Type*} [Fintype ι] (Q : ι → ℂ) (hi : Function.Injective Q)
    (hne : ∀ a, Q a ≠ 0) (he : ∀ a, J (Q a) = z)
    (hc : ∀ q, q ≠ 0 → ‖q‖ < radius i → J q = z → q ∈ range Q) :
    potential J i z =
      (∑ a, max (-log ‖Q a‖ - CircleCost.t i) 0) + CircleCost.t i := by
  classical
  have hs : Function.support (term J i z) ⊆ ↑(Finset.univ.image Q) := by
    intro q hq
    have hterm : term J i z q ≠ 0 := hq
    have ht : test J z q = 0 := by
      by_contra hn
      exact hterm (by rw [term, test_divisor_zero h i z hn, Int.cast_zero, zero_mul])
    have hq0 : q ≠ 0 := by
      rintro rfl
      rw [test_zero] at ht
      exact one_ne_zero ht
    have hJ : J q = z := by
      rwa [test_eq J z hq0, mul_eq_zero, or_iff_right hq0, sub_eq_zero] at ht
    have hr : ‖q‖ < radius i := by
      by_contra! hn
      have hh := log_le_log (radius_pos i) hn
      rw [radius_log] at hh
      exact hterm (by rw [term_eq h hz hq0 hJ, max_eq_right (by linarith)])
    obtain ⟨a,ha⟩ := hc q hq0 hr hJ
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩
  rw [jensen h, finsum_eq_sum_of_support_subset _ hs, Finset.sum_image hi.injOn]
  exact congrArg (· + CircleCost.t i)
    (Finset.sum_congr rfl (fun a _ => term_eq h hz (hne a) (he a)))

#print axioms potential
#print axioms term
#print axioms radial_average
#print axioms test_integrable
#print axioms kernel_measurable
#print axioms section_measurable
#print axioms test_ae
#print axioms section_integrable
#print axioms test_divisor_zero
#print axioms jensen
#print axioms term_nonneg
#print axioms potential_nonneg
#print axioms integrable
#print axioms term_eq
#print axioms finite_jensen

end DyadicNine.CircleEnergy
end
