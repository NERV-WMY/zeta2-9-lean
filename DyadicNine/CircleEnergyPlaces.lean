module

public import DyadicNine.CircleEnergyJensen
public import DyadicNine.CircleEnergyOrbit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
With finitely many angles removed, the six places are distinct
and the target value is regular. Jensen then reduces to five
positive-part integrands and the identity contribution.
-/

@[expose] public noncomputable section
namespace DyadicNine.CircleEnergy

open MeasureTheory Metric Real Set Filter

set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

def heightDen (i : Fin 4) (a : Fin 6) (u : ℝ) :=
  denomSq i u (rowC a) (rowD a)

theorem separated (i : Fin 4) {a b : Fin 6} (hab : a ≠ b) :
    heightDen i a 5 ≠ heightDen i b 5 := by
  fin_cases a <;> fin_cases b <;> try exact (hab rfl).elim
  all_goals norm_num [heightDen, denomSq, rowC, rowD]
  all_goals nlinarith [sq_nonneg (Y i)]

theorem finite_collisions (i : Fin 4) {a b : Fin 6} (hab : a ≠ b) :
    {u ∈ Icc (0:ℝ) 5 | heightDen i a u = heightDen i b u}.Finite := by
  let f := fun u => heightDen i a u - heightDen i b u
  have hf : AnalyticOnNhd ℝ f (Icc 0 5) := by
    intro u _
    unfold f heightDen denomSq
    fun_prop
  have hn : f 5 ≠ 0 := sub_ne_zero.mpr (separated i hab)
  have h5 : (5:ℝ) ∈ Icc 0 5 := by norm_num
  have hc : IsConnected (Icc (0:ℝ) 5) := ⟨⟨_,h5⟩, isPreconnected_Icc⟩
  have hz := hf.preimage_zero_mem_codiscreteWithin hn h5 hc
  refine (isCompact_Icc.finite_sdiff_of_mem_codiscreteWithin hz).subset ?_
  intro u hu
  exact ⟨hu.1, fun e => e (sub_eq_zero.mpr hu.2)⟩

theorem places_injective (i : Fin 4) :
    ∀ᵐ u ∂angle, Function.Injective (place i u) := by
  change ∀ᵐ u ∂angle, ∀ a b, place i u a = place i u b → a = b
  refine ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => ?_
  by_cases hab : a = b
  · exact ae_of_all _ fun _ _ => hab
  have hne : ∀ᵐ u ∂angle,
      u ∉ {x ∈ Icc (0:ℝ) 5 | heightDen i a x = heightDen i b x} := by
    rw [angle, ae_iff]
    simpa only [not_not, ofPred_mem_eq] using
      (finite_collisions i hab).measure_zero (volume.restrict (Ioc 0 1))
  rw [angle] at hne ⊢
  filter_upwards [hne, ae_restrict_mem measurableSet_Ioc] with u hu hw
  intro he
  exfalso
  apply hu
  refine ⟨⟨hw.1.le, hw.2.trans (by norm_num)⟩, ?_⟩
  have hp := congrArg (fun v : ℂ => -log ‖v‖) he
  change -log ‖place i u a‖ = -log ‖place i u b‖ at hp
  rw [place_norm, place_norm, div_eq_mul_inv, div_eq_mul_inv] at hp
  exact inv_injective (mul_left_cancel₀ (Y_pos i).ne' (mul_left_cancel₀ two_pi_pos.ne' hp))

variable {J : ℂ → ℂ}

theorem regular_ae (h : Coordinate J) (i j : Fin 4) :
    ∀ᵐ u ∂angle, J (point i u) ∉ exceptions J j := by
  let : NullSingletonClass (μ J i) := diffuse h i
  have he : ∀ᵐ z ∂μ J i, z ∉ exceptions J j := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using (finite_exceptions h j).measure_zero (μ J i)
  exact ae_of_ae_map (continuous_curve h i).measurable.aemeasurable he

theorem place_value (h : Coordinate J) (i : Fin 4) (u : ℝ) (a : Fin 6) :
    J (place i u a) = J (point i u) := by
  rw [← qval_τ]
  exact ((h.orbit (τ i u) (representative a • τ i u)).mpr ⟨representative a,rfl⟩).symm

def raw (i j : Fin 4) (c x : ℝ) :=
  2*π*(Y i / (x^2+(c*Y i)^2)) - CircleCost.t j

def bump (i j : Fin 4) (c x : ℝ) := max (raw i j c x) 0

def sumBumps (i j : Fin 4) (u : ℝ) :=
  max (CircleCost.t i) (CircleCost.t j) +
  (bump i j 1 (u-2) + bump i j 1 (u-1) + bump i j 1 u + bump i j 1 (u+1)) +
  bump i j 2 (2*u-1)

theorem places_sum (i j : Fin 4) (u : ℝ) :
    (∑ a, max (-log ‖place i u a‖ - CircleCost.t j) 0) + CircleCost.t j =
      sumBumps i j u := by
  have hm : max (CircleCost.t i) (CircleCost.t j) =
      max (CircleCost.t i - CircleCost.t j) 0 + CircleCost.t j := by
    rcases le_total (CircleCost.t i) (CircleCost.t j) with h | h
    · rw [max_eq_right h, max_eq_right (sub_nonpos.mpr h), zero_add]
    rw [max_eq_left h, max_eq_left (sub_nonneg.mpr h), sub_add_cancel]
  rw [sumBumps, hm]
  norm_num [Fin.sum_univ_succ, place_norm, denomSq, rowC, rowD, bump, raw,
    show ∀ k, CircleCost.t k = 2*π*Y k from fun _ => rfl, sub_eq_add_neg]
  ring

theorem potential_ae (h : Coordinate J) (i j : Fin 4) :
    (fun u => potential J j (J (point i u))) =ᵐ[angle] sumBumps i j := by
  have hu : ∀ᵐ u ∂angle, u ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  filter_upwards [hu, places_injective i, regular_ae h i j] with u hw hi hz
  exact (finite_jensen h hz (place i u) hi (fun _ => qval_ne _)
    (place_value h i u) (place_complete h i j hw)).trans (places_sum i j u)

theorem energy_integral (h : Coordinate J) (i j : Fin 4) :
    (∫ w, Arch.kernel w ∂(μ J i).prod (μ J j)) = ∫ u in (0:ℝ)..1, sumBumps i j u := by
  let : IsProbabilityMeasure (μ J i) := prob h i
  let : IsProbabilityMeasure (μ J j) := prob h j
  rw [integral_prod _ (integrable h i j), intervalIntegral.integral_of_le zero_le_one]
  calc
    _ = ∫ u, potential J j (J (point i u)) ∂angle :=
      integral_map (continuous_curve h i).measurable.aemeasurable
        (integrable h i j).integral_prod_left.aestronglyMeasurable
    _ = _ := integral_congr_ae (potential_ae h i j)

#print axioms heightDen
#print axioms separated
#print axioms finite_collisions
#print axioms places_injective
#print axioms regular_ae
#print axioms place_value
#print axioms raw
#print axioms bump
#print axioms sumBumps
#print axioms places_sum
#print axioms potential_ae
#print axioms energy_integral

end DyadicNine.CircleEnergy
end
