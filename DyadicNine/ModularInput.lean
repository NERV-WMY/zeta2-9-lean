module

public import DyadicNine.CircleEnergyData
public import DyadicNine.Ramanujan
public import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
The normalized modular coordinate on the q-disc. The discriminant
has a simple zero at the origin and no zero on the punctured disc.
-/

@[expose] public noncomputable section
namespace DyadicNine.ModularInput

open UpperHalfPlane ModularForm Filter
open Function.Periodic (qParam invQParam im_invQParam_pos_of_norm_lt_one qParam_right_inv qParam_ne_zero)
open scoped MatrixGroups Topology PowerSeries

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

def e4 : ℂ → ℂ := cuspFunction 1 E₄
def e6 : ℂ → ℂ := cuspFunction 1 E₆
def delta : ℂ → ℂ := cuspFunction 1 discriminant

def J (q : ℂ) : ℂ := e4 q ^ 3 / delta q

variable {q : ℂ}

theorem hasSum_form {k : ℤ} (f : ModularForm 𝒮ℒ k) (F : ℚ⟦X⟧)
    (hf : PowerSeries.map (Rat.castHom ℂ) F = qExpansion 1 f)
    (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => (F.coeff n : ℂ) * q^n) (cuspFunction 1 f q) := by
  have h := UpperHalfPlane.hasSum_qExpansion_of_norm_lt one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_SL)
    (ModularFormClass.holo f) (ModularFormClass.bdd_at_infty f) hq
  rw [← hf] at h
  simpa only [PowerSeries.coeff_map, Rat.coe_castHom, smul_eq_mul] using h

theorem hasSum_e4 (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => (Ramanujan.e4.coeff n : ℂ) * q^n) (e4 q) :=
  hasSum_form E₄ _ Ramanujan.map_e4 hq

theorem hasSum_e6 (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => (Ramanujan.e6.coeff n : ℂ) * q^n) (e6 q) :=
  hasSum_form E₆ _ Ramanujan.map_e6 hq

theorem hasSum_delta (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => (Ramanujan.delta.coeff n : ℂ) * q^n) (delta q) :=
  hasSum_form (CuspForm.discriminant : ModularForm 𝒮ℒ 12) _ Ramanujan.map_delta hq

theorem analytic_form {k : ℤ} (f : ModularForm 𝒮ℒ k) :
    AnalyticOnNhd ℂ (cuspFunction 1 f) (Metric.ball 0 1) := by
  have h : DifferentiableOn ℂ (cuspFunction 1 f) (Metric.ball 0 1) :=
    fun _ hz => (ModularFormClass.differentiableAt_cuspFunction f one_pos
      one_mem_strictPeriods_SL (mem_ball_zero_iff.mp hz)).differentiableWithinAt
  exact fun _ hz => h.analyticAt (Metric.isOpen_ball.mem_nhds hz)

theorem analytic_e4 : AnalyticOnNhd ℂ e4 (Metric.ball 0 1) := analytic_form E₄

theorem analytic_e6 : AnalyticOnNhd ℂ e6 (Metric.ball 0 1) := analytic_form E₆

theorem analytic_delta : AnalyticOnNhd ℂ delta (Metric.ball 0 1) :=
  analytic_form (CuspForm.discriminant : ModularForm 𝒮ℒ 12)

theorem e4_qParam (z : ℍ) : e4 (qParam 1 z) = E₄ z :=
  SlashInvariantFormClass.eq_cuspFunction E₄ z one_mem_strictPeriods_SL one_ne_zero

theorem e6_qParam (z : ℍ) : e6 (qParam 1 z) = E₆ z :=
  SlashInvariantFormClass.eq_cuspFunction E₆ z one_mem_strictPeriods_SL one_ne_zero

theorem delta_qParam (z : ℍ) : delta (qParam 1 z) = discriminant z :=
  SlashInvariantFormClass.eq_cuspFunction CuspForm.discriminant z one_mem_strictPeriods_SL
    one_ne_zero

theorem J_qParam (z : ℍ) : J (qParam 1 z) = E₄ z ^ 3 / discriminant z := by
  rw [J, e4_qParam, delta_qParam]

theorem exists_qParam (hq : ‖q‖ < 1) (hn : q ≠ 0) : ∃ z : ℍ, qParam 1 z = q :=
  ⟨⟨invQParam 1 q, im_invQParam_pos_of_norm_lt_one one_pos hq hn⟩,
    qParam_right_inv one_ne_zero hn⟩

theorem delta_ne (hq : ‖q‖ < 1) (hn : q ≠ 0) : delta q ≠ 0 := by
  obtain ⟨z,rfl⟩ := exists_qParam hq hn
  rw [delta_qParam]
  exact discriminant_ne_zero z

theorem e4_zero : e4 0 = 1 := by
  have h := Ramanujan.coeff_E4 0
  rw [qExpansion_coeff] at h
  simpa [e4] using h

theorem delta_zero : delta 0 = 0 := by
  have h := congrArg (PowerSeries.coeff 0) Ramanujan.map_delta
  rw [PowerSeries.coeff_map, Ramanujan.coeff_delta_zero, map_zero, qExpansion_coeff] at h
  simpa [delta] using h.symm

theorem delta_deriv : deriv delta 0 = 1 := by
  have h := discriminant_qExpansion_coeff_one
  rw [qExpansion_coeff] at h
  simpa [delta] using h

theorem dslope_eq (hn : q ≠ 0) : dslope delta 0 q = delta q / q := by
  rw [dslope_of_ne _ hn, slope_def_field, delta_zero, sub_zero, sub_zero]

theorem dslope_ne (hq : ‖q‖ < 1) : dslope delta 0 q ≠ 0 := by
  by_cases hn : q = 0
  · rw [hn, dslope_same, delta_deriv]
    exact one_ne_zero
  rw [dslope_eq hn]
  exact div_ne_zero (delta_ne hq hn) hn

theorem numerator_formula :
    CircleEnergy.numerator J = fun q => e4 q ^ 3 / dslope delta 0 q := by
  funext q
  by_cases hn : q = 0
  · simp [CircleEnergy.numerator, hn, e4_zero, dslope_same, delta_deriv]
  rw [CircleEnergy.numerator, ite_eq_right hn, J, dslope_eq hn, div_div_eq_mul_div]
  ring

theorem analytic : AnalyticOnNhd ℂ (CircleEnergy.numerator J) (Metric.ball 0 1) := by
  rw [numerator_formula]
  exact fun q hq => ((analytic_e4 q hq).pow 3).div
    ((analytic_delta q hq).dslope 0) (dslope_ne (mem_ball_zero_iff.mp hq))

theorem invariant (γ : SL(2, ℤ)) (z : ℍ) :
    J (qParam 1 (γ • z : ℍ)) = J (qParam 1 z) := by
  have hγ : (γ : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨γ,rfl⟩
  have h4 := SlashInvariantForm.slash_action_eqn'' E₄ hγ z
  have hD := SlashInvariantForm.slash_action_eqn'' CuspForm.discriminant hγ z
  let w := denom (γ : GL (Fin 2) ℝ) z
  have hw : w ≠ 0 := denom_ne_zero _ _
  change E₄ (γ • z) = w^(4:ℤ)*E₄ z at h4
  change discriminant (γ • z) = w^(12:ℤ)*discriminant z at hD
  rw [J_qParam, J_qParam, h4, hD, mul_pow, show (w^(4:ℤ))^3 = w^(12:ℤ) by norm_num; ring,
    mul_div_mul_left _ _ (zpow_ne_zero _ hw)]

theorem tendsto :
    Tendsto (fun z : ℍ => ‖J (qParam 1 z)‖) atImInfty atTop := by
  have hq := qParam_tendsto_atImInfty (h := 1) one_pos
  have hn := ((analytic 0 (Metric.mem_ball_self zero_lt_one)).continuousAt.tendsto.comp hq).norm
  have h1 : CircleEnergy.numerator J 0 = 1 := by simp [CircleEnergy.numerator]
  rw [h1, norm_one] at hn
  apply tendsto_atTop.mpr
  intro m
  filter_upwards [(hq.norm.const_mul m).eventually_lt hn (by simp)] with z hz
  change m * ‖qParam 1 z‖ < ‖CircleEnergy.numerator J (qParam 1 z)‖ at hz
  have hne : qParam 1 z ≠ 0 := qParam_ne_zero _
  rw [CircleEnergy.numerator, ite_eq_right hne, norm_mul, mul_comm m] at hz
  exact ((mul_lt_mul_iff_right₀ (norm_pos_iff.mpr hne)).mp hz).le

#print axioms hasSum_form
#print axioms hasSum_e4
#print axioms hasSum_e6
#print axioms hasSum_delta
#print axioms analytic_form
#print axioms analytic_e4
#print axioms analytic_e6
#print axioms analytic_delta
#print axioms e4_qParam
#print axioms e6_qParam
#print axioms delta_qParam
#print axioms J_qParam
#print axioms exists_qParam
#print axioms delta_ne
#print axioms e4_zero
#print axioms delta_zero
#print axioms delta_deriv
#print axioms dslope_eq
#print axioms dslope_ne
#print axioms numerator_formula
#print axioms analytic
#print axioms invariant
#print axioms tendsto

end DyadicNine.ModularInput
end
