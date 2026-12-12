module

public import Mathlib.NumberTheory.ModularForms.RamanujanFormula
public import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
public import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
From normalized derivatives on the upper half-plane to the Euler operator
on power series. All q-expansions have strict period one.
-/

@[expose] public noncomputable section
namespace DyadicNine.Ramanujan

open UpperHalfPlane hiding I σ
open Function Filter Complex ModularForm EisensteinSeries
open scoped Real Topology Manifold PowerSeries ArithmeticFunction.sigma

def euler {K : Type*} [CommRing K] (f : K⟦X⟧) : K⟦X⟧ :=
  PowerSeries.X * PowerSeries.derivative f

theorem coeff_euler {K : Type*} [CommRing K] (f : K⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (euler f) = n * PowerSeries.coeff n f := by
  unfold euler
  cases n with
  | zero => rw [Nat.cast_zero, zero_mul, PowerSeries.coeff_zero_X_mul]
  | succ n =>
    rw [mul_comm PowerSeries.X, ← pow_one (PowerSeries.X : K⟦X⟧),
      PowerSeries.coeff_mul_X_pow, PowerSeries.coeff_derivative, Nat.cast_succ, mul_comm]

theorem iteratedDeriv_euler_zero {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    iteratedDeriv n (id * deriv g) 0 = n * iteratedDeriv n g 0 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [iteratedDeriv_mul contDiffAt_id hg.deriv.contDiffAt, Finset.sum_eq_single 1]
    · simp [iteratedDeriv_id, iteratedDeriv_succ', Nat.choose_one_right]
    · intro i _ hi
      simp [iteratedDeriv_id, hi]
    · intro h
      exact (h (Finset.mem_range.mpr (by omega))).elim

variable {f g : ℍ → ℂ}

/-- Differentiate the periodic pullback along the exponential and extend
    the result to the cusp by the separate zero-limit theorem. -/
theorem cusp_normalizedDeriv (hp : Periodic (f ∘ ofComplex) ((1 : ℝ) : ℂ))
    (hf : MDiff f) (hb : IsBoundedAtImInfty f) :
    cuspFunction 1 (Derivative.normalizedDerivOfComplex f) =ᶠ[𝓝 0]
      id * deriv (cuspFunction 1 f) := by
  have hc : cuspFunction 1 f ∘ Periodic.qParam 1 = f ∘ ofComplex :=
    funext fun z => Periodic.eq_cuspFunction one_ne_zero hp z
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with q hq
  change cuspFunction 1 _ q = q * deriv (cuspFunction 1 f) q
  by_cases hn : q = 0
  · rw [hn, zero_mul]
    exact (Derivative.isZeroAtImInfty_normalizedDerivOfComplex hf hb).cuspFunction_apply_zero one_pos
  let z := Periodic.invQParam 1 q
  have hz : 0 < z.im :=
    Periodic.im_invQParam_pos_of_norm_lt_one one_pos (mem_ball_zero_iff.mp hq) hn
  have he : Periodic.qParam 1 z = q := Periodic.qParam_right_inv one_ne_zero hn
  have hd : DifferentiableAt ℂ (cuspFunction 1 f) (Periodic.qParam 1 z) :=
    differentiableAt_cuspFunction one_pos hp hf hb (Periodic.norm_qParam_lt_one one_pos hz)
  have hq' : HasDerivAt (Periodic.qParam 1)
      (Periodic.qParam 1 z * (2 * π * I)) z := by
    change HasDerivAt (fun x : ℂ => Periodic.qParam 1 x) _ _
    simpa [Periodic.qParam] using ((hasDerivAt_id' z).const_mul (2 * π * I)).cexp
  have h := (hd.hasDerivAt.comp z hq').deriv
  rw [hc, he] at h
  rw [cuspFunction, Periodic.cuspFunction_eq_of_ne_zero _ _ hn, comp_apply]
  change Derivative.normalizedDerivOfComplex f (ofComplex z) = _
  rw [Derivative.normalizedDerivOfComplex, ofComplex_apply_of_im_pos hz]
  change (2 * π * I)⁻¹ * deriv (f ∘ ofComplex) z = _
  rw [h]
  field_simp [two_pi_I_ne_zero]

theorem qExpansion_normalizedDeriv (hp : Periodic (f ∘ ofComplex) ((1 : ℝ) : ℂ))
    (hf : MDiff f) (hb : IsBoundedAtImInfty f) :
    qExpansion 1 (Derivative.normalizedDerivOfComplex f) = euler (qExpansion 1 f) := by
  ext n
  rw [coeff_euler, qExpansion_coeff, qExpansion_coeff,
    (cusp_normalizedDeriv hp hf hb).iteratedDeriv_eq n,
    iteratedDeriv_euler_zero (analyticAt_cuspFunction_zero one_pos hp hf hb), mul_left_comm]

theorem analytic_cusp_mul (hf : AnalyticAt ℂ (cuspFunction 1 f) 0)
    (hg : AnalyticAt ℂ (cuspFunction 1 g) 0) :
    AnalyticAt ℂ (cuspFunction 1 (f * g)) 0 := by
  rw [cuspFunction_mul hf.continuousAt hg.continuousAt]
  exact hf.mul hg

theorem qExpansion_scale_sub (a : ℂ) (hf : AnalyticAt ℂ (cuspFunction 1 f) 0)
    (hg : AnalyticAt ℂ (cuspFunction 1 g) 0) :
    qExpansion 1 (a • (f - g)) = PowerSeries.C a * (qExpansion 1 f - qExpansion 1 g) := by
  have hs : AnalyticAt ℂ (cuspFunction 1 (f - g)) 0 := by
    rw [cuspFunction_sub hf.continuousAt hg.continuousAt]
    exact hf.sub hg
  rw [UpperHalfPlane.qExpansion_smul hs, UpperHalfPlane.qExpansion_sub hf hg,
    PowerSeries.smul_eq_C_mul]

theorem analytic_E2 : AnalyticAt ℂ (cuspFunction 1 E2) 0 :=
  analyticAt_cuspFunction_zero one_pos (by simpa using E2_periodic)
    E2_mdifferentiable isBoundedAtImInfty_E2

theorem analytic_E4 : AnalyticAt ℂ (cuspFunction 1 E₄) 0 :=
  ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL

theorem analytic_E6 : AnalyticAt ℂ (cuspFunction 1 E₆) 0 :=
  ModularFormClass.analyticAt_cuspFunction_zero E₆ one_pos one_mem_strictPeriods_SL

theorem coeff_E2 (n : ℕ) :
    (qExpansion 1 E2).coeff n = if n = 0 then 1 else -24 * (σ 1 n : ℂ) := by
  let c : ℕ → ℂ := fun m => if m = 0 then 1 else -24 * (σ 1 m : ℂ)
  have hs : ∀ z : ℍ, HasSum (fun m => c m • Periodic.qParam 1 z ^ m) (E2 z) := by
    intro z
    simpa only [c, Periodic.qParam, ofReal_one, div_one] using hasSum_qExpansion_E2 z
  have h := (hasFPowerSeriesOnBall_cuspFunction one_pos analytic_E2 hs).hasFPowerSeriesAt
  have h' : HasFPowerSeriesAt (cuspFunction 1 E2)
      (FormalMultilinearSeries.ofScalars ℂ fun k => (qExpansion 1 E2).coeff k) 0 := by
    simpa [qExpansion_coeff, div_eq_mul_inv, mul_comm] using analytic_E2.hasFPowerSeriesAt
  have he := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff n)
    (h'.eq_formalMultilinearSeries h)
  simpa only [FormalMultilinearSeries.coeff_ofScalars] using he

theorem coeff_E4 (n : ℕ) :
    (qExpansion 1 E₄).coeff n = if n = 0 then 1 else 240 * (σ 3 n : ℂ) := by
  rw [E_qExpansion_coeff _ ⟨2, rfl⟩]
  norm_num [show bernoulli 4 = -1 / 30 by decide +kernel]

theorem coeff_E6 (n : ℕ) :
    (qExpansion 1 E₆).coeff n = if n = 0 then 1 else -504 * (σ 5 n : ℂ) := by
  rw [E_qExpansion_coeff _ ⟨3, rfl⟩]
  norm_num [show bernoulli 6 = 1 / 42 by decide +kernel]

theorem euler_E2 : euler (qExpansion 1 E2) =
    PowerSeries.C (12 : ℂ)⁻¹ * ((qExpansion 1 E2) ^ 2 - qExpansion 1 E₄) := by
  have hp : Periodic (E2 ∘ ofComplex) ((1 : ℝ) : ℂ) := by simpa using E2_periodic
  rw [← qExpansion_normalizedDeriv hp E2_mdifferentiable isBoundedAtImInfty_E2,
    Derivative.normalizedDerivOfComplex_E₂, pow_two,
    qExpansion_scale_sub _ (analytic_cusp_mul analytic_E2 analytic_E2) analytic_E4,
    UpperHalfPlane.qExpansion_mul analytic_E2 analytic_E2, pow_two]

theorem euler_E4 : euler (qExpansion 1 E₄) =
    PowerSeries.C (3 : ℂ)⁻¹ * (qExpansion 1 E2 * qExpansion 1 E₄ - qExpansion 1 E₆) := by
  have hp := SlashInvariantFormClass.periodic_comp_ofComplex E₄ one_mem_strictPeriods_SL
  have hb : IsBoundedAtImInfty (E₄ : ℍ → ℂ) := (tendsto_E_atImInfty (k := 4)).isBigO_one ℝ
  rw [← qExpansion_normalizedDeriv hp E₄.holo' hb,
    Derivative.normalizedDerivOfComplex_E₄,
    qExpansion_scale_sub _ (analytic_cusp_mul analytic_E2 analytic_E4) analytic_E6,
    UpperHalfPlane.qExpansion_mul analytic_E2 analytic_E4]

theorem euler_E6 : euler (qExpansion 1 E₆) =
    PowerSeries.C (2 : ℂ)⁻¹ * (qExpansion 1 E2 * qExpansion 1 E₆ - qExpansion 1 E₄ ^ 2) := by
  have hp := SlashInvariantFormClass.periodic_comp_ofComplex E₆ one_mem_strictPeriods_SL
  have hb : IsBoundedAtImInfty (E₆ : ℍ → ℂ) := (tendsto_E_atImInfty (k := 6)).isBigO_one ℝ
  rw [← qExpansion_normalizedDeriv hp E₆.holo' hb,
    Derivative.normalizedDerivOfComplex_E₆, pow_two,
    qExpansion_scale_sub _ (analytic_cusp_mul analytic_E2 analytic_E6)
      (analytic_cusp_mul analytic_E4 analytic_E4),
    UpperHalfPlane.qExpansion_mul analytic_E2 analytic_E6,
    UpperHalfPlane.qExpansion_mul analytic_E4 analytic_E4, pow_two]

theorem qExpansion_discriminant : qExpansion 1 discriminant =
    PowerSeries.C (1728 : ℂ)⁻¹ * ((qExpansion 1 E₄) ^ 3 - (qExpansion 1 E₆) ^ 2) := by
  have he : discriminant = (1728 : ℂ)⁻¹ •
      ((E₄ : ℍ → ℂ) * E₄ * E₄ - (E₆ : ℍ → ℂ) * E₆) := by
    funext z
    rw [discriminant_eq_E₄_cube_sub_E₆_sq]
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul]
    ring
  rw [he, qExpansion_scale_sub _ (analytic_cusp_mul
    (analytic_cusp_mul analytic_E4 analytic_E4) analytic_E4)
    (analytic_cusp_mul analytic_E6 analytic_E6),
    UpperHalfPlane.qExpansion_mul (analytic_cusp_mul analytic_E4 analytic_E4) analytic_E4,
    UpperHalfPlane.qExpansion_mul analytic_E4 analytic_E4,
    UpperHalfPlane.qExpansion_mul analytic_E6 analytic_E6]
  ring

#print axioms euler
#print axioms coeff_euler
#print axioms iteratedDeriv_euler_zero
#print axioms cusp_normalizedDeriv
#print axioms qExpansion_normalizedDeriv
#print axioms analytic_cusp_mul
#print axioms qExpansion_scale_sub
#print axioms analytic_E2
#print axioms analytic_E4
#print axioms analytic_E6
#print axioms coeff_E2
#print axioms coeff_E4
#print axioms coeff_E6
#print axioms euler_E2
#print axioms euler_E4
#print axioms euler_E6
#print axioms qExpansion_discriminant

end DyadicNine.Ramanujan
end
