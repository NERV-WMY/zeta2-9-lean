module

public import DyadicNine.ModularInput
public import DyadicNine.OrbitAnalytic
public import DyadicNine.OrbitCriterion
public import Mathlib.NumberTheory.ModularForms.ProperlyDiscontinuous
public import Mathlib.NumberTheory.Modular
import Mathlib.Tactic.Ring

/-!
The reciprocal of the normalized modular coordinate has derivative one
at zero. High representatives therefore have at most one modular orbit
in a fibre. Compactness of the truncated domain gives the global result.
-/

@[expose] public noncomputable section
namespace DyadicNine.OrbitCusp

open Filter Set Topology UpperHalfPlane OrbitAnalytic OrbitCriterion CircleEnergy
open Function.Periodic ModularGroup ModularInput
open scoped MatrixGroups
set_option maxHeartbeats 750000
set_option maxRecDepth 4096

def proj : ℍ → Quotient (MulAction.orbitRel 𝒮ℒ ℍ) :=
  Quotient.mk (MulAction.orbitRel 𝒮ℒ ℍ)

theorem proj_iff (z w : ℍ) : proj z = proj w ↔ ∃ γ : SL(2, ℤ), γ • z = w := by
  constructor
  · intro h
    obtain ⟨⟨_, γ, rfl⟩, he⟩ := Quotient.exact h.symm
    exact ⟨γ,he⟩
  · rintro ⟨γ, he⟩
    exact (Quotient.sound (show MulAction.orbitRel 𝒮ℒ ℍ w z from
      ⟨⟨(γ : GL (Fin 2) ℝ),γ,rfl⟩,he⟩)).symm

theorem same_q {z w : ℍ} (he : qParam 1 z = qParam 1 w) : proj z = proj w := by
  obtain ⟨m,hm⟩ := qParam_left_inv_mod_period (one_ne_zero : (1:ℝ) ≠ 0) z
  obtain ⟨n,hn⟩ := qParam_left_inv_mod_period (one_ne_zero : (1:ℝ) ≠ 0) w
  rw [he, hn, Complex.ofReal_one, mul_one, mul_one] at hm
  apply (proj_iff z w).mpr
  refine ⟨T^(m-n), isEmbedding_coe.injective ?_⟩
  rw [coe_T_zpow_smul_eq, Int.cast_sub, ← add_sub_assoc, ← hm, add_sub_cancel_right]

theorem invariant_proj (z w : ℍ) (h : proj z = proj w) : val J z = val J w := by
  obtain ⟨γ, rfl⟩ := (proj_iff z w).mp h
  exact (ModularInput.invariant γ z).symm

theorem representatives (R : ℝ) :
    ∃ K : Set ℍ, IsCompact K ∧ ∀ z, ‖val J z‖ ≤ R → ∃ w ∈ K, proj w = proj z := by
  obtain ⟨A,hA⟩ := (atImInfty_mem {z | R < ‖val J z‖}).mp
    (ModularInput.tendsto.eventually (eventually_gt_atTop R))
  refine ⟨truncatedFundamentalDomain A, isCompact_truncatedFundamentalDomain A, ?_⟩
  intro z hz
  obtain ⟨γ,hγ⟩ := exists_smul_mem_fd z
  have he : proj (γ • z) = proj z := ((proj_iff _ _).mpr ⟨γ, rfl⟩).symm
  refine ⟨γ • z, ⟨hγ, ?_⟩, he⟩
  by_contra! hlt
  have hv : R < ‖val J (γ • z)‖ := hA _ hlt.le
  rw [invariant_proj _ _ he] at hv
  exact hv.not_ge hz

theorem hyp : Hyp proj (val J) where
  continuous := continuous_val analytic
  openMap := open_val analytic ModularInput.tendsto
  projection := continuous_quot_mk
  projOpen := MulAction.isOpenQuotientMap_quotientMk.isOpenMap
  invariant := invariant_proj
  reps := representatives

def reciprocal (q : ℂ) := q / numerator J q

theorem reciprocal_inj : ∃ U : Set ℂ, IsOpen U ∧ (0 : ℂ) ∈ U ∧ InjOn reciprocal U := by
  have hn := analytic 0 (Metric.mem_ball_self zero_lt_one)
  have hv : numerator J 0 = 1 := by simp [numerator]
  have hz : numerator J 0 ≠ 0 := hv.trans_ne one_ne_zero
  have h : AnalyticAt ℂ reciprocal 0 := analyticAt_id.div hn hz
  have hd : deriv reciprocal 0 = 1 := by
    have he := ((hasDerivAt_id (0:ℂ)).div hn.differentiableAt.hasDerivAt hz).deriv
    change deriv (id / numerator J) 0 = 1
    simpa only [id, hv, mul_one, zero_mul, sub_zero, one_pow, div_one] using he
  exact inj_local h (hd.trans_ne one_ne_zero)

theorem reciprocal_val (z : ℍ) : reciprocal (qParam 1 z) = (val J z)⁻¹ := by
  rw [reciprocal, numerator, ite_eq_right (qParam_ne_zero _), val, div_eq_mul_inv,
    mul_inv_rev, mul_left_comm, mul_inv_cancel₀ (qParam_ne_zero _), mul_one]

theorem cusp_height : ∃ A : ℝ, ∀ z w : ℍ, A ≤ z.im → A ≤ w.im →
    val J z = val J w → proj z = proj w := by
  obtain ⟨U,ho,hz,hi⟩ := reciprocal_inj
  obtain ⟨A,ha⟩ := (atImInfty_mem {z : ℍ | qParam 1 z ∈ U}).mp
    ((qParam_tendsto_atImInfty one_pos) (ho.mem_nhds hz))
  refine ⟨A,fun z w hz hw he => same_q (hi (ha z hz) (ha w hw) ?_)⟩
  rw [reciprocal_val, reciprocal_val, he]

theorem high_good : (interior (Good proj (val J))).Nonempty := by
  obtain ⟨A,ha⟩ := cusp_height
  obtain ⟨R,hr⟩ := ((isCompact_truncatedFundamentalDomain A).image
    hyp.continuous.norm).bddAbove
  have hs : {v : ℂ | R < ‖v‖} ⊆ Good proj (val J) := by
    intro v hv z w hz hw
    obtain ⟨γ,hγ⟩ := exists_smul_mem_fd z
    obtain ⟨δ,hδ⟩ := exists_smul_mem_fd w
    have get (u : ℍ) (g : SL(2,ℤ)) (hg : g • u ∈ fd) (hu : val J u = v) :
        A ≤ (g • u : ℍ).im := by
      by_contra! ht
      have hle : ‖val J (g • u)‖ ≤ R := hr ⟨_, ⟨hg,ht.le⟩, rfl⟩
      rw [show val J (g • u) = val J u from ModularInput.invariant g u, hu] at hle
      exact (show R < ‖v‖ from hv).not_ge hle
    have ez := (proj_iff _ _).mpr ⟨γ, (rfl : γ • z = γ • z)⟩
    have ew := (proj_iff _ _).mpr ⟨δ, (rfl : δ • w = δ • w)⟩
    refine ez.trans ((ha _ _ (get z γ hγ hz) (get w δ hδ hw) ?_).trans ew.symm)
    rw [← invariant_proj _ _ ez, ← invariant_proj _ _ ew, hz, hw]
  obtain ⟨z,hz⟩ := (ModularInput.tendsto.eventually (eventually_gt_atTop R)).exists
  exact ⟨val J z, interior_maximal hs (isOpen_lt continuous_const continuous_norm) hz⟩

theorem coordinate : Coordinate J where
  analytic := analytic
  orbit z w := by
    rw [← proj_iff]
    obtain ⟨C,hc,hr⟩ := regular_val analytic ModularInput.tendsto
    exact ⟨separate hyp hc hr high_good z w, invariant_proj z w⟩

#print axioms proj_iff
#print axioms same_q
#print axioms invariant_proj
#print axioms representatives
#print axioms hyp
#print axioms reciprocal_inj
#print axioms reciprocal_val
#print axioms cusp_height
#print axioms high_good
#print axioms coordinate

end DyadicNine.OrbitCusp
end
