module

public import DyadicNine.CircleEnergyData
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
Bounds on the four curves, finite fibers and the finite exceptional
set of critical values in each closed disc.
-/

@[expose] public noncomputable section
namespace DyadicNine.CircleEnergy

open MeasureTheory Metric Set Real Filter
open scoped Topology

set_option maxHeartbeats 750000
set_option maxRecDepth 4096

variable {J : ℂ → ℂ}

def disc (i : Fin 4) := closedBall (0:ℂ) |radius i|

theorem mem_disc_iff (i : Fin 4) (q : ℂ) : q ∈ disc i ↔ ‖q‖ ≤ radius i := by
  rw [disc, mem_closedBall, dist_zero_right, abs_of_pos (radius_pos i)]

theorem disc_subset (i : Fin 4) : disc i ⊆ ball (0:ℂ) 1 :=
  fun q hq => by
    rw [mem_ball, dist_zero_right]
    exact lt_of_le_of_lt ((mem_disc_iff _ _).mp hq) (radius_lt i)

theorem center (i : Fin 4) : (0:ℂ) ∈ disc i := by
  rw [mem_disc_iff, norm_zero]
  exact (radius_pos i).le

theorem finite_roots {f : ℂ → ℂ} (i : Fin 4)
    (hf : AnalyticOnNhd ℂ f (disc i)) (h0 : f 0 ≠ 0) :
    {q ∈ disc i | f q = 0}.Finite := by
  have hc : IsConnected (disc i) := ⟨⟨0, center i⟩, (convex_closedBall _ _).isPreconnected⟩
  have hz := hf.preimage_zero_mem_codiscreteWithin h0 (center i) hc
  exact ((isCompact_closedBall _ _).finite_sdiff_of_mem_codiscreteWithin hz).subset
    (fun q hq => ⟨hq.1, fun e => e hq.2⟩)

def test (J : ℂ → ℂ) (z q : ℂ) := numerator J q - q*z

theorem test_zero (J : ℂ → ℂ) (z : ℂ) : test J z 0 = 1 := by
  simp [test, numerator]

theorem test_eq (J : ℂ → ℂ) (z : ℂ) {q : ℂ} (hq : q ≠ 0) :
    test J z q = q * (J q - z) := by
  rw [test, numerator, ite_eq_right hq, mul_sub]

theorem test_analytic (h : Coordinate J) (z : ℂ) (i : Fin 4) :
    AnalyticOnNhd ℂ (test J z) (disc i) := by
  intro q hq
  exact (h.analytic q (disc_subset i hq)).sub (analyticAt_id.mul analyticAt_const)

theorem diffuse (h : Coordinate J) (i : Fin 4) : NullSingletonClass (μ J i) := by
  constructor
  intro z
  rw [μ, Measure.map_apply (continuous_curve h i).measurable (measurableSet_singleton z),
    angle, Measure.restrict_apply (measurableSet_singleton z |>.preimage
      (continuous_curve h i).measurable)]
  have hf := finite_roots i (test_analytic h z i) (by rw [test_zero]; exact one_ne_zero)
  apply Set.Finite.measure_zero
  refine hf.of_injOn (f := point i) ?_ ((inj_point i).mono inter_subset_right)
  intro u hu
  have he : J (point i u) = z := hu.1
  refine ⟨(mem_disc_iff i _).mpr (norm_point i u).le, ?_⟩
  rw [test_eq J z (point_ne i u), he, sub_self, mul_zero]

theorem curve_bound (h : Coordinate J) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ i u, u ∈ Icc (0:ℝ) 1 → ‖J (point i u)‖ ≤ exp H := by
  choose B hb using fun i => isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0:ℝ) 1) (continuous_curve h i).continuousOn
  obtain ⟨H,hH⟩ := (Set.finite_range B).bddAbove
  refine ⟨|H|, abs_nonneg _, ?_⟩
  intro i u hu
  exact (hb i u hu).trans ((hH (mem_range_self i)).trans
    ((le_abs_self H).trans (by linarith [add_one_le_exp |H|])))

theorem support (h : Coordinate J) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ i, ∀ᵐ z ∂μ J i, ‖z‖ ≤ exp H := by
  obtain ⟨H,hH,hb⟩ := curve_bound h
  refine ⟨H,hH,fun i => ?_⟩
  rw [μ, ae_map_iff (continuous_curve h i).measurable.aemeasurable
    (measurableSet_le measurable_norm measurable_const)]
  exact (ae_restrict_mem measurableSet_Ioc).mono fun u hu => hb i u (Ioc_subset_Icc_self hu)

def critical (J : ℂ → ℂ) (q : ℂ) := q * deriv (numerator J) q - numerator J q

def exceptions (J : ℂ → ℂ) (i : Fin 4) :=
  J '' {q ∈ disc i | critical J q = 0}

theorem finite_exceptions (h : Coordinate J) (i : Fin 4) :
    (exceptions J i).Finite := by
  apply Set.Finite.image
  apply finite_roots
  · intro q hq
    have ha := h.analytic q (disc_subset i hq)
    exact (analyticAt_id.mul ha.deriv).sub ha
  simp [critical, numerator]

theorem regular (h : Coordinate J) {i : Fin 4} {z q : ℂ}
    (hz : z ∉ exceptions J i) (hq : q ∈ disc i) (he : test J z q = 0) :
    analyticOrderAt (test J z) q = 1 := by
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [test_zero] at he
    exact one_ne_zero he
  have hJ : J q = z := by
    rwa [test_eq J z hq0, mul_eq_zero, or_iff_right hq0, sub_eq_zero] at he
  apply (test_analytic h z i q hq).analyticOrderAt_eq_one_of_zero_deriv_ne_zero he
  intro hd
  have ha := h.analytic q (disc_subset i hq)
  have he' : deriv (test J z) q = deriv (numerator J) q - 1*z :=
    (ha.differentiableAt.hasDerivAt.sub ((hasDerivAt_id' q).mul_const z)).deriv
  rw [he', one_mul, sub_eq_zero] at hd
  apply hz
  refine ⟨q, ⟨hq, ?_⟩, hJ⟩
  rw [critical, hd, numerator, ite_eq_right hq0, hJ, sub_self]

#print axioms disc
#print axioms mem_disc_iff
#print axioms disc_subset
#print axioms center
#print axioms finite_roots
#print axioms test
#print axioms test_zero
#print axioms test_eq
#print axioms test_analytic
#print axioms diffuse
#print axioms curve_bound
#print axioms support
#print axioms critical
#print axioms exceptions
#print axioms finite_exceptions
#print axioms regular

end DyadicNine.CircleEnergy
end
