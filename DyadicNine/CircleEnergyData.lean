module

public import DyadicNine.ArchData
public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.Analysis.Complex.UpperHalfPlane.Exp
public import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
Angular probability and the q-coordinate on the four modular circles.
The modular input consists of a normalized simple pole and separation
of the modular orbits.
-/

@[expose] public noncomputable section
namespace DyadicNine.CircleEnergy

open MeasureTheory Metric Set Real UpperHalfPlane
open scoped MatrixGroups Topology

set_option maxHeartbeats 650000
set_option maxRecDepth 4096

def radius (i : Fin 4) := exp (-CircleCost.t i)

def point (i : Fin 4) (u : ℝ) := circleMap 0 (radius i) (2*π*u)

def angle : Measure ℝ := volume.restrict (Ioc 0 1)

def μ (J : ℂ → ℂ) (i : Fin 4) := angle.map (fun u => J (point i u))

def numerator (J : ℂ → ℂ) (q : ℂ) := if q = 0 then 1 else q * J q

structure Coordinate (J : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ (numerator J) (ball 0 1)
  orbit : ∀ z w : ℍ, J (Function.Periodic.qParam 1 z) = J (Function.Periodic.qParam 1 w) ↔
    ∃ γ : SL(2, ℤ), γ • z = w

theorem radius_pos (i : Fin 4) : 0 < radius i := exp_pos _

theorem radius_lt (i : Fin 4) : radius i < 1 :=
  exp_lt_one_iff.mpr (neg_neg_of_pos (CircleCost.t_pos i))

theorem radius_log (i : Fin 4) : log (radius i) = -CircleCost.t i := log_exp _

theorem norm_point (i : Fin 4) (u : ℝ) : ‖point i u‖ = radius i := by
  rw [point, norm_circleMap_zero, abs_of_pos (radius_pos i)]

theorem point_ne (i : Fin 4) (u : ℝ) : point i u ≠ 0 :=
  norm_pos_iff.mp ((norm_point i u).symm ▸ radius_pos i)

theorem point_mem (i : Fin 4) (u : ℝ) : point i u ∈ ball (0:ℂ) 1 := by
  rw [mem_ball, dist_zero_right, norm_point]
  exact radius_lt i

theorem continuous_point (i : Fin 4) : Continuous (point i) := by
  unfold point
  fun_prop

theorem inj_point (i : Fin 4) : InjOn (point i) (Ioc 0 1) := by
  have h : InjOn (circleMap 0 (radius i)) (Ioc 0 (2*π)) := by
    rw [← uIoc_of_le two_pi_pos.le]
    exact injOn_circleMap_of_abs_sub_le (radius_pos i).ne' (by simp [abs_of_pos two_pi_pos])
  have hp (u : ℝ) (hu : u ∈ Ioc (0:ℝ) 1) : 2*π*u ∈ Ioc 0 (2*π) :=
    ⟨mul_pos two_pi_pos hu.1, mul_le_of_le_one_right two_pi_pos.le hu.2⟩
  intro u hu v hv e
  exact mul_left_cancel₀ two_pi_pos.ne' (h (hp u hu) (hp v hv) e)

theorem angle_prob : IsProbabilityMeasure angle := by
  constructor
  simp [angle, Real.volume_Ioc]

variable {J : ℂ → ℂ}

theorem continuous_curve (h : Coordinate J) (i : Fin 4) :
    Continuous fun u => J (point i u) := by
  have he : (fun u => J (point i u)) = fun u => numerator J (point i u) / point i u := by
    funext u
    rw [numerator, ite_eq_right (point_ne i u), mul_div_cancel_left₀ _ (point_ne i u)]
  rw [he]
  exact (h.analytic.continuousOn.comp_continuous (continuous_point i) (point_mem i)).div
    (continuous_point i) (point_ne i)

theorem prob (h : Coordinate J) (i : Fin 4) : IsProbabilityMeasure (μ J i) :=
  (Measure.isProbabilityMeasure_map_iff (continuous_curve h i).measurable.aemeasurable).mpr angle_prob

theorem integral_eq_circleAverage (h : Coordinate J) (i : Fin 4) (L : ℂ → ℝ)
    (hL : Measurable L) :
    (∫ z, L z ∂μ J i) = circleAverage (fun q => L (J q)) 0 (radius i) := by
  rw [μ, integral_map (continuous_curve h i).measurable.aemeasurable hL.aestronglyMeasurable,
    angle, ← intervalIntegral.integral_of_le zero_le_one, circleAverage]
  simpa only [point, mul_zero, mul_one] using
    intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
      (fun t => L (J (circleMap 0 (radius i) t))) two_pi_pos.ne'

#print axioms radius
#print axioms point
#print axioms angle
#print axioms μ
#print axioms numerator
#print axioms Coordinate
#print axioms radius_pos
#print axioms radius_lt
#print axioms radius_log
#print axioms norm_point
#print axioms point_ne
#print axioms point_mem
#print axioms continuous_point
#print axioms inj_point
#print axioms angle_prob
#print axioms continuous_curve
#print axioms prob
#print axioms integral_eq_circleAverage

end DyadicNine.CircleEnergy
end
