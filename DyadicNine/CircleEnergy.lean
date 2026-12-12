module

public import DyadicNine.CircleEnergyArea
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
The four translates for c = 1 tile [-2,2]. The single translate
for c = 2 gives the half-weighted integral over [-1,1].
This proves the ordered pair law for the measures in Arch.Data.
-/

@[expose] public noncomputable section
namespace DyadicNine.CircleEnergy

open Real MeasureTheory CircleCost

set_option maxHeartbeats 850000
set_option maxRecDepth 4096

def firstPart (i j : Fin 4) (u : ℝ) :=
  bump i j 1 (u-2) + bump i j 1 (u-1) + bump i j 1 u + bump i j 1 (u+1)

theorem first_continuous (i j : Fin 4) : Continuous (firstPart i j) := by
  have h := bump_continuous i j one_pos
  exact (((h.comp (continuous_id.sub continuous_const)).add
    (h.comp (continuous_id.sub continuous_const))).add h).add
    (h.comp (continuous_id.add continuous_const))

theorem first_area (i j : Fin 4) :
    (∫ u in (0:ℝ)..1, firstPart i j u) = 4*π*g (ρ i * ρ j) := by
  let f := bump i j 1
  have h : Continuous f := bump_continuous i j one_pos
  have h₂ : Continuous (fun u => f (u-2)) := h.comp (continuous_id.sub continuous_const)
  have h₁ : Continuous (fun u => f (u-1)) := h.comp (continuous_id.sub continuous_const)
  have h₃ : Continuous (fun u => f (u+1)) := h.comp (continuous_id.add continuous_const)
  change (∫ u in (0:ℝ)..1, f (u-2) + f (u-1) + f u + f (u+1)) = _
  have hA : Continuous (fun u => f (u-2) + f (u-1)) := h₂.add h₁
  have hB : Continuous (fun u => f (u-2) + f (u-1) + f u) := hA.add h
  rw [intervalIntegral.integral_add (hB.intervalIntegrable _ _)
        (h₃.intervalIntegrable _ _),
      intervalIntegral.integral_add (hA.intervalIntegrable _ _) (h.intervalIntegrable _ _),
      intervalIntegral.integral_add (h₂.intervalIntegrable _ _) (h₁.intervalIntegrable _ _),
      intervalIntegral.integral_comp_sub_right f 2,
      intervalIntegral.integral_comp_sub_right f 1, intervalIntegral.integral_comp_add_right f 1]
  norm_num
  rw [intervalIntegral.integral_add_adjacent_intervals
        (h.intervalIntegrable _ _) (h.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals
        (h.intervalIntegrable _ _) (h.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals
        (h.intervalIntegrable _ _) (h.intervalIntegrable _ _)]
  simpa only [div_one, one_mul] using area i j one_pos (B := 2) (by norm_num)

theorem second_area (i j : Fin 4) :
    (∫ u in (0:ℝ)..1, bump i j 2 (2*u-1)) = π * g (2*ρ i*ρ j) := by
  rw [intervalIntegral.integral_comp_mul_sub (bump i j 2) (by norm_num : (2:ℝ) ≠ 0) 1]
  norm_num
  rw [area i j (by norm_num : (0:ℝ)<2) (B := 1) (by norm_num)]
  ring

theorem integral_bumps (i j : Fin 4) :
    (∫ u in (0:ℝ)..1, sumBumps i j u) = Arch.energy i j := by
  have h₁ := first_continuous i j
  have h₂ : Continuous (fun u => bump i j 2 (2*u-1)) :=
    (bump_continuous i j (by norm_num : (0:ℝ)<2)).comp
      ((continuous_const.mul continuous_id).sub continuous_const)
  let K := max (t i) (t j)
  have h₀ : Continuous (fun _ : ℝ => K) := continuous_const
  change (∫ u in (0:ℝ)..1, K + firstPart i j u + bump i j 2 (2*u-1)) = _
  have hA : Continuous (fun u => K + firstPart i j u) := h₀.add h₁
  rw [intervalIntegral.integral_add (hA.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
      intervalIntegral.integral_add (h₀.intervalIntegrable _ _) (h₁.intervalIntegrable _ _),
      intervalIntegral.integral_const, first_area, second_area, sub_zero, one_smul]
  unfold Arch.energy C K
  ring

theorem pair {J : ℂ → ℂ} (h : Coordinate J) (i j : Fin 4) :
    (∫ w, Arch.kernel w ∂(μ J i).prod (μ J j)) = Arch.energy i j :=
  (energy_integral h i j).trans (integral_bumps i j)

#print axioms firstPart
#print axioms first_continuous
#print axioms first_area
#print axioms second_area
#print axioms integral_bumps
#print axioms pair

end DyadicNine.CircleEnergy
end
