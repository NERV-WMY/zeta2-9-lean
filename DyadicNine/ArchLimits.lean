module

public import DyadicNine.ArchBands
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Scale each affine prefix sum by d² before taking limits. The floor
error and all fixed offsets disappear.
-/

@[expose] public noncomputable section
namespace DyadicNine.Arch

open Filter Finset
open scoped Topology
set_option maxHeartbeats 900000

def sectionMain (q : ℕ) (i : Fin 4) : ℝ :=
  (((q : ℝ) / 20)^2 / 2 - q / 20) * CircleCost.t i + (q / 20 : ℝ) * potentialMean i

def windowMain (q : ℕ) : ℝ :=
  sectionMain q 3 +
    (sectionMain (min q 40) 2 - sectionMain (min q 40) 3) +
    (sectionMain (min q 20) 1 - sectionMain (min q 20) 2) +
    (sectionMain (min q 10) 0 - sectionMain (min q 10) 1)

theorem width_limit (q : ℕ) :
    Tendsto (fun d : ℕ => (OddRound.window q d : ℝ) / d) atTop (𝓝 (q / 20 : ℝ)) := by
  have hh : Tendsto (fun d : ℕ => (q / 20 : ℝ) + 13 / d) atTop (𝓝 (q / 20 : ℝ)) := by
    simpa only [add_zero] using (tendsto_const_div_atTop_nhds_zero_nat (13 : ℝ)).const_add
      (q / 20 : ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
  · filter_upwards [eventually_gt_atTop 0] with d hd
    rw [le_div_iff₀ (by exact_mod_cast hd : 0 < (d : ℝ))]
    linarith only [(OddRound.window_bounds q d).1]
  · filter_upwards [eventually_gt_atTop 0] with d hd
    have hp : 0 < (d : ℝ) := by exact_mod_cast hd
    rw [div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
    linarith only [(OddRound.window_bounds q d).2]

theorem section_limit (q : ℕ) (i : Fin 4) :
    Tendsto (fun d : ℕ => sectionCost d q i / (d : ℝ)^2) atTop (𝓝 (sectionMain q i)) := by
  have hw := width_limit q
  have hz := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have ht := (((((hw.pow 2).sub (hw.mul hz)).div_const 2).sub hw).mul_const (CircleCost.t i)).add
    (hw.mul_const (potentialMean i))
  simp only [mul_zero, sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with d hd
  have hp : 0 < (d : ℝ) := by exact_mod_cast hd
  rw [sectionCost, sum_linear]
  field_simp

theorem window_limit (q : ℕ) :
    Tendsto (fun d : ℕ => windowCost d q / (d : ℝ)^2) atTop (𝓝 (windowMain q)) := by
  simp only [windowCost, windowMain, add_div, sub_div]
  exact (((section_limit q 3).add
    ((section_limit (min q 40) 2).sub (section_limit (min q 40) 3))).add
    ((section_limit (min q 20) 1).sub (section_limit (min q 20) 2))).add
    ((section_limit (min q 10) 0).sub (section_limit (min q 10) 1))

theorem total_limit :
    Tendsto (fun d : ℕ => (∑ b, windowCost d (height b)) / (d : ℝ)^2)
      atTop (𝓝 (∑ b, windowMain (height b))) := by
  simp only [Finset.sum_div]
  exact tendsto_finsetSum univ fun b _ => window_limit (height b)

#print axioms width_limit
#print axioms section_limit
#print axioms window_limit
#print axioms total_limit

end DyadicNine.Arch
end

