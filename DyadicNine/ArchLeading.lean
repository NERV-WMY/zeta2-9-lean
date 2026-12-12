module

public import DyadicNine.ArchCompact
public import DyadicNine.ArchJensen
public import DyadicNine.ArchTail
public import DyadicNine.ArchBound
public import DyadicNine.CircleEnergyJensen
import Mathlib.Tactic.Linarith

/-!
Jensen on the tail of the pole-cleared coefficient expansion yields the
functional estimate in Arch.Data. The input still needed from the circle
calculation is precisely its ordered-pair identity.
-/

@[expose] public noncomputable section
namespace DyadicNine.Arch

open CircleEnergy DoubleParameter Retention Real MeasureTheory Metric Filter
set_option maxHeartbeats 900000

variable {J : ℂ → ℂ} {x : ℚ} {H : ℝ} {S : Realization x J}

theorem boundary (hu : Uniform S H) (d : ℕ) (b : Block) (k : ℕ) (u : Vec d) (i : Fin 4)
    (L : ℂ → ℝ) (hz : ∀ m < k, coeff d x b m u = 0)
    (hp : ∀ z : ℂ, ‖z‖ ≤ exp H → ∀ a, ‖power d u a z‖ ≤ exp (L z))
    (q : ℂ) (hq : q ∈ sphere (0 : ℂ) |radius i|) :
    ‖cut (fun n => coeff d x b n u) k q‖ ≤
      exp (((start d : ℤ) + (k : ℝ)) * CircleCost.t i + H + L (J q)) := by
  rw [abs_of_pos (radius_pos i)] at hq
  have hs := series_value S b u q (sphere_ne hq) ((sphere_norm hq).trans_lt (radius_lt i))
  rw [cut_eq (sphere_ne hq) hz hs, value, norm_div, norm_mul, norm_pow, norm_pow, sphere_norm hq]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sum_weighted hu i b u L hp q hq)
      (pow_nonneg (radius_pos i).le _)) (pow_nonneg (radius_pos i).le _)).trans ?_
  rw [radius, ← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_sub, exp_le_exp, start]
  push_cast
  linarith

theorem leading (h : Coordinate J) (hu : Uniform S H) (d : ℕ) (b : Block) (k : ℕ)
    (u : Vec d) (i : Fin 4) (L : ℂ → ℝ) (hz : ∀ m < k, coeff d x b m u = 0)
    (hL : Continuous L)
    (hp : ∀ z : ℂ, ‖z‖ ≤ exp H → ∀ a, ‖power d u a z‖ ≤ exp (L z)) :
    ‖coeff d x b k u‖ ≤ exp (((start d : ℤ) + (k : ℝ)) * CircleCost.t i + H +
      ∫ z, L z ∂μ J i) := by
  by_cases hc : coeff d x b k u = 0
  · rw [hc, norm_zero]
    exact (exp_pos _).le
  let T := ((start d : ℤ) + (k : ℝ)) * CircleCost.t i + H
  let a := fun n => coeff d x b n u
  have hg : AnalyticOnNhd ℂ (cut a k) (disc i) :=
    (cut_analytic hz (fun q hn hr => (series_value S b u q hn hr).summable)).mono (disc_subset i)
  have hn : cut a k 0 ≠ 0 := by rw [cut_zero]; exact hc
  have hi : CircleIntegrable (fun q => L (J q)) 0 (radius i) :=
    (hL.comp_continuousOn (continuous_sphere h i)).circleIntegrable (radius_pos i).le
  have ht : CircleIntegrable (fun _ => T) 0 (radius i) :=
    continuousOn_const.circleIntegrable (radius_pos i).le
  have hj := mean_majorized (radius_pos i) hg hn (fun q => T + L (J q))
    (ht.add hi) (boundary hu d b k u i L hz hp)
  rw [cut_zero, circleAverage_fun_add ht hi, circleAverage_const] at hj
  rw [← log_le_iff_le_exp (norm_pos_iff.mpr hc), integral_eq_circleAverage h i L hL.measurable]
  exact hj

theorem data_exists (h : Coordinate J) (S : Realization x J)
    (he : ∀ i j, (∫ w, kernel w ∂(μ J i).prod (μ J j)) = energy i j) :
    Nonempty (Data x) := by
  obtain ⟨H,hu⟩ := uniform_exists h S
  exact ⟨⟨H,hu.nonneg,μ J,prob h,diffuse h,uniform_support h hu,CircleEnergy.integrable h,he,
    fun d b k u i L _ => leading h hu d b k u i L⟩⟩

theorem realized (h : Coordinate J) (S : Realization x J)
    (he : ∀ i j, (∫ w, kernel w ∂(μ J i).prod (μ J j)) = energy i j) :
    ∀ᶠ d : ℕ in atTop, ∀ f : Column d → RowLabel, Certificate d x f →
      log |((RowLabel.matrix d x f).det : ℝ)| ≤ 38.70 * (d : ℝ)^2 := by
  obtain ⟨D⟩ := data_exists h S he
  exact eventual D

#print axioms boundary
#print axioms leading
#print axioms data_exists
#print axioms realized

end DyadicNine.Arch
end

