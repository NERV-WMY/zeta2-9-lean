module

public import DyadicNine.ArchSeries
import Mathlib.Tactic.Linarith

/-!
A single compactness argument gives one bound on the modular coordinate
and on the sums of the twelve multiplier norms, independently of degree.
-/

@[expose] public noncomputable section
namespace DyadicNine.Arch

open CircleEnergy DoubleParameter Retention Real MeasureTheory Metric Finset
set_option maxHeartbeats 800000

variable {J : ℂ → ℂ} {x : ℚ} {H : ℝ}

theorem sphere_norm {q : ℂ} {i : Fin 4} (hq : q ∈ sphere (0 : ℂ) (radius i)) :
    ‖q‖ = radius i := by simpa only [mem_sphere, dist_zero_right] using hq

theorem sphere_ne {q : ℂ} {i : Fin 4} (hq : q ∈ sphere (0 : ℂ) (radius i)) : q ≠ 0 :=
  norm_pos_iff.mp ((sphere_norm hq).symm ▸ radius_pos i)

theorem continuous_sphere (h : Coordinate J) (i : Fin 4) :
    ContinuousOn J (sphere 0 (radius i)) := by
  have hs : sphere (0 : ℂ) (radius i) ⊆ ball 0 1 := by
    intro q hq
    rw [mem_ball, dist_zero_right, sphere_norm hq]
    exact radius_lt i
  have hc := (h.analytic.continuousOn.mono hs).div continuousOn_id (fun _ => sphere_ne)
  refine hc.congr fun q hq => ?_
  simp only [Pi.div_apply, numerator, ite_eq_right (sphere_ne hq), id_eq,
    mul_div_cancel_left₀ _ (sphere_ne hq)]

structure Uniform (S : Realization x J) (H : ℝ) : Prop where
  nonneg : 0 ≤ H
  coord : ∀ i q, q ∈ sphere (0 : ℂ) (radius i) → ‖J q‖ ≤ exp H
  sum : ∀ i b q, q ∈ sphere (0 : ℂ) (radius i) → ∑ a, ‖S.m b a q‖ ≤ exp H

theorem uniform_exists (h : Coordinate J) (S : Realization x J) : ∃ H, Uniform S H := by
  let F (p : Fin 4 × Block) (q : ℂ) := ‖J q‖ + ∑ a, ‖S.m p.2 a q‖
  have hc (p : Fin 4 × Block) : ContinuousOn (F p) (sphere 0 (radius p.1)) :=
    (continuous_sphere h p.1).norm.add
      (continuousOn_finsetSum _ fun a _ => (S.continuous p.2 a p.1).norm)
  choose B hb using fun p => (isCompact_sphere _ _).exists_bound_of_continuousOn (hc p)
  obtain ⟨M,hM⟩ := (Set.finite_range B).bddAbove
  have hp (i : Fin 4) (b : Block) (q : ℂ) (hq : q ∈ sphere (0 : ℂ) (radius i)) :
      ‖J q‖ + ∑ a, ‖S.m b a q‖ ≤ exp |M| := by
    refine (le_abs_self (F (i,b) q)).trans ?_
    rw [← Real.norm_eq_abs]
    exact (hb (i,b) q hq).trans ((hM (Set.mem_range_self _)).trans
      ((le_abs_self M).trans (by linarith [add_one_le_exp |M|])))
  refine ⟨|M|,abs_nonneg _,?_,?_⟩
  · exact fun i q hq => (le_add_of_nonneg_right
      (sum_nonneg fun _ _ => norm_nonneg _)).trans (hp i (.inl false) q hq)
  · exact fun i b q hq => (le_add_of_nonneg_left (norm_nonneg _)).trans (hp i b q hq)

theorem uniform_support {S : Realization x J} (h : Coordinate J) (hu : Uniform S H) (i : Fin 4) :
    ∀ᵐ z ∂μ J i, ‖z‖ ≤ exp H := by
  rw [μ, ae_map_iff (continuous_curve h i).measurable.aemeasurable
    (measurableSet_le measurable_norm measurable_const)]
  exact ae_of_all _ fun u => hu.coord i (point i u)
    (by rw [mem_sphere, dist_zero_right, norm_point])

theorem sum_weighted {S : Realization x J} (hu : Uniform S H) (i : Fin 4)
    (b : Block) {d : ℕ} (u : Vec d) (L : ℂ → ℝ)
    (hp : ∀ z : ℂ, ‖z‖ ≤ exp H → ∀ a, ‖power d u a z‖ ≤ exp (L z))
    (q : ℂ) (hq : q ∈ sphere (0 : ℂ) (radius i)) :
    ‖∑ a, S.m b a q * power d u a (J q)‖ ≤ exp (H + L (J q)) := by
  refine (norm_sum_le _ _).trans ?_
  have ht (a : Family) : ‖S.m b a q * power d u a (J q)‖ ≤ ‖S.m b a q‖ * exp (L (J q)) := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hp _ (hu.coord i q hq) a) (norm_nonneg _)
  refine (sum_le_sum (fun a _ => ht a)).trans ?_
  rw [← sum_mul, exp_add]
  exact mul_le_mul_of_nonneg_right (hu.sum i b q hq) (exp_pos _).le

#print axioms sphere_norm
#print axioms sphere_ne
#print axioms continuous_sphere
#print axioms uniform_exists
#print axioms uniform_support
#print axioms sum_weighted

end DyadicNine.Arch
end

