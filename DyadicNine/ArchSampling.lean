module

public import DyadicNine.ArchMixture
public import DyadicNine.ArchTruncate
public import DyadicNine.ArchNodes
public import Mathlib.Probability.Independence.Basic

/-!
Independent sampling transports the two-point law and the one-point
potential to the same finite product space.
-/

@[expose] public noncomputable section
namespace DyadicNine.Arch

open MeasureTheory ProbabilityTheory Real Finset
set_option maxHeartbeats 700000

theorem integral_pull {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    {μ : Measure α} {ν : Measure γ} {f : α → γ} {g : γ → ℝ}
    (hf : MeasurePreserving f μ ν) (hg : Integrable g ν) :
    (∫ z, g (f z) ∂μ) = ∫ y, g y ∂ν := by
  rw [← hf.map_eq] at hg ⊢
  exact (integral_map hf.measurable.aemeasurable hg.aestronglyMeasurable).symm

variable {x : ℚ} (D : Data x) {d : ℕ}

def sample (d : ℕ) : Measure (Fin d → ℂ) :=
  Measure.pi fun _ : Fin d => mix D

theorem sample_prob (d : ℕ) : IsProbabilityMeasure (sample D d) := by
  have := mix_prob D
  unfold sample
  infer_instance

theorem sample_one (i : Fin d) :
    MeasurePreserving (fun β : Fin d → ℂ => β i) (sample D d) (mix D) := by
  have := mix_prob D
  exact measurePreserving_eval (fun _ : Fin d => mix D) i

theorem sample_two (i j : Fin d) (h : i ≠ j) :
    MeasurePreserving (fun β : Fin d → ℂ => (β i, β j)) (sample D d)
      ((mix D).prod (mix D)) := by
  have := mix_prob D
  have := sample_prob D d
  have hi : iIndepFun (fun i (β : Fin d → ℂ) => β i) (sample D d) :=
    iIndepFun_pi (μ := fun _ : Fin d => mix D) (X := fun _ => id) (fun _ => aemeasurable_id)
  refine ⟨(measurable_pi_apply i).prodMk (measurable_pi_apply j), ?_⟩
  exact ((hi.indepFun h).map_prod_eq_prod_map_map (sample_one D i).measurable.aemeasurable
    (sample_one D j).measurable.aemeasurable).trans
      (congrArg₂ Measure.prod (sample_one D i).map_eq (sample_one D j).map_eq)

theorem sample_injective (d : ℕ) : ∀ᵐ β ∂sample D d, Function.Injective β := by
  have := mix_prob D
  have := mix_diffuse D
  suffices hh : ∀ᵐ β ∂sample D d, ∀ i j : Fin d, β i = β j → i = j from
    hh.mono fun _ hb {_ _} => hb _ _
  apply Filter.eventually_all.mpr
  intro i
  apply Filter.eventually_all.mpr
  intro j
  by_cases h : i = j
  · exact ae_of_all _ fun _ _ => h
  · have ha := (sample_two D i j h).quasiMeasurePreserving.ae (ae_distinct (mix D) (mix D))
    exact ha.mono fun _ hn he => (hn he).elim

theorem sample_pair_integrable (i j : Fin d) (h : j ∈ univ.erase i) :
    Integrable (fun β => log ‖β i - β j‖) (sample D d) :=
  (sample_two D i j (ne_of_mem_erase h).symm).integrable_comp_of_integrable (pair_integrable D)

theorem sample_pair_integral (i j : Fin d) (h : j ∈ univ.erase i) :
    (∫ β, log ‖β i - β j‖ ∂sample D d) = mean :=
  (integral_pull (sample_two D i j (ne_of_mem_erase h).symm) (pair_integrable D)).trans
    (pair_integral D)

theorem pairSum_integrable (d : ℕ) : Integrable pairSum (sample D d) :=
  integrable_finsetSum _ fun i _ => integrable_finsetSum _ (sample_pair_integrable D i)

theorem pairSum_integral (hd : 1 ≤ d) :
    (∫ β, pairSum β ∂sample D d) = (d : ℝ) * (d-1) * mean := by
  unfold pairSum
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (sample_pair_integrable D i))]
  have hs : ∀ i : Fin d, (∫ β, ∑ j ∈ univ.erase i, log ‖β i - β j‖ ∂sample D d) =
      ((d : ℝ)-1) * mean := by
    intro i
    rw [integral_finsetSum _ (sample_pair_integrable D i),
      sum_congr rfl (sample_pair_integral D i), sum_const, card_erase_of_mem (mem_univ i),
      card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hd, Nat.cast_one]
  simp only [hs, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

theorem mix_potential_integrable (A : ℕ) (i : Fin 4) : Integrable (potential D A i) (mix D) :=
  combine_integrable _ (potential_integrable D A i)

theorem mix_potential_bound {A : ℕ}
    (hc : ∀ i j, (∫ w, potential D A i w ∂D.μ j) ≤ energy i j + 0.001) (i : Fin 4) :
    (∫ w, potential D A i w ∂mix D) ≤ potentialMean i + 0.001 := by
  rw [mix, combine_integral (fun j => (weight_pos j).le) (potential_integrable D A i)]
  refine (sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hc i j) (weight_pos j).le)).trans ?_
  simp only [mul_add, sum_add_distrib, ← sum_mul, total_weight, one_mul, potentialMean, le_refl]

#print axioms integral_pull
#print axioms sample_prob
#print axioms sample_one
#print axioms sample_two
#print axioms sample_injective
#print axioms sample_pair_integrable
#print axioms sample_pair_integral
#print axioms pairSum_integrable
#print axioms pairSum_integral
#print axioms mix_potential_integrable
#print axioms mix_potential_bound

end DyadicNine.Arch
end

