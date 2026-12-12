module

public import DyadicNine.ArchSampling
public import DyadicNine.ArchBoundNodes
import Mathlib.Tactic.Linarith

/-!
Averaging removes all node variables. The resulting deterministic estimate
holds for every choice of circle assignment on every eligible row set.
-/

@[expose] public noncomputable section
namespace DyadicNine.Arch

open DoubleParameter Retention Real MeasureTheory Finset
set_option maxHeartbeats 700000

variable {d A : ℕ} {x : ℚ} (D : Data x) {f : Column d → RowLabel}

theorem point_integrable (A : ℕ) (i : Fin 4) (j : Fin d) :
    Integrable (fun β => potential D A i (β j)) (sample D d) :=
  (sample_one D j).integrable_comp_of_integrable (mix_potential_integrable D A i)

theorem cost_integrable (A : ℕ) (r : RowLabel) (i : Fin 4) :
    Integrable (fun β => nodeCost D A β r i) (sample D d) := by
  have := sample_prob D d
  exact (integrable_const _).add (integrable_finsetSum _ fun j _ => point_integrable D A i j)

theorem cost_integral (hc : ∀ i j, (∫ w, potential D A i w ∂D.μ j) ≤ energy i j + 0.001)
    (r : RowLabel) (i : Fin 4) :
    (∫ β, nodeCost D A β r i ∂sample D d) ≤
      exponentCost d r i + overhead d A D.H + d * (potentialMean i + 0.001) := by
  have := sample_prob D d
  have hi : ∀ j ∈ (univ : Finset (Fin d)), Integrable
      (fun β => potential D A i (β j)) (sample D d) :=
    fun j _ => point_integrable D A i j
  unfold nodeCost
  rw [integral_add (integrable_const _) (integrable_finsetSum _ hi), integral_const,
    probReal_univ, one_smul, integral_finsetSum _ hi]
  refine add_le_add le_rfl ?_
  have hp (j : Fin d) :=
    (integral_pull (sample_one D j) (mix_potential_integrable D A i)).le.trans
      (mix_potential_bound D hc i)
  simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun j _ => hp j)

theorem average (hc : ∀ i j, (∫ w, potential D A i w ∂D.μ j) ≤ energy i j + 0.001)
    (hd : 1 ≤ d) (hf : Certificate d x f) (c : Column d → Fin 4) :
    log |((RowLabel.matrix d x f).det : ℝ)| ≤
      ∑ j, (exponentCost d (f j) (c j) + overhead d A D.H + d * (potentialMean (c j) + 0.001)) -
        6 * (d * ((d : ℝ) - 1) * mean) := by
  have := sample_prob D d
  have hi : ∀ j ∈ (univ : Finset (Column d)), Integrable
      (fun β => nodeCost D A β (f j) (c j)) (sample D d) :=
    fun j _ => cost_integrable D A _ _
  have hs := integrable_finsetSum _ hi
  have ht := (pairSum_integrable D d).const_mul (6 : ℝ)
  have ha := integral_mono_ae (integrable_const (log |((RowLabel.matrix d x f).det : ℝ)|))
    (hs.sub ht) ((sample_injective D d).mono (nodes D A hf c))
  simp only [integral_const, probReal_univ, one_smul, Pi.sub_apply] at ha
  rw [integral_sub hs ht, integral_finsetSum _ hi, integral_const_mul, pairSum_integral D hd] at ha
  exact ha.trans (sub_le_sub (sum_le_sum (fun j _ => cost_integral D hc (f j) (c j))) le_rfl)

#print axioms point_integrable
#print axioms cost_integrable
#print axioms cost_integral
#print axioms average

end DyadicNine.Arch
end

