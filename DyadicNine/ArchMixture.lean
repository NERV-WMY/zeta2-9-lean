module

public import DyadicNine.ArchData
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Positivity

/-!
The fixed sampling law on the four circles and its ordered-pair energy.
-/

@[expose] public noncomputable section
namespace DyadicNine.Arch

open MeasureTheory Real Finset
open scoped ENNReal
set_option maxHeartbeats 700000

def weight (i : Fin 4) : ℝ := CircleCost.s i / 12

theorem weight_pos (i : Fin 4) : 0 < weight i :=
  div_pos (CircleCost.s_pos i) (by norm_num)

theorem total_weight : (∑ i, weight i) = 1 := by
  simp only [weight, ← Finset.sum_div, CircleCost.sum_s]
  norm_num

def potentialMean (i : Fin 4) : ℝ := ∑ j, weight j * energy i j

def mean : ℝ := ∑ i, weight i * potentialMean i

variable {κ α : Type*} [Fintype κ] [MeasurableSpace α]

def combine (w : κ → ℝ) (μ : κ → Measure α) :=
  ∑ i, ENNReal.ofReal (w i) • μ i

theorem combine_integrable (w : κ → ℝ) {μ : κ → Measure α} {f : α → ℝ}
    (hf : ∀ i, Integrable f (μ i)) : Integrable f (combine w μ) :=
  integrable_finsetSum_measure.mpr fun i _ => (hf i).smul_measure ENNReal.ofReal_ne_top

theorem combine_integral {w : κ → ℝ} (hw : ∀ i, 0 ≤ w i)
    {μ : κ → Measure α} {f : α → ℝ} (hf : ∀ i, Integrable f (μ i)) :
    (∫ z, f z ∂combine w μ) = ∑ i, w i * ∫ z, f z ∂μ i := by
  unfold combine
  rw [integral_finsetSum_measure (fun i _ => (hf i).smul_measure ENNReal.ofReal_ne_top)]
  exact sum_congr rfl fun i _ => by
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hw i), smul_eq_mul]

variable {x : ℚ} (D : Data x)

def mix : Measure ℂ := combine weight D.μ

theorem mix_prob : IsProbabilityMeasure (mix D) := by
  have hi : ∀ i, IsProbabilityMeasure (D.μ i) := D.prob
  constructor
  rw [mix, combine, ← Measure.sum_fintype, Measure.sum_apply _ MeasurableSet.univ,
    tsum_fintype]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (weight_pos i).le), total_weight,
    ENNReal.ofReal_one]

theorem mix_diffuse : NullSingletonClass (mix D) := by
  have hi : ∀ i, NullSingletonClass (D.μ i) := D.diffuse
  constructor
  intro a
  rw [mix, combine, ← Measure.sum_fintype, Measure.sum_apply _ (measurableSet_singleton a)]
  simp

theorem product_mix :
    (mix D).prod (mix D) =
      combine (fun p : Fin 4 × Fin 4 => weight p.1 * weight p.2)
        (fun p => (D.μ p.1).prod (D.μ p.2)) := by
  have hi : ∀ i, IsProbabilityMeasure (D.μ i) := D.prob
  unfold mix combine
  rw [← Measure.sum_fintype, Measure.prod_sum, Measure.sum_fintype]
  refine sum_congr rfl fun p _ => ?_
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    ENNReal.ofReal_mul (weight_pos _).le]

theorem pair_integrable : Integrable kernel ((mix D).prod (mix D)) := by
  rw [product_mix]
  exact combine_integrable _ fun p => D.integrable _ _

theorem pair_integral : (∫ w, kernel w ∂(mix D).prod (mix D)) = mean := by
  rw [product_mix, combine_integral
    (fun p : Fin 4 × Fin 4 => mul_nonneg (weight_pos p.1).le (weight_pos p.2).le)
    (fun p => D.integrable p.1 p.2), Fintype.sum_prod_type]
  simp only [D.pair, mean, potentialMean, mul_sum, mul_assoc]

#print axioms weight_pos
#print axioms total_weight
#print axioms combine_integrable
#print axioms combine_integral
#print axioms mix_prob
#print axioms mix_diffuse
#print axioms product_mix
#print axioms pair_integrable
#print axioms pair_integral

end DyadicNine.Arch
end

