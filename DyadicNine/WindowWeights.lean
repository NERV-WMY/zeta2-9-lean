module

public import DyadicNine.WindowParity
public import DyadicNine.CubicLattice
public import DyadicNine.JetWeights
import Mathlib.Algebra.Algebra.Rat

/-!
Polynomial coordinates of the concrete columns and separation of all
rational jet coefficients by their projection to degree below nine.
-/

@[expose] public noncomputable section
namespace DyadicNine.DoubleParameter

open LevelTwo JetConnection Polynomial
local notation "L" => LaurentSeries ℚ
attribute [local instance] LevelTwo.charL diffL diffK diffKL diffE diffKE
set_option synthInstance.maxHeartbeats 175000
set_option maxHeartbeats 1250000
set_option maxRecDepth 4096

theorem integral_column (d : ℕ) (b : Column d) : integralVector (column d b) := by
  rcases b with ⟨r,k⟩ | ⟨i,k⟩
  · exact (integralVector.root_pow r.val).smul (pow_mem J_mem_polyBase k.val)
  · exact (integralVector.seed.iterate i.val).smul (pow_mem J_mem_polyBase k.val)

theorem integral_combination (d : ℕ) (w : Column d → ℚ) : integralVector (combination d w) := by
  apply integralVector.sum
  intro b _
  exact (integral_column d b).smul (polyBase.algebraMap_mem (w b))

def jetWeight (d : ℕ) (w : Column d → ℚ) (i : Fin 9) : base :=
  ∑ k : Fin d, algebraMap ℚ base (w (.inr (i,k))) * J^k.val

theorem combination_snd (d : ℕ) (w : Column d → ℚ) :
    (combination d w).2 = ∑ i : Fin 9, jetWeight d w i • transform a c i.val := by
  rw [combination, Fintype.sum_sum_type, Prod.snd_add, Prod.snd_sum, Prod.snd_sum]
  rw [Finset.sum_eq_zero (f := fun b : Fin 3 × Fin (d+12) =>
    (algebraMap ℚ base (w (.inl b)) • column d (.inl b)).2) (by
      rintro ⟨r,k⟩ _
      change algebraMap ℚ base (w (.inl (r,k))) • (J^k.val • (0 : degreeLT base 9)) = 0
      rw [smul_zero, smul_zero]), zero_add, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [jetWeight, Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [column, Y_iterate i.val (by omega), mul_smul]
  rfl

theorem jetWeight_zero (d : ℕ) (w : Column d → ℚ) (h : (combination d w).2 = 0)
    (i : Fin 9) : jetWeight d w i = 0 := by
  rw [combination_snd] at h
  exact Fintype.linearIndependent_iff.mp (transform_independent a c) (jetWeight d w) h i

theorem zero_of_jetWeight (d : ℕ) (w : Column d → ℚ) (i : Fin 9)
    (hi : jetWeight d w i = 0) (k : Fin d) : w (.inr (i,k)) = 0 := by
  have h := congrArg (algebraMap base L) hi
  simp only [jetWeight, map_sum, map_mul, map_pow, RingHom.map_rat_algebraMap, map_J,
    map_zero] at h
  exact power_coefficients DoubleParameter.trans (fun j : Fin d => w (.inr (i,j))) h k

theorem zero_jet_weights (d : ℕ) (w : Column d → ℚ) (h : (combination d w).2 = 0)
    (b : Fin 9 × Fin d) : w (.inr b) = 0 :=
  zero_of_jetWeight d w b.1 (jetWeight_zero d w h b.1) b.2

#print axioms integral_column
#print axioms integral_combination
#print axioms combination_snd
#print axioms jetWeight_zero
#print axioms zero_of_jetWeight
#print axioms zero_jet_weights

end DyadicNine.DoubleParameter
end
