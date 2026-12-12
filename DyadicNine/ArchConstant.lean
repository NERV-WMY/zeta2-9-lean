module

public import DyadicNine.ArchLimits
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Exact first moments of the four bands in units of 1/800. Combining
them with half the ordered-pair energy recovers the checked circle
cost, including its diagonal terms.
-/

@[expose] public noncomputable section
namespace DyadicNine.Arch

open CircleCost
set_option maxHeartbeats 3500000

def moment : ℝ :=
  (-2915 * t 0 - 553 * t 1 + 804 * t 2 + 4676 * t 3) / 800

theorem total_main :
    (∑ b, windowMain (height b)) = moment + 12 * mean := by
  rw [Fintype.sum_sum_type, Fintype.sum_bool]
  norm_num [Fin.sum_univ_succ, height, OddRound.weight, windowMain, sectionMain, moment, mean,
    weight, s, min_def]
  ring

theorem energy_index (i j : Fin 4) :
    energy i j = (if i.val ≤ j.val then t i else t j) + C i j := by
  unfold energy
  split
  · exact congrArg (· + C i j) (max_eq_left (t_strictAnti.antitone (by assumption)))
  · exact congrArg (· + C i j) (max_eq_right (t_strictAnti.antitone
      (show j ≤ i from le_of_not_ge (by assumption))))

theorem moment_pair : moment + 6 * mean = U := by
  norm_num [moment, mean, potentialMean, weight, U, energy_index, Fin.sum_univ_succ, s, B]
  ring

theorem cost_identity : (∑ b, windowMain (height b)) - 6 * mean = U := by
  rw [total_main, ← moment_pair]
  ring

#print axioms total_main
#print axioms energy_index
#print axioms moment_pair
#print axioms cost_identity

end DyadicNine.Arch
end

