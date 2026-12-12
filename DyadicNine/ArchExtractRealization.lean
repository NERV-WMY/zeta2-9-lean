module

public import DyadicNine.ArchExtractMultiplier
public import DyadicNine.DiscLaurent
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Ring

/-!
The analytic input reduces to Laurent summability for the fixed
unshifted rows and one evaluated series for the modular coordinate.
-/

@[expose] public noncomputable section
namespace DyadicNine.Arch

open DoubleParameter Retention LevelTwo
set_option maxHeartbeats 900000

variable {x : ℚ} {J : ℂ → ℂ}

theorem column_sum_at {d : ℕ} (b : Block) (j : Column d) {q r : ℂ}
    (hq : q ≠ 0) (hr : r ≠ 0) (he : r^2 = q)
    (hraw : Summable (fun n : ℤ => ((rawRow x b (family j)).coeff n : ℂ) * r^n))
    (hj : HasSum (fun n : ℤ => ((dbl Ramanujan.j).coeff n : ℂ) * r^n) (J q)) :
    HasSum (fun n : ℕ => (RowLabel.eval d x (offset b n) j : ℂ) * q^n)
      (q^(d+11) * multiplier x b (family j) q * J q ^ degree j) := by
  have ht := DiscLaurent.product hr (DiscLaurent.power hr hj (degree j)) hraw.hasSum
  rw [← factor_column x b j] at ht
  rw [multiplier_at hq hr he hraw.hasSum]
  convert extract_column x b j hr he ht using 1
  ring

def makeRealization
    (hraw : ∀ b a (r : ℂ), r ≠ 0 → ‖r‖ < 1 →
      Summable (fun n : ℤ => ((rawRow x b a).coeff n : ℂ) * r^n))
    (hj : ∀ r : ℂ, r ≠ 0 → ‖r‖ < 1 →
      HasSum (fun n : ℤ => ((dbl Ramanujan.j).coeff n : ℂ) * r^n) (J (r^2))) :
    Realization x J where
  m := multiplier x
  continuous b a := continuous_multiplier (hraw b a)
  series d b j q hq h1 := by
    obtain ⟨r,he⟩ := IsAlgClosed.exists_pow_nat_eq q zero_lt_two
    obtain ⟨hr,hr'⟩ := sqrt_disc hq h1 he
    have hv := hj r hr hr'
    rw [he] at hv
    exact column_sum_at b j hq hr he (hraw b (family j) r hr hr') hv

#print axioms makeRealization

#print axioms column_sum_at

end DyadicNine.Arch
end

