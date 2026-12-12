module

public import DyadicNine.CircleEnergyData
import Mathlib.Tactic.Ring

/-!
The analytic realization consists of twelve fixed multipliers for
each evaluation and power series identities for the individual columns.
Linearity then supplies the identities for all complex inputs.
-/

@[expose] public noncomputable section
namespace DyadicNine.Arch

open CircleEnergy DoubleParameter Retention Finset Metric
set_option maxHeartbeats 700000

def family {d : ℕ} : Column d → Family
  | .inl (a,_) => .inl a
  | .inr (a,_) => .inr a

def degree {d : ℕ} : Column d → ℕ
  | .inl (_,k) => k.val
  | .inr (_,k) => k.val

structure Realization (x : ℚ) (J : ℂ → ℂ) where
  m : Block → Family → ℂ → ℂ
  continuous : ∀ b a i, ContinuousOn (m b a) (sphere 0 (radius i))
  series : ∀ (d : ℕ) (b : Block) (j : Column d) (q : ℂ), q ≠ 0 → ‖q‖ < 1 →
    HasSum (fun n => (RowLabel.eval d x (offset b n) j : ℂ) * q^n)
      (q^(d+11) * m b (family j) q * J q ^ degree j)

variable {x : ℚ} {J : ℂ → ℂ} {d : ℕ}

theorem sum_columns (u : Vec d) (w : Family → ℂ) (q z : ℂ) :
    ∑ j, q^(d+11) * w (family j) * z ^ degree j * u j =
      q^(d+11) * ∑ a, w a * power d u a z := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, mul_add]
  simp only [Fintype.sum_prod_type, family, degree, power, mul_sum]
  congr 1 <;> (apply sum_congr rfl; intro a _; apply sum_congr rfl; intro k _; ring)

def value (S : Realization x J) (b : Block) (u : Vec d) (q : ℂ) :=
  q^(d+11) * ∑ a, S.m b a q * power d u a (J q)

theorem series_value (S : Realization x J) (b : Block) (u : Vec d) (q : ℂ) (hq : q ≠ 0)
    (hr : ‖q‖ < 1) :
    HasSum (fun n => coeff d x b n u * q^n) (value S b u q) := by
  have hs := hasSum_sum (s := univ) fun j _ => (S.series d b j q hq hr).mul_right (u j)
  rw [value, ← sum_columns u (fun a => S.m b a q)]
  refine hs.congr_fun fun n => ?_
  rw [coeff, dotProduct, sum_mul]
  exact sum_congr rfl fun j _ => by rw [complexRow, mul_right_comm]

#print axioms sum_columns
#print axioms series_value

end DyadicNine.Arch
end

