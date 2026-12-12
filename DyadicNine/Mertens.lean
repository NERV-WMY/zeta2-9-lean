module

public import Mathlib.Analysis.SpecialFunctions.Log.Sum
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The prime sums in the logarithmic average of §8

Legendre's formula bounds the prime multiplicities in a factorial on
both sides. A telescoping estimate controls the higher powers by a
finite sum, uniformly in the cutoff. All logarithms are natural.
-/

public section

namespace DyadicNine.Mertens

open Finset Real

theorem sum_log_primes_le (N : ℕ) :
    (∑ p ∈ (range (N + 1)).filter Nat.Prime, log p) ≤ 3 * (N : ℝ) := by
  rw [← Nat.primesLE_eq_filter_range, ← Chebyshev.theta_eq_sum_primesLE_log]
  refine (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N)).trans ?_
  exact mul_le_mul_of_nonneg_right
    (by linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]) (Nat.cast_nonneg _)

theorem log_increment {x : ℝ} (hx : 1 ≤ x) :
    x * (log (x + 1) - log x) ≤ 1 := by
  have hx₀ : 0 < x := by linarith
  have h := log_le_sub_one_of_pos (show 0 < (x + 1) / x by positivity)
  rw [log_div (by positivity) hx₀.ne', add_div, div_self hx₀.ne'] at h
  rw [mul_comm, ← le_div_iff₀ hx₀]
  linarith

/-- A majorant for the higher prime powers, valid also at the first step. -/
theorem higher_powers_step {x : ℝ} (hx : 1 ≤ x) :
    log (x + 1) / ((x + 1) * x) + (log (x + 1) + 2) / (x + 1) ≤
      (log x + 2) / x := by
  have hx₀ : 0 < x := by linarith
  have h := log_increment hx
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ x + 1 by positivity)
  field_simp
  nlinarith only [h', hx]

theorem higher_powers_sum_le (N : ℕ) :
    (∑ m ∈ range (N + 1), log m / ((m : ℝ) * (m - 1))) ≤ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · norm_num
  have ht : (∑ m ∈ range (N + 1), log m / ((m : ℝ) * (m - 1))) +
      (log N + 2) / N ≤ 2 := by
    induction N, hN using Nat.le_induction with
    | base => norm_num [sum_range_succ]
    | succ n hn ih =>
      rw [sum_range_succ, Nat.cast_succ, add_sub_cancel_right, add_assoc]
      have hs := higher_powers_step (x := n) (by exact_mod_cast hn)
      linarith only [ih, hs]
  exact le_trans (le_add_of_nonneg_right (by positivity)) ht

theorem prime_higher_powers_le (N : ℕ) :
    (∑ p ∈ Nat.primesLE N, log p / ((p : ℝ) * (p - 1))) ≤ 2 := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset Nat.Prime (range (N + 1))) ?_)
    (higher_powers_sum_le N)
  intro m _ _
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  exact div_nonneg (log_natCast_nonneg m)
    (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hm'))

/-- Uniform bound for the weighted errors from the endpoint rule. -/
theorem sum_log_div_sq_le (N : ℕ) :
    (∑ p ∈ (range (N + 1)).filter Nat.Prime, log p / (p : ℝ)^2) ≤ 2 := by
  rw [← Nat.primesLE_eq_filter_range]
  refine (sum_le_sum fun p hp => ?_).trans (prime_higher_powers_le N)
  have h : 1 < (p : ℝ) := by exact_mod_cast Nat.one_lt_of_mem_primesLE hp
  exact div_le_div_of_nonneg_left (log_natCast_nonneg p)
    (mul_pos (by linarith) (sub_pos.mpr h)) (by nlinarith)

theorem log_factorial_eq (N : ℕ) :
    log N.factorial = ∑ p ∈ Nat.primesLE N, (N.factorial.factorization p : ℝ) * log p := by
  have he : N.factorial.primeFactors = Nat.primesLE N := by
    ext p
    rw [Nat.mem_primeFactors, Nat.mem_primesLE]
    exact ⟨fun ⟨hp, h, _⟩ => ⟨hp.dvd_factorial.mp h, hp⟩,
      fun ⟨h, hp⟩ => ⟨hp, hp.dvd_factorial.mpr h, Nat.factorial_ne_zero _⟩⟩
  rw [log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization, he]

theorem first_power_le {p : ℕ} (hp : p.Prime) (N : ℕ) :
    (N : ℝ) / p ≤ (N.factorial.factorization p : ℝ) + 1 := by
  have h₁ : N / p ≤ N.factorial.factorization p := by
    rw [Nat.factorization_factorial hp (show Nat.log p N < Nat.log p N + 2 by omega)]
    have hmem : 1 ∈ Ico 1 (Nat.log p N + 2) := mem_Ico.mpr ⟨le_rfl, by omega⟩
    simpa using single_le_sum (f := fun i => N / p ^ i) (fun _ _ => Nat.zero_le _) hmem
  have h₂ := (Nat.lt_mul_div_succ N hp.pos).le.trans
    (Nat.mul_le_mul_left p (Nat.add_le_add_right h₁ 1))
  rw [div_le_iff₀ (by exact_mod_cast hp.pos : 0 < (p : ℝ)), mul_comm]
  exact_mod_cast h₂

theorem all_powers_le {p : ℕ} (hp : p.Prime) (N : ℕ) :
    (N.factorial.factorization p : ℝ) ≤ N / ((p : ℝ) - 1) := by
  have h : (p - 1) * N.factorial.factorization p ≤ N := by
    rw [Nat.sub_one_mul_factorization_factorial hp]
    exact Nat.sub_le _ _
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hcast : (p : ℝ) - 1 = ↑(p - 1 : ℕ) := by rw [Nat.cast_sub hp.one_le, Nat.cast_one]
  rw [le_div_iff₀ (sub_pos.mpr hp'), mul_comm, hcast]
  exact_mod_cast h

theorem first_power_sum_le (N : ℕ) :
    (N : ℝ) * (∑ p ∈ Nat.primesLE N, log p / p) ≤ log N.factorial + 3 * N := by
  refine le_trans ?_ (add_le_add_right (sum_log_primes_le N) (log N.factorial))
  rw [log_factorial_eq, mul_sum, ← Nat.primesLE_eq_filter_range, ← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  have h := mul_le_mul_of_nonneg_right (first_power_le (Nat.prime_of_mem_primesLE hp) N)
    (log_natCast_nonneg p)
  rw [add_mul, one_mul, div_mul_eq_mul_div, mul_div_assoc] at h
  exact h

theorem all_powers_sum_le (N : ℕ) :
    log N.factorial ≤ (N : ℝ) * ((∑ p ∈ Nat.primesLE N, log p / p) + 2) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add_right (prime_higher_powers_le N) (∑ p ∈ Nat.primesLE N, log p / p))
    (Nat.cast_nonneg N))
  rw [log_factorial_eq, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun p hp => ?_
  have h : 1 < (p : ℝ) := by exact_mod_cast Nat.one_lt_of_mem_primesLE hp
  have hp₀ : 0 < (p : ℝ) := by linarith
  have hp₁ : 0 < (p : ℝ) - 1 := sub_pos.mpr h
  refine le_of_le_of_eq (mul_le_mul_of_nonneg_right
    (all_powers_le (Nat.prime_of_mem_primesLE hp) N) (log_natCast_nonneg p)) ?_
  field_simp
  ring

theorem prime_sum_error (N : ℕ) (hN : 1 ≤ N) :
    |(∑ p ∈ (range (N + 1)).filter Nat.Prime, log p / p) - log N| ≤ 4 := by
  have h : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have h₀ : 0 < (N : ℝ) := by linarith
  have hl := le_sum_log' h
  have hu := sum_log_le' h
  rw [Nat.floor_natCast, sum_log_eq_log_factorial] at hl hu
  rw [← Nat.primesLE_eq_filter_range, abs_le]
  constructor
  · apply le_of_mul_le_mul_left _ h₀
    linarith only [hl, all_powers_sum_le N]
  · apply le_of_mul_le_mul_left _ h₀
    linarith only [hu, first_power_sum_le N, h₀]

/-- The bounded error in the prime harmonic sum used in §8. -/
theorem prime_sum :
    ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
      |(∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, Real.log p / p) - Real.log N| ≤ C :=
  ⟨4, prime_sum_error⟩

#print axioms sum_log_primes_le
#print axioms log_increment
#print axioms higher_powers_step
#print axioms higher_powers_sum_le
#print axioms prime_higher_powers_le
#print axioms sum_log_div_sq_le
#print axioms log_factorial_eq
#print axioms first_power_le
#print axioms all_powers_le
#print axioms first_power_sum_le
#print axioms all_powers_sum_le
#print axioms prime_sum_error
#print axioms prime_sum

end DyadicNine.Mertens
