module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The product formula is written with a signed odd-prime loss.
The same rational number occurs at every place.
-/

open Finset Filter
open scoped Topology

@[expose] public noncomputable section
namespace DyadicNine

def supportPrimes (x : ℚ) : Finset ℕ :=
  insert 2 (x.num.natAbs.primeFactors ∪ x.den.primeFactors)

def oddPrimes (x : ℚ) : Finset ℕ := (supportPrimes x).erase 2

def oddCost (x : ℚ) : ℝ :=
  ∑ p ∈ oddPrimes x, -(padicValRat p x : ℝ) * Real.log p

theorem support_prime {x : ℚ} {p : ℕ} (hp : p ∈ supportPrimes x) : p.Prime := by
  rcases mem_insert.mp hp with h | h
  · exact h.symm ▸ Nat.prime_two
  rcases mem_union.mp h with h | h <;> exact Nat.prime_of_mem_primeFactors h

theorem odd_prime {x : ℚ} {p : ℕ} (hp : p ∈ oddPrimes x) : p.Prime ∧ p ≠ 2 :=
  ⟨support_prime (mem_erase.mp hp).2, (mem_erase.mp hp).1⟩

theorem log_nat_on_superset (n : ℕ) (s : Finset ℕ) (hs : n.primeFactors ⊆ s) :
    Real.log n = ∑ p ∈ s, (n.factorization p : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  refine Finset.sum_subset hs ?_
  intro p _ hn
  have hz : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hn
  rw [hz, Nat.cast_zero, zero_mul]

theorem rat_val_cast (x : ℚ) {p : ℕ} (hp : p.Prime) :
    (padicValRat p x : ℝ) =
      (x.num.natAbs.factorization p : ℝ) - (x.den.factorization p : ℝ) := by
  rw [padicValRat_def, padicValInt, Nat.factorization_def _ hp,
    Nat.factorization_def _ hp, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]

theorem log_rat_total {x : ℚ} (hx : x ≠ 0) :
    Real.log |(x : ℝ)| =
      ∑ p ∈ supportPrimes x, (padicValRat p x : ℝ) * Real.log p := by
  have hnum : x.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hx)
  have habs : |(x : ℝ)| = (x.num.natAbs : ℝ) / x.den := by
    rw [Rat.cast_def, abs_div, Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg (Nat.cast_nonneg x.den : (0 : ℝ) ≤ x.den)]
  have hN : x.num.natAbs.primeFactors ⊆ supportPrimes x :=
    fun _ hp => mem_insert_of_mem (mem_union_left _ hp)
  have hD : x.den.primeFactors ⊆ supportPrimes x :=
    fun _ hp => mem_insert_of_mem (mem_union_right _ hp)
  rw [habs, Real.log_div (Nat.cast_ne_zero.mpr hnum) (Nat.cast_ne_zero.mpr x.den_ne_zero),
    log_nat_on_superset _ _ hN, log_nat_on_superset _ _ hD, ← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro p hp
  rw [rat_val_cast x (support_prime hp), sub_mul]

theorem product_formula {x : ℚ} (hx : x ≠ 0) :
    Real.log |(x : ℝ)| = (padicValRat 2 x : ℝ) * Real.log 2 - oddCost x := by
  have h2 : 2 ∈ supportPrimes x := mem_insert_self _ _
  have he := sum_erase_add (supportPrimes x)
    (fun p => (padicValRat p x : ℝ) * Real.log p) h2
  rw [log_rat_total hx, ← he, oddCost, oddPrimes]
  simp only [neg_mul, sum_neg_distrib, Nat.cast_ofNat, sub_neg_eq_add, add_comm]

/-- A single nonzero rational determinant cannot meet the three bounds. -/
theorem incompatible_bounds {x : ℚ} {d : ℕ} (hd : 0 < d) (hx : x ≠ 0)
    (h₂ : 143.119 * (d : ℝ)^2 ≤ (padicValRat 2 x : ℝ))
    (ho : oddCost x ≤ 60.38 * (d : ℝ)^2)
    (hArch : Real.log |(x : ℝ)| ≤ 38.70 * (d : ℝ)^2) : False := by
  have hpos : 0 < (d : ℝ)^2 := by positivity
  have hval : 0 ≤ (padicValRat 2 x : ℝ) :=
    le_trans (by positivity) h₂
  have hl : (0.693 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hp := mul_le_mul_of_nonneg_left hl hval
  linarith only [product_formula hx, hp, h₂, ho, hArch, hpos]

/-- The estimate at odd primes is only needed on a cofinal set of degrees. -/
theorem no_determinant_family (D : ℕ → ℚ)
    (hne : ∀ᶠ (d : ℕ) in atTop, D d ≠ 0)
    (h₂ : ∀ᶠ (d : ℕ) in atTop, 143.119 * (d : ℝ)^2 ≤ (padicValRat 2 (D d) : ℝ))
    (ho : ∃ᶠ (d : ℕ) in atTop, oddCost (D d) ≤ 60.38 * (d : ℝ)^2)
    (hArch : ∀ᶠ (d : ℕ) in atTop, Real.log |(D d : ℝ)| ≤ 38.70 * (d : ℝ)^2) : False := by
  obtain ⟨d, hod, hd, hnd, h₂d, hArchd⟩ :=
    (ho.and_eventually ((eventually_gt_atTop 0).and (hne.and (h₂.and hArch)))).exists
  exact incompatible_bounds hd hnd h₂d hod hArchd

#print axioms support_prime
#print axioms odd_prime
#print axioms log_nat_on_superset
#print axioms rat_val_cast
#print axioms log_rat_total
#print axioms product_formula
#print axioms incompatible_bounds
#print axioms no_determinant_family

end DyadicNine
end
