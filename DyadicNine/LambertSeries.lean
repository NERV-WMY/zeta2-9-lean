module

public import DyadicNine.LaurentEuler
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.Topology.Instances.Rat

/-!
The Lambert series supported on odd geometric progressions. Every coefficient
is a finite sum. Its ninth Euler derivative has an integral divisor formula.
-/

@[expose] public noncomputable section
namespace DyadicNine.Lambert

open scoped PowerSeries PowerSeries.WithPiTopology ArithmeticFunction.sigma
open LaurentEuler

def term (m : ℕ) : ℚ⟦X⟧ :=
  if Odd m then PowerSeries.C ((m : ℚ) ^ 9)⁻¹ *
    (PowerSeries.X ^ m * (1 - PowerSeries.X ^ m)⁻¹) else 0

def g : ℚ⟦X⟧ := PowerSeries.mk fun n =>
  ∑ m ∈ n.divisors, if Odd m then ((m : ℚ) ^ 9)⁻¹ else 0

theorem coeff_g (n : ℕ) :
    g.coeff n = ∑ m ∈ n.divisors, if Odd m then ((m : ℚ) ^ 9)⁻¹ else 0 :=
  PowerSeries.coeff_mk _ _

theorem geometric {m : ℕ} (hm : m ≠ 0) :
    (PowerSeries.mk fun n => if m ∈ n.divisors then (1 : ℚ) else 0) =
      PowerSeries.X ^ m * (1 - PowerSeries.X ^ m)⁻¹ := by
  apply (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [hm])).mpr
  rw [mul_sub, mul_one]
  ext n
  rw [map_sub, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X_pow,
    PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  rcases lt_trichotomy n m with h | rfl | h
  · have hn : m ∉ n.divisors := fun hd => h.not_ge (Nat.divisor_le hd)
    simp [hn, h.not_ge, h.ne]
  · simp [Nat.mem_divisors, hm]
  · have he : m ∣ n - m ↔ m ∣ n := by
      conv_rhs => rw [← Nat.sub_add_cancel h.le]
      exact Nat.dvd_add_self_right.symm
    simp [Nat.mem_divisors, h.le, h.ne', Nat.ne_of_gt (Nat.sub_pos_of_lt h),
      Nat.ne_of_gt (Nat.zero_lt_of_lt h), he]

theorem coeff_term (m n : ℕ) :
    (term m).coeff n = if m ∈ n.divisors then
      (if Odd m then ((m : ℚ) ^ 9)⁻¹ else 0) else 0 := by
  by_cases ho : Odd m
  · have hm : m ≠ 0 := by rintro rfl; simp at ho
    rw [term, ite_eq_left ho, ← geometric hm, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_mk, ite_eq_left ho]
    split <;> simp
  simp [term, ho]

theorem hasSum_g : HasSum term g := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro n
  have he : g.coeff n = ∑ m ∈ n.divisors, (term m).coeff n := by
    rw [coeff_g]
    exact Finset.sum_congr rfl fun m hm => by rw [coeff_term, ite_eq_left hm]
  rw [he]
  exact hasSum_sum_of_ne_finset_zero fun m hm => by rw [coeff_term, ite_eq_right hm]

theorem cast_sigma9 (n : ℕ) :
    (σ 9 n : ℚ) = ∑ d ∈ n.divisors, (d : ℚ) ^ 9 := by
  rw [ArithmeticFunction.sigma_apply, Nat.cast_sum]
  simp

theorem even_sum (n : ℕ) :
    (∑ d ∈ n.divisors, if 2 ∣ n / d then (d : ℚ) ^ 9 else 0) =
      if 2 ∣ n then (σ 9 (n / 2) : ℚ) else 0 := by
  by_cases hn : n = 0
  · simp [hn]
  by_cases ht : 2 ∣ n
  · have hd : n / 2 ∣ n := ⟨2, (Nat.div_mul_cancel ht).symm⟩
    rw [ite_eq_left ht, cast_sigma9, ← Nat.divisors_filter_dvd_of_dvd hn hd,
      Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d h
    simp only [Nat.dvd_div_iff_mul_dvd (Nat.mem_divisors.mp h).1,
      Nat.dvd_div_iff_mul_dvd ht, mul_comm d 2]
  rw [ite_eq_right ht]
  refine Finset.sum_eq_zero fun d hd => ite_eq_right ?_
  intro hv
  exact ht (hv.trans ⟨d, (Nat.div_mul_cancel (Nat.mem_divisors.mp hd).1).symm⟩)

theorem scaled_g (n : ℕ) :
    (n : ℚ) ^ 9 * g.coeff n =
      (σ 9 n : ℚ) - if 2 ∣ n then (σ 9 (n / 2) : ℚ) else 0 := by
  rw [coeff_g, ← Nat.sum_div_divisors, Finset.mul_sum, cast_sigma9, ← even_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases h : 2 ∣ n / d
  · rw [ite_eq_left h, ite_eq_right (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr h)),
      mul_zero, sub_self]
  rw [ite_eq_right h, ite_eq_left (Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp h)), sub_zero]
  have hmul : n / d * d = n := Nat.div_mul_cancel (Nat.mem_divisors.mp hd).1
  have hq : ((n / d : ℕ) : ℚ) ≠ 0 := by
    apply Nat.cast_ne_zero.mpr
    intro hz
    exact (Nat.mem_divisors.mp hd).2 (by rw [← hmul, hz, zero_mul])
  have hn : (n : ℚ) = (d : ℚ) * ((n / d : ℕ) : ℚ) := by
    rw [mul_comm, ← Nat.cast_mul, hmul]
  rw [hn, mul_pow, mul_inv_cancel_right₀ (pow_ne_zero 9 hq)]

def G : LaurentSeries ℚ := g

theorem coeff_G (n : ℕ) :
    G.coeff n = ∑ m ∈ n.divisors, if Odd m then ((m : ℚ) ^ 9)⁻¹ else 0 := by
  rw [G, LaurentSeries.coeff_coe_powerSeries, coeff_g]

theorem coeff_theta_nine (n : ℕ) :
    (theta^[9] G).coeff n = (σ 9 n : ℚ) -
      if 2 ∣ n then (σ 9 (n / 2) : ℚ) else 0 := by
  rw [coeff_iterate_theta, Int.cast_natCast, G, LaurentSeries.coeff_coe_powerSeries, scaled_g]

#print axioms term
#print axioms g
#print axioms coeff_g
#print axioms geometric
#print axioms coeff_term
#print axioms hasSum_g
#print axioms cast_sigma9
#print axioms even_sum
#print axioms scaled_g
#print axioms G
#print axioms coeff_G
#print axioms coeff_theta_nine

end DyadicNine.Lambert
end
