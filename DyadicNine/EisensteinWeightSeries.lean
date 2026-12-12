module

public import DyadicNine.EisensteinWeightDescent
public import DyadicNine.Branch
public import DyadicNine.LevelTwoSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
The fixed-weight series T has the specified odd-divisor coefficients.
Its Eisenstein decomposition follows by splitting off the even divisors.
-/

@[expose] public noncomputable section
namespace DyadicNine.EisensteinWeight

open scoped PowerSeries ArithmeticFunction.sigma
open LevelTwo Ramanujan
local notation "L" => LaurentSeries ℚ

def T (k : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun n =>
  if n = 0 then negValue k / 2 else
    ∑ m ∈ n.divisors, if Odd m then (m : ℚ)^(k-1) else 0

theorem coeff_T (k n : ℕ) : (T k).coeff n =
    if n = 0 then negValue k / 2 else
      ∑ m ∈ n.divisors, if Odd m then (m : ℚ)^(k-1) else 0 :=
  PowerSeries.coeff_mk _ _

theorem cast_sigma (r n : ℕ) :
    (σ r n : ℚ) = ∑ d ∈ n.divisors, (d : ℚ)^r := by
  rw [ArithmeticFunction.sigma_apply, Nat.cast_sum]
  simp

theorem even_divisors (n : ℕ) :
    (2*n).divisors.filter (fun d => 2 ∣ d) = n.divisors.image (2 * ·) := by
  ext d
  rw [Finset.mem_filter, Finset.mem_image, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd, hn⟩, ⟨m,rfl⟩⟩
    exact ⟨m, Nat.mem_divisors.mpr
      ⟨(Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hd, by omega⟩, rfl⟩
  · rintro ⟨m, hm, rfl⟩
    obtain ⟨hd, hn⟩ := Nat.mem_divisors.mp hm
    exact ⟨⟨Nat.mul_dvd_mul_left _ hd, by omega⟩, dvd_mul_right _ _⟩

theorem even_sigma (r n : ℕ) :
    (∑ d ∈ n.divisors.filter (fun m => 2 ∣ m), (d : ℚ)^r) =
      if 2 ∣ n then 2^r * (σ r (n/2) : ℚ) else 0 := by
  split
  · rename_i h
    obtain ⟨m,rfl⟩ := h
    rw [even_divisors, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
      cast_sigma, Finset.mul_sum, Finset.sum_image]
    · exact Finset.sum_congr rfl fun d _ => by rw [Nat.cast_mul, Nat.cast_ofNat, mul_pow]
    · intro i _ j _ hij
      change 2*i = 2*j at hij
      omega
  · rename_i h
    apply Finset.sum_eq_zero
    intro d hd
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hd
    exact (h (he.trans (Nat.mem_divisors.mp hm).1)).elim

theorem odd_sigma (r n : ℕ) :
    (∑ m ∈ n.divisors, if Odd m then (m : ℚ)^r else 0) =
      (σ r n : ℚ) - if 2 ∣ n then 2^r * (σ r (n/2) : ℚ) else 0 := by
  rw [← even_sigma, cast_sigma, Finset.sum_filter, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m _
  by_cases hm : 2 ∣ m
  · rw [ite_eq_left hm, sub_self, ite_eq_right (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr hm))]
  rw [ite_eq_right hm, sub_zero, ite_eq_left (Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp hm))]

def scale (k : ℕ) : ℚ := -bernoulli k / (2*k)

theorem scale_coeff {k : ℕ} (hk : 3 ≤ k) (he : Even k) :
    scale k * (-(2*k/bernoulli k)) = 1 := by
  have hB : bernoulli k ≠ 0 := by
    intro h
    have hb := norm_bernoulli_even (by omega : 2 ≤ k) he
    rw [h, Rat.cast_zero, norm_zero] at hb
    norm_num at hb
  have hn : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [scale]
  field_simp

theorem T_eq {k : ℕ} (hk : 3 ≤ k) (he : Even k) :
    T k = PowerSeries.C (scale k) * (series k - PowerSeries.C ((2:ℚ)^(k-1)) *
      PowerSeries.expand 2 (by decide) (series k)) := by
  ext n
  rw [coeff_T, PowerSeries.coeff_C_mul, map_sub, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_expand, series, coeff_eisenstein, coeff_eisenstein]
  by_cases h : n = 0
  · subst n
    have hn : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [dvd_zero, ↓reduceIte, Nat.zero_div, negValue, scale]
    field_simp
  rw [ite_eq_right h, ite_eq_right h, odd_sigma]
  by_cases ht : 2 ∣ n
  · have h2 : n/2 ≠ 0 := by omega
    rw [ite_eq_left ht, ite_eq_left ht, ite_eq_right h2, mul_sub,
      ← mul_assoc, scale_coeff hk he, one_mul, mul_left_comm (scale k),
      ← mul_assoc (scale k), scale_coeff hk he, one_mul]
  rw [ite_eq_right ht, ite_eq_right ht, mul_zero, sub_zero, sub_zero,
    ← mul_assoc, scale_coeff hk he, one_mul]

theorem T_laurent {k : ℕ} (hk : 3 ≤ k) (he : Even k) :
    (T k : L) = HahnSeries.C (scale k) *
      ((series k : L) - HahnSeries.C ((2:ℚ)^(k-1)) * dbl (series k : L)) := by
  rw [T_eq hk he, PowerSeries.coe_mul, PowerSeries.coe_C,
    PowerSeries.coe_sub, PowerSeries.coe_mul, PowerSeries.coe_C, dbl, Lambert.expand_two_coe]

#print axioms coeff_T
#print axioms cast_sigma
#print axioms even_divisors
#print axioms even_sigma
#print axioms odd_sigma
#print axioms scale_coeff
#print axioms T_eq
#print axioms T_laurent

end DyadicNine.EisensteinWeight
end
