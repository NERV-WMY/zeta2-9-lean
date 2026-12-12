module

public import DyadicNine.Product
public import DyadicNine.OddProfile
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From local odd-prime losses to cofinal degrees

Small primes are counted by the square root. Positivity of the
profile permits adding every missing prime through the cutoff,
including two, on the upper-bound side. The signed loss itself
is summed over the exact finite support in the product formula.
-/

@[expose] public noncomputable section

namespace DyadicNine.OddSum

open Finset Filter Real
open DyadicNine.Tent DyadicNine.OddProfile

/-- The input ℓ is the negative valuation, before multiplication by log p. -/
def LossBound (C : ℝ) (d p : ℕ) (ℓ : ℝ) : Prop :=
  (p^2 ≤ 5 * d → ℓ * log p ≤ C * d * log (5 * (d : ℝ))) ∧
  (5 * d < p^2 → p ≤ 5 * d → ℓ ≤ d * Ψ ((p : ℝ) / d) + 783) ∧
  (5 * d < p → ℓ ≤ 0)

def profileTerm (d p : ℕ) : ℝ :=
  ((d : ℝ) * Ψ ((p : ℝ) / d) + 783) * log p

theorem profileTerm_nonneg (d p : ℕ) : 0 ≤ profileTerm d p :=
  mul_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Ψ_nonneg (by positivity)))
    (by norm_num)) (log_natCast_nonneg p)

theorem LossBound.weighted_le {C ℓ : ℝ} {d p : ℕ} (h : LossBound C d p ℓ) :
    ℓ * log p ≤
      (if p^2 ≤ 5 * d then C * d * log (5 * (d : ℝ)) else 0) +
      (if p ≤ 5 * d then profileTerm d p else 0) := by
  by_cases hs : p^2 ≤ 5 * d
  · rw [ite_eq_left hs]
    apply (h.1 hs).trans
    exact le_add_of_nonneg_right (by split; exact profileTerm_nonneg d p; exact le_rfl)
  rw [ite_eq_right hs, zero_add]
  by_cases hm : p ≤ 5 * d
  · rw [ite_eq_left hm]
    exact mul_le_mul_of_nonneg_right (h.2.1 (lt_of_not_ge hs) hm) (log_natCast_nonneg p)
  rw [ite_eq_right hm]
  exact mul_nonpos_of_nonpos_of_nonneg (h.2.2 (lt_of_not_ge hm)) (log_natCast_nonneg p)

theorem small_card (r : ℚ) (d : ℕ) :
    ((oddPrimes r).filter fun p => p^2 ≤ 5 * d).card ≤ Nat.sqrt (5 * d) := by
  have hs : ((oddPrimes r).filter fun p => p^2 ≤ 5 * d) ⊆ Icc 1 (Nat.sqrt (5 * d)) := by
    intro p hp
    obtain ⟨hp', hsq⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨(odd_prime hp').1.one_le, Nat.le_sqrt'.mpr hsq⟩
  simpa using card_le_card hs

theorem small_sum_le (r : ℚ) (d : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    (∑ p ∈ oddPrimes r, if p^2 ≤ 5 * d then C * d * log (5 * (d : ℝ)) else 0) ≤
      √(5 * (d : ℝ)) * (C * d * log (5 * (d : ℝ))) := by
  have hc : (((oddPrimes r).filter fun p => p^2 ≤ 5 * d).card : ℝ) ≤ √(5 * (d : ℝ)) := by
    have h := Real.nat_sqrt_le_real_sqrt (a := 5 * d)
    rw [Nat.cast_mul, Nat.cast_ofNat] at h
    exact le_trans (by exact_mod_cast small_card r d) h
  have hl : 0 ≤ log (5 * (d : ℝ)) := by simpa using log_natCast_nonneg (5 * d)
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

theorem profile_sum_le (r : ℚ) (d : ℕ) :
    (∑ p ∈ oddPrimes r, if p ≤ 5 * d then profileTerm d p else 0) ≤
      (d : ℝ) * primeSum Ψ d + 11745 * d := by
  have hs : ((oddPrimes r).filter fun p => p ≤ 5 * d) ⊆ Nat.primesLE (5 * d) := by
    intro p hp
    obtain ⟨hp', hpd⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨hpd, (odd_prime hp').1⟩
  rw [← sum_filter]
  refine (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => profileTerm_nonneg d p)).trans ?_
  have hθ := Mertens.sum_log_primes_le (5 * d)
  rw [← Nat.primesLE_eq_filter_range, Nat.cast_mul, Nat.cast_ofNat] at hθ
  calc
    _ = (d : ℝ) * primeSum Ψ d + 783 * ∑ p ∈ Nat.primesLE (5 * d), log p := by
      rw [primeSum, ← Nat.primesLE_eq_filter_range, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun p _ => ?_
      unfold profileTerm
      ring
    _ ≤ _ := by linarith only [hθ]

theorem oddCost_le {r : ℚ} {d : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hl : ∀ p ∈ oddPrimes r, LossBound C d p (-(padicValRat p r : ℝ))) :
    oddCost r ≤ (d : ℝ) * primeSum Ψ d +
      (√(5 * (d : ℝ)) * (C * d * log (5 * (d : ℝ))) + 11745 * d) := by
  refine (sum_le_sum fun p hp => (hl p hp).weighted_le).trans ?_
  rw [sum_add_distrib]
  linarith only [small_sum_le r d hC, profile_sum_le r d]

theorem eventually_log_le_sqrt {b : ℝ} (hb : 0 < b) :
    ∀ᶠ (d : ℕ) in atTop, log (5 * (d : ℝ)) ≤ b * √(5 * (d : ℝ)) := by
  have ht : Tendsto (fun d : ℕ => 5 * (d : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
  have hlo := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).def hb
  filter_upwards [ht.eventually hlo] with d hd
  rw [Real.norm_eq_abs, ← Real.sqrt_eq_rpow, Real.norm_of_nonneg (sqrt_nonneg _)] at hd
  exact (le_abs_self _).trans hd

theorem error_eventually_le {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ (d : ℕ) in atTop,
      √(5 * (d : ℝ)) * (C * d * log (5 * (d : ℝ))) + 11745 * d ≤ ε * (d : ℝ)^2 := by
  have hlarge : ∀ᶠ (d : ℕ) in atTop, 23490 / ε ≤ (d : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  have hlog := eventually_log_le_sqrt (show 0 < ε / (10 * C) by positivity)
  filter_upwards [hlarge, hlog] with d hd hl
  have hlin := mul_le_mul_of_nonneg_left ((div_le_iff₀ hε).mp hd) (Nat.cast_nonneg d)
  have hsmall : √(5 * (d : ℝ)) * (C * d * log (5 * (d : ℝ))) ≤ ε / 2 * (d : ℝ)^2 := by
    calc
      _ ≤ √(5 * (d : ℝ)) * (C * d * (ε / (10 * C) * √(5 * (d : ℝ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl (by positivity)) (sqrt_nonneg _)
      _ = (C * d * (ε / (10 * C))) * (√(5 * (d : ℝ)))^2 := by ring
      _ = ((ε / (10 * C)) * (10 * C)) / 2 * (d : ℝ)^2 := by
        rw [Real.sq_sqrt (by positivity)]
        ring
      _ = _ := by rw [div_mul_cancel₀ ε (by positivity : 10 * C ≠ 0)]
  linarith only [hlin, hsmall]

theorem eventually_oddCost_le (D : ℕ → ℚ) {C : ℝ} (hC : 0 < C)
    (hl : ∀ᶠ (d : ℕ) in atTop, ∀ p ∈ oddPrimes (D d),
      LossBound C d p (-(padicValRat p (D d) : ℝ))) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ (d : ℕ) in atTop, oddCost (D d) ≤ (d : ℝ) * primeSum Ψ d + ε * (d : ℝ)^2 := by
  filter_upwards [hl, error_eventually_le hC hε] with d hd he
  exact (oddCost_le hC.le hd).trans (add_le_add_right he _)

theorem frequently_oddCost_le (D : ℕ → ℚ)
    (hl : ∃ C : ℝ, 0 < C ∧ ∀ᶠ (d : ℕ) in atTop, ∀ p ∈ oddPrimes (D d),
      LossBound C d p (-(padicValRat p (D d) : ℝ))) :
    ∃ᶠ (d : ℕ) in atTop, oddCost (D d) ≤ 60.38 * (d : ℝ)^2 := by
  obtain ⟨C, hC, h⟩ := hl
  exact frequently_odd_le (fun d => oddCost (D d)) (eventually_oddCost_le D hC h)

/-- A per-prime allowance for the original rows with the remaining
rational term after the covered rows have been subtracted. -/
def denLoss (c : ℚ) (d p : ℕ) : ℝ :=
  ((17 / 5 : ℝ) * d + 1) * (c.den.factorization p : ℝ)

theorem denLoss_zero {c : ℚ} {d p : ℕ} (hd : c.den ^ 2 ≤ d) (hp : 5 * d < p^2) :
    denLoss c d p = 0 := by
  have hnd : ¬p ∣ c.den := by
    intro h
    have hs : p^2 ≤ c.den^2 := Nat.pow_le_pow_left (Nat.le_of_dvd c.den_pos h) 2
    omega
  rw [denLoss, Nat.factorization_eq_zero_of_not_dvd hnd, Nat.cast_zero, mul_zero]

theorem denLoss_log_le {c : ℚ} {d p : ℕ} (hd : c.den ^ 2 ≤ d) (hp : p.Prime) :
    denLoss c d p * log p ≤ 5 * (d : ℝ) * log (5 * (d : ℝ)) := by
  have hc := c.den_pos
  have hc' := Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) c.den
  have h1 : 1 ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have hpos : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hpow : p ^ (c.den.factorization p) ≤ c.den :=
    Nat.le_of_dvd c.den_pos (Nat.ordProj_dvd c.den p)
  have hlog : (c.den.factorization p : ℝ) * log p ≤ log (5 * (d : ℝ)) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity)
      (by exact_mod_cast (show p ^ (c.den.factorization p) ≤ 5 * d by omega))
  rw [denLoss, mul_assoc]
  exact mul_le_mul (by linarith only [h1]) hlog
    (mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg p)) (by positivity)

/-- The fixed denominator affects only small primes once d is at least
the square of the denominator, increasing the small-prime coefficient by five. -/
theorem LossBound.of_sub_denLoss {c : ℚ} {d p : ℕ} {C ℓ : ℝ}
    (h : LossBound C d p (ℓ - denLoss c d p)) (hd : c.den ^ 2 ≤ d) (hp : p.Prime) :
    LossBound (C + 5) d p ℓ := by
  refine ⟨fun hs => ?_, fun hm hpd => ?_, fun hb => ?_⟩
  · linarith only [h.1 hs, denLoss_log_le hd hp]
  · have he := h.2.1 hm hpd
    rwa [denLoss_zero hd hm, sub_zero] at he
  · have he := h.2.2 hb
    have hs : 5 * d < p^2 := lt_of_lt_of_le hb (Nat.le_self_pow (by decide) p)
    rwa [denLoss_zero hd hs, sub_zero] at he

theorem frequently_oddCost_le_of_sub_denLoss (D : ℕ → ℚ) (c : ℚ)
    (hl : ∃ C : ℝ, 0 < C ∧ ∀ᶠ (d : ℕ) in atTop, ∀ p ∈ oddPrimes (D d),
      LossBound C d p (-(padicValRat p (D d) : ℝ) - denLoss c d p)) :
    ∃ᶠ (d : ℕ) in atTop, oddCost (D d) ≤ 60.38 * (d : ℝ)^2 := by
  obtain ⟨C, hC, h⟩ := hl
  refine frequently_oddCost_le D ⟨C + 5, by positivity, ?_⟩
  filter_upwards [h, eventually_ge_atTop (c.den ^ 2)] with d hd hdc
  intro p hp
  exact (hd p hp).of_sub_denLoss hdc (odd_prime hp).1

#print axioms profileTerm_nonneg
#print axioms LossBound.weighted_le
#print axioms small_card
#print axioms small_sum_le
#print axioms profile_sum_le
#print axioms oddCost_le
#print axioms eventually_log_le_sqrt
#print axioms error_eventually_le
#print axioms eventually_oddCost_le
#print axioms frequently_oddCost_le
#print axioms denLoss_zero
#print axioms denLoss_log_le
#print axioms LossBound.of_sub_denLoss
#print axioms frequently_oddCost_le_of_sub_denLoss

end DyadicNine.OddSum
