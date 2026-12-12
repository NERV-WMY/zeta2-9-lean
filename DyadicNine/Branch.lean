module

public import Mathlib.NumberTheory.Padics.MahlerBasis
public import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The dyadic trivial branch at nine. The coefficients use the Bernoulli
convention B₁ = -1/2. We work with a continuous numerator on all of ℤ₂,
so evaluating the quotient needs only a check of its denominator.
-/

@[expose] public section

noncomputable section

open Filter Finset
open scoped Topology

namespace DyadicNine

/-- The value at the interpolation point 1-k. -/
def negValue (k : ℕ) : ℚ := -(1 - (2 : ℚ) ^ (k - 1)) * bernoulli k / k

/-- Even weights approaching -8 in the dyadic topology. -/
def weight (a : ℕ) : ℕ := 2 ^ (a + 4) - 8

theorem eight_le_weight (a : ℕ) : 8 ≤ weight a := by
  have hp : 0 < (2 : ℕ) ^ a := by positivity
  unfold weight
  rw [pow_add]
  omega

theorem weight_even (a : ℕ) : Even (weight a) := by
  rw [Nat.even_iff, weight, pow_add]
  omega

theorem tendsto_weight : Tendsto (fun a => (weight a : ℤ_[2])) atTop (𝓝 (-8)) := by
  have h₂ : ‖(2 : ℤ_[2])‖ < 1 := by
    rw [PadicInt.norm_def, show ((2 : ℤ_[2]) : ℚ_[2]) = 2 by norm_cast]
    simpa only [Nat.cast_ofNat] using (Padic.norm_p_lt_one (p := 2))
  have h := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h₂).comp (tendsto_add_atTop_nat 4)
  have h' := h.sub_const (8 : ℤ_[2])
  rw [zero_sub] at h'
  refine h'.congr' (Eventually.of_forall fun a => ?_)
  have ha : 8 ≤ (2 : ℕ) ^ (a + 4) := by
    have := eight_le_weight a
    unfold weight at this
    omega
  simp only [Function.comp_apply, weight, Nat.cast_sub ha, Nat.cast_pow, Nat.cast_ofNat]

theorem tendsto_interp_points :
    Tendsto (fun a => 1 - (weight a : ℤ_[2])) atTop (𝓝 9) := by
  have h := tendsto_weight.const_sub (1 : ℤ_[2])
  norm_num at h
  exact h

/-! ## The finite identity -/

private theorem bernoulli_half_rat (k : ℕ) :
    (Polynomial.bernoulli k).eval (2 : ℚ)⁻¹ = (2 / 2 ^ k - 1) * bernoulli k := by
  apply FaithfulSMul.algebraMap_injective ℚ ℝ
  rw [← Polynomial.eval_map_apply, map_inv₀, map_ofNat, map_mul, map_sub, map_div₀,
    map_pow, map_ofNat, map_one]
  exact bernoulliFun_eval_half k

/-- Bernoulli duplication with all coefficients in ℚ. -/
theorem bernoulli_duplication (k : ℕ) :
    ∑ i ∈ range (k + 1), (k.choose i : ℚ) * (2 ^ i * bernoulli i) =
      (2 - 2 ^ k) * bernoulli k := by
  calc
    _ = 2 ^ k * (Polynomial.bernoulli k).eval (2 : ℚ)⁻¹ := by
      rw [Polynomial.bernoulli, Polynomial.eval_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hle := Finset.mem_range_succ_iff.mp hi
      have hp : (2 : ℚ) ^ k * ((2 : ℚ) ^ (k - i))⁻¹ = 2 ^ i := by
        rw [← div_eq_mul_inv, div_eq_iff (by positivity), ← pow_add, Nat.add_sub_of_le hle]
      rw [Polynomial.eval_monomial, inv_pow, ← hp]
      ring
    _ = _ := by
      rw [bernoulli_half_rat]
      field_simp

/-! ## The Mahler expansion -/

private theorem norm_two_adic : ‖(2 : ℚ_[2])‖ = 1 / 2 := by
  simpa only [Nat.cast_ofNat, one_div] using (Padic.norm_p (p := 2))

theorem norm_bernoulli_even {k : ℕ} (hk : 2 ≤ k) (he : Even k) :
    ‖(bernoulli k : ℚ_[2])‖ = 2 := by
  obtain ⟨m, hm⟩ := he.two_dvd
  have hmpos : 0 < m := by omega
  rw [hm]
  have hv : Padic.valuation (bernoulli (2 * m) : ℚ_[2]) = -1 := by
    rw [Padic.valuation_ratCast]
    exact Bernoulli.padicValRat_bernoulli hmpos (by simp)
  have hne : (bernoulli (2 * m) : ℚ_[2]) ≠ 0 := by
    intro h
    rw [h, Padic.valuation_zero] at hv
    contradiction
  rw [Padic.norm_eq_zpow_neg_valuation hne, hv]
  norm_num

/-- The h-th Mahler coefficient of the numerator. -/
def dyadicCoeff (h : ℕ) : ℚ_[2] := 2 ^ h * bernoulli h

theorem tendsto_dyadicCoeff : Tendsto dyadicCoeff atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n * 2) atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)
    simpa using h.mul_const 2
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [dyadicCoeff, norm_mul, norm_pow, norm_two_adic]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  by_cases he : Even n
  · exact (norm_bernoulli_even hn he).le
  · rw [bernoulli_eq_zero_of_odd (Nat.not_even_iff_odd.mp he) hn, Rat.cast_zero, norm_zero]
    norm_num

local instance dyadicBoundedSMul : IsBoundedSMul ℤ_[2] ℚ_[2] :=
  .of_norm_smul_le fun r x => by
    rw [Algebra.smul_def, PadicInt.algebraMap_apply, norm_mul, PadicInt.norm_coe]

/-- The continuous extension of (2-2^k)B_k. -/
def dyadicMoments : C(ℤ_[2], ℚ_[2]) := PadicInt.mahlerSeries dyadicCoeff

theorem hasSum_dyadicMoments (x : ℤ_[2]) :
    HasSum (fun h => ((Ring.choose x h : ℤ_[2]) : ℚ_[2]) * dyadicCoeff h) (dyadicMoments x) := by
  have ht := ContinuousMap.hasSum_apply
    (PadicInt.hasSum_mahlerSeries (p := 2) tendsto_dyadicCoeff) x
  simpa only [PadicInt.mahlerTerm_apply, mahler_apply, Algebra.smul_def,
    PadicInt.algebraMap_apply, dyadicMoments] using ht

theorem dyadicMoments_nat (k : ℕ) :
    dyadicMoments k = (2 - (2 : ℚ_[2]) ^ k) * bernoulli k := by
  rw [dyadicMoments, PadicInt.mahlerSeries_apply_nat tendsto_dyadicCoeff (le_refl k)]
  simp only [nsmul_eq_mul, dyadicCoeff]
  exact_mod_cast bernoulli_duplication k

theorem norm_dyadicMoments_even {k : ℕ} (hk : 2 ≤ k) (he : Even k) :
    ‖dyadicMoments k‖ = 1 := by
  have heq : ‖(2 : ℚ_[2]) - 2 ^ k‖ = ‖(2 : ℚ_[2])‖ := by
    apply Padic.norm_eq_of_norm_sub_lt_right
    rw [sub_right_comm, sub_self, zero_sub, norm_neg, norm_pow, norm_two_adic]
    exact pow_lt_self_of_lt_one₀ (by norm_num) (by norm_num) hk
  rw [dyadicMoments_nat, norm_mul, heq, norm_two_adic, norm_bernoulli_even hk he]
  norm_num

theorem norm_dyadicMoments_neg_eight : ‖dyadicMoments (-8)‖ = 1 := by
  have ht := (dyadicMoments.continuous.continuousAt.tendsto.comp tendsto_weight).norm
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' (Eventually.of_forall ?_))
  intro a
  exact (norm_dyadicMoments_even (le_trans (by decide : 2 ≤ 8) (eight_le_weight a))
    (weight_even a)).symm

/-! ## The quotient and its specialization -/

/-- On the trivial branch we use this function at s ∈ 1+2ℤ₂ with s ≠ 1. -/
def trivialBranch (s : ℤ_[2]) : ℚ_[2] := dyadicMoments (1 - s) / (2 * ((s : ℚ_[2]) - 1))

theorem continuousAt_trivialBranch {s : ℤ_[2]} (hs : s ≠ 1) :
    ContinuousAt trivialBranch s := by
  have hcoe : Continuous (fun z : ℤ_[2] => (z : ℚ_[2])) :=
    PadicInt.isOpenEmbedding_coe.continuous
  exact (dyadicMoments.continuous.comp (continuous_const.sub continuous_id)).continuousAt.div
    (continuous_const.mul (hcoe.sub continuous_const)).continuousAt
    (mul_ne_zero (by norm_num) (sub_ne_zero.mpr fun h =>
      hs (PadicInt.coe_inj.mp (h.trans PadicInt.coe_one.symm))))

theorem trivialBranch_interpolates (k : ℕ) (hk : 2 ≤ k) :
    trivialBranch (1 - (k : ℤ_[2])) = (negValue k : ℚ_[2]) := by
  rw [trivialBranch, sub_sub_cancel, dyadicMoments_nat, PadicInt.coe_sub, PadicInt.coe_one,
    PadicInt.coe_natCast, negValue]
  push_cast
  have hp : (2 : ℚ_[2]) ^ k = 2 ^ (k - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
  rw [hp, show 2 * (1 - (k : ℚ_[2]) - 1) = -2 * (k : ℚ_[2]) by ring, div_mul_eq_div_div]
  ring

/-- The value of the dyadic trivial branch at s = 9. -/
def zetaTwoNine : ℚ_[2] := trivialBranch 9

theorem zetaTwoNine_eq_moment : zetaTwoNine = dyadicMoments (-8) / 16 := by
  unfold zetaTwoNine trivialBranch
  have h₉ : ((9 : ℤ_[2]) : ℚ_[2]) = 9 := by norm_cast
  rw [h₉]
  norm_num

theorem zetaTwoNine_eq_series :
    zetaTwoNine = (∑' h : ℕ, ((Ring.choose (-8 : ℤ_[2]) h : ℤ_[2]) : ℚ_[2]) *
      ((2 : ℚ_[2]) ^ h * bernoulli h)) / 16 := by
  rw [zetaTwoNine_eq_moment, ← (hasSum_dyadicMoments (-8)).tsum_eq]
  rfl

theorem tendsto_negValue_weight :
    Tendsto (fun a => (negValue (weight a) : ℚ_[2])) atTop (𝓝 zetaTwoNine) := by
  have ht := (continuousAt_trivialBranch (s := 9) (by norm_num)).tendsto.comp tendsto_interp_points
  refine ht.congr' (Eventually.of_forall fun a => ?_)
  exact trivialBranch_interpolates (weight a) ((by decide : 2 ≤ 8).trans (eight_le_weight a))

theorem tendsto_negValue_weight_div_two :
    Tendsto (fun a => (negValue (weight a) : ℚ_[2]) / 2) atTop (𝓝 (zetaTwoNine / 2)) :=
  tendsto_negValue_weight.div_const 2

theorem norm_zetaTwoNine_div_two : ‖zetaTwoNine / 2‖ = 32 := by
  rw [zetaTwoNine_eq_moment, norm_div, norm_div, norm_dyadicMoments_neg_eight,
    show (16 : ℚ_[2]) = 2 ^ 4 by norm_num, norm_pow, norm_two_adic]
  norm_num

theorem valuation_zetaTwoNine_div_two : Padic.valuation (zetaTwoNine / 2) = -5 := by
  have hne : zetaTwoNine / 2 ≠ 0 := by
    apply norm_pos_iff.mp
    rw [norm_zetaTwoNine_div_two]
    norm_num
  have h := Padic.norm_eq_zpow_neg_valuation hne
  rw [norm_zetaTwoNine_div_two, Nat.cast_ofNat] at h
  apply neg_injective
  apply (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective
  exact h.symm.trans (by norm_num : (32 : ℝ) = 2 ^ (-(-5 : ℤ)))

theorem eq_zetaTwoNine_of_interpolates_int (f : ℤ_[2] → ℚ_[2]) (hc : ContinuousAt f 9)
    (hi : ∀ k : ℕ, 2 ≤ k → Even k → f (1 - (k : ℤ_[2])) = (negValue k : ℚ_[2])) :
    f 9 = zetaTwoNine := by
  refine tendsto_nhds_unique (hc.tendsto.comp tendsto_interp_points)
    (tendsto_negValue_weight.congr' (Eventually.of_forall fun a => ?_))
  exact (hi _ ((by decide : 2 ≤ 8).trans (eight_le_weight a)) (weight_even a)).symm

theorem eq_zetaTwoNine_of_interpolates (f : ℚ_[2] → ℚ_[2]) (hc : ContinuousAt f 9)
    (hi : ∀ k : ℕ, 2 ≤ k → Even k → f (1 - (k : ℚ_[2])) = (negValue k : ℚ_[2])) :
    f 9 = zetaTwoNine := by
  have hcoe : Continuous (fun z : ℤ_[2] => (z : ℚ_[2])) :=
    PadicInt.isOpenEmbedding_coe.continuous
  have hp : Tendsto (fun a => 1 - (weight a : ℚ_[2])) atTop (𝓝 9) := by
    have h₉ : ((9 : ℤ_[2]) : ℚ_[2]) = 9 := by norm_cast
    simpa only [Function.comp_def, PadicInt.coe_sub, PadicInt.coe_one, PadicInt.coe_natCast,
      h₉] using (hcoe.tendsto 9).comp tendsto_interp_points
  refine tendsto_nhds_unique (hc.tendsto.comp hp)
    (tendsto_negValue_weight.congr' (Eventually.of_forall fun a => ?_))
  exact (hi _ ((by decide : 2 ≤ 8).trans (eight_le_weight a)) (weight_even a)).symm

#print axioms negValue
#print axioms weight
#print axioms eight_le_weight
#print axioms weight_even
#print axioms tendsto_weight
#print axioms tendsto_interp_points
#print axioms bernoulli_half_rat
#print axioms bernoulli_duplication
#print axioms norm_two_adic
#print axioms norm_bernoulli_even
#print axioms dyadicCoeff
#print axioms tendsto_dyadicCoeff
#print axioms dyadicBoundedSMul
#print axioms dyadicMoments
#print axioms hasSum_dyadicMoments
#print axioms dyadicMoments_nat
#print axioms norm_dyadicMoments_even
#print axioms norm_dyadicMoments_neg_eight
#print axioms trivialBranch
#print axioms continuousAt_trivialBranch
#print axioms trivialBranch_interpolates
#print axioms zetaTwoNine
#print axioms zetaTwoNine_eq_moment
#print axioms zetaTwoNine_eq_series
#print axioms tendsto_negValue_weight
#print axioms tendsto_negValue_weight_div_two
#print axioms norm_zetaTwoNine_div_two
#print axioms valuation_zetaTwoNine_div_two
#print axioms eq_zetaTwoNine_of_interpolates_int
#print axioms eq_zetaTwoNine_of_interpolates

end DyadicNine
