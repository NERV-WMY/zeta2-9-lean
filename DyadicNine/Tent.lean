module

public import DyadicNine.Mertens
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted prime sums for affine tents

The primitive at degree d is a positive part squared, divided by twice
the prime. Consecutive differences approximate the required weight.
The error after the Chebyshev bound telescopes once more.
-/

@[expose] public noncomputable section

namespace DyadicNine.Tent

open Finset Real

def primeSum (F : ℝ → ℝ) (d : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range (5 * d + 1)).filter Nat.Prime, Real.log p * F ((p : ℝ) / d)

def weighted (F : ℝ → ℝ) (N : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 N, primeSum F d / (d : ℝ)^2

def logSum (d : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ p ∈ Nat.primesLE (5 * d), log p * f p

def primitive (a d p : ℝ) : ℝ := max (a - p / d) 0 ^ 2 / (2 * p)

theorem logSum_sub (d : ℕ) (f g : ℝ → ℝ) :
    logSum d f - logSum d g = logSum d (fun p => f p - g p) := by
  simp only [logSum, mul_sub, sum_sub_distrib]

theorem primeSum_div_sq (d : ℕ) (F : ℝ → ℝ) :
    primeSum F d / (d : ℝ)^2 = logSum d (fun p => F (p / d) / (d : ℝ)^2) := by
  simp only [primeSum, logSum, Nat.primesLE_eq_filter_range, sum_div, mul_div_assoc]

theorem logSum_bound (d : ℕ) (f : ℝ → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hf : ∀ p ∈ Nat.primesLE (5 * d), |f p| ≤ b) :
    |logSum d f| ≤ 15 * (d : ℝ) * b := by
  have hθ : (∑ p ∈ Nat.primesLE (5 * d), log p) ≤ 15 * (d : ℝ) := by
    have h := Mertens.sum_log_primes_le (5 * d)
    rw [← Nat.primesLE_eq_filter_range, Nat.cast_mul, Nat.cast_ofNat] at h
    linarith only [h]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hθ hb)
  rw [sum_mul]
  refine sum_le_sum fun p hp => ?_
  rw [abs_mul, abs_of_nonneg (log_natCast_nonneg p)]
  exact mul_le_mul_of_nonneg_left (hf p hp) (log_natCast_nonneg p)

/-- The three cases cover a step outside, across or inside the support. -/
theorem positive_square_diff (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    2 * max x 0 * t - t^2 ≤ max x 0 ^ 2 - max (x - t) 0 ^ 2 ∧
    max x 0 ^ 2 - max (x - t) 0 ^ 2 ≤ 2 * max x 0 * t := by
  rcases le_total x 0 with hx | hx
  · rw [max_eq_right hx, max_eq_right (by linarith : x - t ≤ 0)]
    constructor <;> nlinarith
  rw [max_eq_left hx]
  rcases le_total x t with h | h
  · rw [max_eq_right (sub_nonpos.mpr h)]
    constructor
    · nlinarith [sq_nonneg (x - t)]
    · nlinarith [mul_nonneg hx (sub_nonneg.mpr h)]
  rw [max_eq_left (sub_nonneg.mpr h)]
  constructor <;> nlinarith

theorem step_error {a d p : ℝ} (ha : a ≤ 5) (hd : 1 ≤ d)
    (hp : 0 < p) (hpd : p ≤ 5 * (d + 1)) :
    |max (a - p / (d + 1)) 0 / (d + 1)^2 -
      (primitive a (d + 1) p - primitive a d p)| ≤ 5 / (d * (d + 1)^2) := by
  have hd₀ : 0 < d := by linarith
  have he : a - p / d = a - p / (d + 1) - p / (d * (d + 1)) := by
    field_simp
    ring
  let x := a - p / (d + 1)
  let u := max x 0
  have hu : 0 ≤ u := le_max_right _ _
  have hub : u ≤ 5 := max_le ((sub_le_self a (by positivity)).trans ha) (by norm_num)
  have hp' : p ≤ 10 * d := by linarith
  obtain ⟨hl, hh⟩ := positive_square_diff x (t := p / (d * (d + 1))) (by positivity)
  unfold primitive
  rw [← sub_div, he, abs_le]
  change -_ ≤ u / _ - (u^2 - max (x - p / (d * (d + 1))) 0 ^ 2) / (2 * p) ∧
      u / _ - (u^2 - max (x - p / (d * (d + 1))) 0 ^ 2) / (2 * p) ≤ _
  constructor
  · rw [le_sub_comm, sub_neg_eq_add, div_le_iff₀ (by positivity)]
    refine hh.trans ?_
    change 2 * u * _ ≤ _
    field_simp
    linarith only [hub, mul_le_mul_of_nonneg_right hub hp.le]
  · rw [sub_le_comm, le_div_iff₀ (by positivity)]
    refine le_trans ?_ hl
    change _ ≤ 2 * u * _ - _
    field_simp
    linarith only [hp', mul_le_mul_of_nonneg_right hp' hp.le, mul_nonneg hu hd₀.le,
      mul_nonneg (mul_nonneg hu hp.le) hd₀.le]

theorem first_error {a p : ℝ} (ha : a ≤ 5) (hp : 2 ≤ p) :
    |max (a - p / 1) 0 / 1^2 - primitive a 1 p| ≤ 5 := by
  have hp₀ : 0 < p := by linarith
  have h : max (a - p / 1) 0 ≤ 5 := max_le (by simpa using (show a - p ≤ 5 by linarith))
    (by norm_num)
  have h₀ : 0 ≤ max (a - p / 1) 0 := le_max_right _ _
  have hu : max (a - p / 1) 0 ≤ 4 * p := by linarith
  have hq : primitive a 1 p ≤ 2 * max (a - p / 1) 0 := by
    rw [primitive, div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hu h₀]
  have hn : 0 ≤ primitive a 1 p := by unfold primitive; positivity
  rw [one_pow, div_one, abs_le]
  constructor <;> linarith only [hq, hn, h]

/-- The primes newly included in the next cutoff make zero contribution
to the previous primitive. -/
theorem extend_primitive {a : ℝ} (ha : a ≤ 5) (d : ℕ) (hd : 1 ≤ d) :
    logSum d (primitive a d) = logSum (d + 1) (primitive a d) := by
  refine sum_subset (Nat.primesLE_mono (Nat.mul_le_mul_left 5 (Nat.le_succ d))) ?_
  intro p hp hprev
  have hlt : 5 * d < p := lt_of_not_ge fun h =>
    hprev (Nat.mem_primesLE.mpr ⟨h, Nat.prime_of_mem_primesLE hp⟩)
  have hd₀ : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d from hd)
  have hpa : a ≤ (p : ℝ) / d :=
    ha.trans ((le_div_iff₀ hd₀).mpr (by exact_mod_cast hlt.le))
  rw [primitive, max_eq_right (sub_nonpos.mpr hpa)]
  simp

theorem prime_step_error {a : ℝ} (ha : a ≤ 5) (d : ℕ) (hd : 1 ≤ d) :
    |primeSum (fun z => max (a - z) 0) (d + 1) / ((d + 1 : ℕ) : ℝ)^2 -
      (logSum (d + 1) (primitive a (d + 1 : ℕ)) - logSum d (primitive a d))| ≤
      75 / (d : ℝ) - 75 / ((d + 1 : ℕ) : ℝ) := by
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hd₀ : 0 < (d : ℝ) := by linarith
  rw [primeSum_div_sq, extend_primitive ha d hd, logSum_sub, logSum_sub, Nat.cast_succ]
  refine (logSum_bound (d + 1) _ (b := 5 / (d * ((d : ℝ) + 1)^2)) (by positivity) ?_).trans ?_
  · intro p hp
    have hp₀ : 0 < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).pos
    have hpd : (p : ℝ) ≤ 5 * ((d : ℝ) + 1) := by exact_mod_cast Nat.le_of_mem_primesLE hp
    exact step_error ha hd' hp₀ hpd
  · rw [Nat.cast_succ]
    field_simp
    nlinarith

theorem weighted_sub_primitive {a : ℝ} (ha : a ≤ 5) (N : ℕ) (hN : 1 ≤ N) :
    |weighted (fun z => max (a - z) 0) N - logSum N (primitive a N)| ≤ 150 - 75 / (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base =>
    rw [weighted, Icc_self, sum_singleton, primeSum_div_sq, logSum_sub, Nat.cast_one]
    refine (logSum_bound 1 _ (b := 5) (by norm_num) ?_).trans (by norm_num)
    intro p hp
    exact first_error ha (by exact_mod_cast Nat.two_le_of_mem_primesLE hp)
  | succ d hd ih =>
    let F := fun z => max (a - z) 0
    have hw : weighted F (d + 1) = weighted F d + primeSum F (d + 1) / ((d + 1 : ℕ) : ℝ)^2 := by
      rw [weighted, weighted, sum_Icc_succ_top (by omega : 1 ≤ d + 1)]
    have hid : weighted F (d + 1) - logSum (d + 1) (primitive a (d + 1 : ℕ)) =
        (weighted F d - logSum d (primitive a d)) +
        (primeSum F (d + 1) / ((d + 1 : ℕ) : ℝ)^2 -
          (logSum (d + 1) (primitive a (d + 1 : ℕ)) - logSum d (primitive a d))) := by
      rw [hw]
      ring
    rw [hid]
    refine (abs_add_le _ _).trans ((add_le_add ih (prime_step_error ha d hd)).trans ?_)
    linarith

theorem endpoint_error {a d p : ℝ} (ha₀ : 0 ≤ a) (ha : a ≤ 5)
    (hd : 0 < d) (hp : 0 < p) :
    |primitive a d p - a^2 / 2 / p| ≤ 5 / d := by
  let u := max (a - p / d) 0
  have hu : 0 ≤ u := le_max_right _ _
  have hua : u ≤ a := max_le (sub_le_self _ (by positivity)) ha₀
  have hdiff : a - u ≤ p / d := sub_le_comm.mp (le_max_left _ _)
  have hsum : a + u ≤ 10 := by linarith
  have hsq : a^2 - u^2 ≤ (p / d) * 10 := by
    nlinarith only [mul_le_mul hdiff hsum (by positivity) (by positivity)]
  have hpos : 0 ≤ a^2 - u^2 := by nlinarith [sq_nonneg (a - u)]
  rw [abs_sub_comm, primitive, div_div]
  change |a^2 / (2 * p) - u^2 / (2 * p)| ≤ _
  rw [← sub_div, abs_of_nonneg (div_nonneg hpos (by positivity)), div_le_iff₀ (by positivity)]
  exact le_of_le_of_eq hsq (by ring)

theorem primitive_main_error {a : ℝ} (ha₀ : 0 ≤ a) (ha : a ≤ 5)
    (N : ℕ) (hN : 1 ≤ N) :
    |logSum N (primitive a N) - logSum N (fun p => a^2 / 2 / p)| ≤ 75 := by
  have hd : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N from hN)
  rw [logSum_sub]
  refine (logSum_bound N _ (b := 5 / (N : ℝ)) (by positivity) ?_).trans ?_
  · intro p hp
    exact endpoint_error ha₀ ha hd (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).pos)
  · field_simp
    norm_num

theorem main_log_error {a : ℝ} (ha₀ : 0 ≤ a) (ha : a ≤ 5)
    (N : ℕ) (hN : 1 ≤ N) :
    |logSum N (fun p => a^2 / 2 / p) - a^2 / 2 * log N| ≤ 100 := by
  have he : logSum N (fun p => a^2 / 2 / p) =
      a^2 / 2 * ∑ p ∈ Nat.primesLE (5 * N), log p / p := by
    rw [logSum, mul_sum]
    exact sum_congr rfl fun p _ => by ring
  have hl : |(∑ p ∈ Nat.primesLE (5 * N), log p / p) - log N| ≤ 8 := by
    have hm := Mertens.prime_sum_error (5 * N) (by omega)
    have hN₀ : (N : ℝ) ≠ 0 := by positivity
    rw [← Nat.primesLE_eq_filter_range, Nat.cast_mul, Nat.cast_ofNat,
      log_mul (by norm_num) hN₀, abs_le] at hm
    have hlog : 0 ≤ log 5 := log_nonneg (by norm_num)
    have hlog' := log_le_sub_one_of_pos (show (0 : ℝ) < 5 by norm_num)
    rw [abs_le]
    constructor <;> linarith only [hlog, hlog', hm.1, hm.2]
  rw [he, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ a^2 / 2)]
  have hs : a^2 / 2 ≤ 25 / 2 := by nlinarith
  exact (mul_le_mul hs hl (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem weighted_tent_error {a : ℝ} (ha₀ : 0 ≤ a) (ha : a ≤ 5)
    (N : ℕ) (hN : 1 ≤ N) :
    |weighted (fun z => max (a - z) 0) N - a^2 / 2 * log N| ≤ 325 := by
  have h₁ := weighted_sub_primitive ha N hN
  have h₂ := primitive_main_error ha₀ ha N hN
  have h₃ := main_log_error ha₀ ha N hN
  rw [abs_le] at h₁ h₂ h₃ ⊢
  have h₄ : 0 ≤ 75 / (N : ℝ) := by positivity
  constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2, h₄]

theorem weighted_tent {a : ℝ} (ha₀ : 0 ≤ a) (ha : a ≤ 5) :
    ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
      |(∑ d ∈ Finset.Icc 1 N, primeSum (fun z => max (a - z) 0) d / (d : ℝ)^2) -
        (a^2 / 2) * Real.log N| ≤ C :=
  ⟨325, weighted_tent_error ha₀ ha⟩

/-! Finite signed combinations of tents. The degree sum only samples
the interval from zero to five, so congruence there suffices. -/

theorem weighted_congr {F G : ℝ → ℝ} (h : ∀ z, 0 ≤ z → z ≤ 5 → F z = G z) (N : ℕ) :
    weighted F N = weighted G N := by
  refine sum_congr rfl fun d hd => ?_
  have hd₀ : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d from (mem_Icc.mp hd).1)
  rw [primeSum, primeSum]
  congr 1
  refine sum_congr rfl fun p hp => ?_
  have HP : p ∈ Nat.primesLE (5 * d) := hp
  have hpd : (p : ℝ) / d ≤ 5 := (div_le_iff₀ hd₀).mpr (by exact_mod_cast Nat.le_of_mem_primesLE HP)
  rw [h _ (by positivity) hpd]

theorem primeSum_linear {ι : Type*} (s : Finset ι) (c : ι → ℝ) (F : ι → ℝ → ℝ) (d : ℕ) :
    primeSum (fun z => ∑ i ∈ s, c i * F i z) d = ∑ i ∈ s, c i * primeSum (F i) d := by
  simp only [primeSum, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun p _ => by ring

theorem weighted_linear {ι : Type*} (s : Finset ι) (c : ι → ℝ) (F : ι → ℝ → ℝ) (N : ℕ) :
    weighted (fun z => ∑ i ∈ s, c i * F i z) N = ∑ i ∈ s, c i * weighted (F i) N := by
  simp only [weighted, primeSum_linear s c F, sum_div, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun d _ => by ring

theorem weighted_linear_combination {ι : Type*} (s : Finset ι) (c a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 5) (N : ℕ) (hN : 1 ≤ N) :
    |weighted (fun z => ∑ i ∈ s, c i * max (a i - z) 0) N -
      (∑ i ∈ s, c i * (a i ^ 2 / 2)) * log N| ≤ 325 * ∑ i ∈ s, |c i| := by
  rw [weighted_linear s c (fun i z => max (a i - z) 0), sum_mul, ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i hi => ?_)
  rw [mul_assoc (c i), ← mul_sub, abs_mul, mul_comm 325]
  exact mul_le_mul_of_nonneg_left (weighted_tent_error (ha i hi).1 (ha i hi).2 N hN) (abs_nonneg _)

/-- The coefficient of log N, with uniformly bounded remainder. -/
def HasAverage (F : ℝ → ℝ) (A : ℝ) : Prop :=
  ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → |weighted F N - A * log N| ≤ C

theorem hasAverage_tent {a : ℝ} (ha₀ : 0 ≤ a) (ha : a ≤ 5) :
    HasAverage (fun z => max (a - z) 0) (a^2 / 2) :=
  weighted_tent ha₀ ha

theorem hasAverage_combination {ι : Type*} (s : Finset ι) (c a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 5) :
    HasAverage (fun z => ∑ i ∈ s, c i * max (a i - z) 0) (∑ i ∈ s, c i * (a i ^ 2 / 2)) :=
  ⟨325 * ∑ i ∈ s, |c i|, weighted_linear_combination s c a ha⟩

variable {F G : ℝ → ℝ} {A B : ℝ}

theorem HasAverage.congr (hf : HasAverage F A) (h : ∀ z, 0 ≤ z → z ≤ 5 → F z = G z)
    (hAB : A = B) : HasAverage G B := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨C, fun N hN => ?_⟩
  rw [← weighted_congr h N, ← hAB]
  exact hC N hN

theorem HasAverage.add (hf : HasAverage F A) (hg : HasAverage G B) :
    HasAverage (fun z => F z + G z) (A + B) := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  refine ⟨C + D, fun N hN => ?_⟩
  have he : weighted (fun z => F z + G z) N = weighted F N + weighted G N := by
    simp only [weighted, primeSum, mul_add, sum_add_distrib, add_div]
  rw [he, add_mul, add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add (hC N hN) (hD N hN))

theorem HasAverage.const_mul (hf : HasAverage F A) (c : ℝ) :
    HasAverage (fun z => c * F z) (c * A) := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨|c| * C, fun N hN => ?_⟩
  have he : weighted (fun z => c * F z) N = c * weighted F N := by
    simp only [weighted, primeSum, mul_sum, sum_div]
    exact sum_congr rfl fun d _ => sum_congr rfl fun p _ => by ring
  rw [he, mul_assoc, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (hC N hN) (abs_nonneg _)

theorem HasAverage.sub (hf : HasAverage F A) (hg : HasAverage G B) :
    HasAverage (fun z => F z - G z) (A - B) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hf.add (hg.const_mul (-1))

theorem hasAverage_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (k : ι → ℝ)
    (h : ∀ i ∈ s, HasAverage (f i) (k i)) :
    HasAverage (fun z => ∑ i ∈ s, f i z) (∑ i ∈ s, k i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, fun N _ => ?_⟩
    simp [weighted, primeSum]
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

#print axioms logSum_sub
#print axioms primeSum_div_sq
#print axioms logSum_bound
#print axioms positive_square_diff
#print axioms step_error
#print axioms first_error
#print axioms extend_primitive
#print axioms prime_step_error
#print axioms weighted_sub_primitive

#print axioms endpoint_error
#print axioms primitive_main_error
#print axioms main_log_error
#print axioms weighted_tent_error
#print axioms weighted_tent

#print axioms weighted_congr
#print axioms primeSum_linear
#print axioms weighted_linear
#print axioms weighted_linear_combination
#print axioms hasAverage_tent
#print axioms hasAverage_combination
#print axioms HasAverage.congr
#print axioms HasAverage.add
#print axioms HasAverage.const_mul
#print axioms HasAverage.sub
#print axioms hasAverage_sum

end DyadicNine.Tent
