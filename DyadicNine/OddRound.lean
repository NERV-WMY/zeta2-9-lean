module

public import DyadicNine.OddSum
public import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From the finite signed grade bound to the odd-prime profile

Only the rank dimensions, the two endpoint counts, and the overlap count
use positive parts. The minimum in each grade and its three arguments
are signed integers.
-/

@[expose] public noncomputable section

namespace DyadicNine.OddRound

open Finset DyadicNine.OddProfile

def weight : ℕ → ℕ
  | 0 => 22
  | 1 => 19
  | 2 => 16
  | 3 => 13
  | 4 => 11
  | 5 => 9
  | 6 => 8
  | 7 => 6
  | 8 => 2
  | _ => 0

def window (q d : ℕ) : ℕ := q * d / 20 + 13
def l₀ (d : ℕ) : ℕ := window 90 d
def l₁ (d : ℕ) : ℕ := window 44 d
def H (d n : ℕ) : ℕ := window (weight n) d
def threshold (d : ℕ) : ℕ := max (l₀ d - 1) (2 * l₁ d - 3)

def kept (r : ℕ → ℕ) (j : ℕ) : ℕ := ∑ n ∈ range j, r n

/-- The retained row counts r may omit at most 107 rows in total. -/
def Retained (d : ℕ) (r : ℕ → ℕ) : Prop :=
  (∀ n < 9, r n ≤ H d n) ∧ (∑ n ∈ range 9, (H d n - r n)) ≤ 107

def PrefixBound (d : ℕ) (r : ℕ → ℕ) : Prop :=
  ∀ j ≤ 9, (∑ n ∈ range j, H d n) ≤ kept r j + 107

def Rfin (d : ℕ) (r : ℕ → ℕ) : ℤ := 9 * (d : ℤ) - kept r 9
def v (d p : ℕ) : ℤ := (l₀ d : ℤ) - p
def v₂ (d p : ℕ) : ℤ := (l₁ d : ℤ) - ((p + 1) / 2 : ℕ)
def base (d j : ℕ) : ℤ := H d (j - 1)

def Bfin (d p j : ℕ) : ℤ := max (v d p - base d j) 0 + max (v₂ d p - base d j) 0

def Dfin (d p j : ℕ) : ℤ :=
  if j = 1 then 0 else
    max (min (min (↑(H d (j - 2))) (base d j + p)) (min (v d p) (v₂ d p)) - base d j) 0

def rankInt (d p n : ℕ) : ℤ :=
  (d : ℤ) + 8 - n + (8 - 2 * (n : ℤ)) * ((p / 12 : ℕ) : ℤ)

def Sfin (d p j : ℕ) : ℤ := ∑ n ∈ range j, max (rankInt d p n) 0

def Afin (d p : ℕ) (r : ℕ → ℕ) (j : ℕ) : ℤ :=
  min (Rfin d r) (min (Sfin d p j - kept r j) (Bfin d p j - Dfin d p j))

def F4 (d p : ℕ) (r : ℕ → ℕ) : ℤ := ∑ j ∈ Icc 1 9, Afin d p r j

theorem weight_eq (n : ℕ) : (weight n : ℝ) / 20 = u n := by
  by_cases hn : n ≤ 8
  · interval_cases n <;> norm_num [weight, u]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 9 := ⟨n - 9, by omega⟩
  simp [weight, u]

theorem window_eq_floor (q d : ℕ) : window q d = ⌊(q : ℝ) / 20 * d⌋₊ + 13 := by
  have he : (q : ℝ) / 20 * d = (↑(q * d) : ℝ) / (↑(20 : ℕ) : ℝ) := by
    push_cast
    ring
  rw [window, he, Nat.floor_div_eq_div]

theorem H_eq_floor (d n : ℕ) : H d n = ⌊u n * d⌋₊ + 13 := by
  rw [H, window_eq_floor, weight_eq]

theorem threshold_le {d : ℕ} (hd : 39 ≤ d) : threshold d ≤ 5 * d := by
  unfold threshold l₀ l₁ window
  omega

theorem window_bounds (q d : ℕ) :
    (d : ℝ) * (q / 20 : ℝ) + 12 < window q d ∧
      (window q d : ℝ) ≤ d * (q / 20 : ℝ) + 13 := by
  rw [window_eq_floor]
  push_cast
  have ht := Nat.lt_floor_add_one ((q : ℝ) / 20 * d)
  have hl := Nat.floor_le (show 0 ≤ (q : ℝ) / 20 * d by positivity)
  constructor <;> linarith only [ht, hl]

theorem H_bounds (d n : ℕ) :
    (d : ℝ) * u n + 12 < H d n ∧ (H d n : ℝ) ≤ d * u n + 13 := by
  simpa only [H, weight_eq] using window_bounds (weight n) d

theorem Retained.prefixBound {d : ℕ} {r : ℕ → ℕ} (hr : Retained d r) :
    PrefixBound d r := by
  intro j hj
  have he : (∑ n ∈ range j, H d n) =
      kept r j + ∑ n ∈ range j, (H d n - r n) := by
    rw [kept, ← sum_add_distrib]
    exact sum_congr rfl fun n hn => (Nat.add_sub_of_le (hr.1 n
      ((mem_range.mp hn).trans_le hj))).symm
  rw [he]
  exact Nat.add_le_add_left ((sum_le_sum_of_subset_of_nonneg (range_mono hj)
    (fun _ _ _ => Nat.zero_le _)).trans hr.2) _

theorem kept_lower {d j : ℕ} {r : ℕ → ℕ} (hr : PrefixBound d r) (hj : j ≤ 9) :
    (d : ℝ) * w j + 12 * (j : ℝ) - 107 ≤ kept r j := by
  have he : (∑ n ∈ range j, (H d n : ℝ)) ≤ (kept r j : ℝ) + 107 := by
    exact_mod_cast hr j hj
  have hl := sum_le_sum (s := range j) (fun n _ => (H_bounds d n).1.le)
  rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at hl
  unfold w
  linarith only [hl, he]

theorem Rfin_le {d : ℕ} {r : ℕ → ℕ} (hr : PrefixBound d r) :
    (Rfin d r : ℝ) ≤ d * R - 1 := by
  have h9 := kept_lower hr (j := 9) le_rfl
  have hw : w 9 = 53 / 10 := by norm_num [w, sum_range_succ, u]
  rw [hw] at h9
  unfold Rfin R
  push_cast
  norm_num at h9
  linarith only [h9]

theorem pospart_le {x y e : ℝ} (he : 0 ≤ e) (hxy : x ≤ y + e) :
    max x 0 ≤ max y 0 + e :=
  max_le (hxy.trans (add_le_add_left (le_max_left _ _) _))
    (add_nonneg (le_max_right _ _) he)

theorem rankInt_le {d n : ℕ} (hd : 0 < d) (p : ℕ) (hn : n < 9) :
    (rankInt d p n : ℝ) ≤ d * rankLine n ((p : ℝ) / d) + 8 := by
  have hn' : (n : ℝ) ≤ 8 := by exact_mod_cast (show n ≤ 8 by omega)
  have h₁ : 12 * ((p / 12 : ℕ) : ℝ) ≤ p := by
    exact_mod_cast (show 12 * (p / 12) ≤ p by omega)
  have h₂ : (p : ℝ) < 12 * (((p / 12 : ℕ) : ℝ) + 1) := by
    exact_mod_cast (show p < 12 * (p / 12 + 1) by omega)
  let t := (p : ℝ) / 12 - ((p / 12 : ℕ) : ℝ)
  have ht : 0 ≤ t := by unfold t; linarith only [h₁]
  have ht' : t ≤ 1 := by unfold t; linarith only [h₂]
  have he : (2 * (n : ℝ) - 8) * t ≤ n :=
    calc
      _ ≤ (n : ℝ) * t := mul_le_mul_of_nonneg_right (by linarith only [hn']) ht
      _ ≤ n := mul_le_of_le_one_right (Nat.cast_nonneg n) ht'
  have hscaled : (d : ℝ) * rankLine n ((p : ℝ) / d) =
      d + (8 - 2 * (n : ℝ)) * p / 12 := by
    unfold rankLine
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    field_simp
  unfold rankInt
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
  unfold t at he
  linarith only [hscaled, he]

theorem Sfin_le {d j : ℕ} (hd : 0 < d) (p : ℕ) (hj : j ≤ 9) :
    (Sfin d p j : ℝ) ≤ d * S j ((p : ℝ) / d) + 8 * (j : ℝ) := by
  have he : ∀ n ∈ range j, (↑(max (rankInt d p n) 0) : ℝ) ≤
      d * max (rankLine n ((p : ℝ) / d)) 0 + 8 := by
    intro n hn
    rw [Int.cast_max, Int.cast_zero, mul_max_of_nonneg _ _ (Nat.cast_nonneg d), mul_zero]
    exact pospart_le (by norm_num) (rankInt_le hd p ((mem_range.mp hn).trans_le hj))
  unfold Sfin S
  rw [Int.cast_sum]
  have hs := sum_le_sum he
  rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at hs
  linarith only [hs]

theorem grade_rank_le {d j : ℕ} {r : ℕ → ℕ} (hd : 0 < d) (p : ℕ)
    (hr : PrefixBound d r) (hj : j ≤ 9) :
    (↑(Sfin d p j - kept r j) : ℝ) ≤
      d * (S j ((p : ℝ) / d) - w j) + (107 - 4 * (j : ℝ)) := by
  rw [Int.cast_sub, Int.cast_natCast]
  linarith only [Sfin_le hd p hj, kept_lower hr hj]

theorem v_bounds {d : ℕ} (hd : 0 < d) (p : ℕ) :
    (d : ℝ) * (L - (p : ℝ) / d) + 12 < v d p ∧
      (v d p : ℝ) ≤ d * (L - (p : ℝ) / d) + 13 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hl : (d : ℝ) * L + 12 < l₀ d ∧ (l₀ d : ℝ) ≤ d * L + 13 := by
    simpa only [l₀, L, Nat.cast_ofNat] using window_bounds 90 d
  unfold v
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  constructor <;> linarith only [hl.1, hl.2, mul_div_cancel₀ (p : ℝ) hd'.ne']

theorem v₂_bounds {d p : ℕ} (hd : 0 < d) (hp : Odd p) :
    (d : ℝ) * (M - (p : ℝ) / d / 2) + 23 / 2 < v₂ d p ∧
      (v₂ d p : ℝ) ≤ d * (M - (p : ℝ) / d / 2) + 25 / 2 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hl : (d : ℝ) * M + 12 < l₁ d ∧ (l₁ d : ℝ) ≤ d * M + 13 := by
    simpa only [l₁, M, Nat.cast_ofNat] using window_bounds 44 d
  obtain ⟨k, hk⟩ := hp
  have he : 2 * (((p + 1) / 2 : ℕ) : ℝ) = p + 1 := by
    exact_mod_cast (show 2 * ((p + 1) / 2) = p + 1 by omega)
  unfold v₂
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  constructor <;> linarith only [hl.1, hl.2, he, mul_div_cancel₀ (p : ℝ) hd'.ne']

theorem base_bounds (d j : ℕ) :
    (d : ℝ) * h j + 12 < base d j ∧ (base d j : ℝ) ≤ d * h j + 13 := by
  simpa only [base, h, Int.cast_natCast] using H_bounds d (j - 1)

theorem Bfin_le {d p : ℕ} (hd : 0 < d) (hp : Odd p) (j : ℕ) :
    (Bfin d p j : ℝ) ≤ d * B j ((p : ℝ) / d) + 3 / 2 := by
  have h₁ := pospart_le (show (0 : ℝ) ≤ 1 by norm_num)
    (show (v d p : ℝ) - base d j ≤ d * (L - (p : ℝ) / d - h j) + 1 by
      linarith only [(v_bounds hd p).2, (base_bounds d j).1])
  have h₂ := pospart_le (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (v₂ d p : ℝ) - base d j ≤ d * (M - (p : ℝ) / d / 2 - h j) + 1 / 2 by
      linarith only [(v₂_bounds hd hp).2, (base_bounds d j).1])
  simp only [Bfin, B, Int.cast_add, Int.cast_max, Int.cast_sub, Int.cast_zero, mul_add,
    mul_max_of_nonneg _ _ (Nat.cast_nonneg d), mul_zero]
  linarith only [h₁, h₂]

theorem min_lower {x y X Y e : ℝ} (hx : x + e ≤ X) (hy : y + e ≤ Y) :
    min x y + e ≤ min X Y :=
  le_min ((add_le_add_left (min_le_left _ _) e).trans hx)
    ((add_le_add_left (min_le_right _ _) e).trans hy)

theorem Dfin_lower {d p : ℕ} (hd : 0 < d) (hp : Odd p) (j : ℕ) :
    (d : ℝ) * D j ((p : ℝ) / d) ≤ (Dfin d p j : ℝ) + 3 / 2 := by
  by_cases hj : j = 1
  · norm_num [D, Dfin, hj]
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hx : (d : ℝ) * hPrev j + 23 / 2 ≤ H d (j - 2) := by
    unfold hPrev
    linarith only [(H_bounds d (j - 2)).1]
  have hy : (d : ℝ) * (h j + (p : ℝ) / d) + 23 / 2 ≤ (base d j : ℝ) + p := by
    linarith only [(base_bounds d j).1, mul_div_cancel₀ (p : ℝ) hd'.ne']
  have hv : (d : ℝ) * (L - (p : ℝ) / d) + 23 / 2 ≤ v d p := by
    linarith only [(v_bounds hd p).1]
  have he := min_lower (min_lower hx hy) (min_lower hv (v₂_bounds hd hp).1.le)
  unfold D Dfin
  rw [ite_eq_right hj, ite_eq_right hj, mul_max_of_nonneg _ _ (Nat.cast_nonneg d), mul_zero,
    Int.cast_max, Int.cast_zero]
  apply pospart_le (by norm_num)
  rw [mul_sub]
  simp only [Int.cast_sub, Int.cast_min, Int.cast_natCast, Int.cast_add,
    mul_min_of_nonneg _ _ (Nat.cast_nonneg d)]
  linarith only [he, (base_bounds d j).2]

theorem grade_endpoints_le {d p : ℕ} (hd : 0 < d) (hp : Odd p) (j : ℕ) :
    (↑(Bfin d p j - Dfin d p j) : ℝ) ≤
      d * (B j ((p : ℝ) / d) - D j ((p : ℝ) / d)) + 3 := by
  rw [Int.cast_sub]
  linarith only [Bfin_le hd hp j, Dfin_lower hd hp j]

theorem min_upper {x y X Y e : ℝ} (hx : x ≤ X + e) (hy : y ≤ Y + e) :
    min x y ≤ min X Y + e := by
  rcases le_total X Y with hxy | hyx
  · rw [min_eq_left hxy]
    exact (min_le_left x y).trans hx
  · rw [min_eq_right hyx]
    exact (min_le_right x y).trans hy

theorem Afin_le {d p j : ℕ} {r : ℕ → ℕ} (hd : 0 < d) (hp : Odd p)
    (hr : PrefixBound d r) (hj : j ≤ 9) :
    (Afin d p r j : ℝ) ≤ d * A j ((p : ℝ) / d) + (107 - 4 * (j : ℝ)) := by
  have hj' : (j : ℝ) ≤ 9 := by exact_mod_cast hj
  simp only [Afin, A, Int.cast_min, mul_min_of_nonneg _ _ (Nat.cast_nonneg d)]
  apply min_upper
  · linarith only [Rfin_le hr, hj']
  apply min_upper (grade_rank_le hd p hr hj)
  linarith only [grade_endpoints_le hd hp j, hj']

theorem error_sum :
    (∑ j ∈ (Icc 1 9 : Finset ℕ), (107 - 4 * (j : ℝ))) = 783 := by
  rw [rows]
  norm_num

theorem F4_le {d p : ℕ} {r : ℕ → ℕ} (hd : 0 < d) (hp : Odd p) (hr : PrefixBound d r) :
    (F4 d p r : ℝ) ≤ d * Ψ ((p : ℝ) / d) + 783 := by
  unfold F4 Ψ
  rw [Int.cast_sum]
  have hs := sum_le_sum (s := Icc 1 9) (fun j hj => Afin_le hd hp hr (mem_Icc.mp hj).2)
  rw [sum_add_distrib, ← mul_sum, error_sum] at hs
  exact hs

/-- The signed loss ℓ may already have been adjusted for a fixed denominator. -/
theorem middle_of_F4 {d p : ℕ} {r : ℕ → ℕ} {ℓ : ℝ}
    (hd : 0 < d) (hp : Odd p) (hr : Retained d r) (hF4 : ℓ ≤ F4 d p r) :
    ℓ ≤ d * Ψ ((p : ℝ) / d) + 783 :=
  hF4.trans (F4_le hd hp hr.prefixBound)

theorem lossBound_of_F4 {d p : ℕ} {r : ℕ → ℕ} {ℓ C : ℝ}
    (hd : 39 ≤ d) (hp : Odd p) (hr : Retained d r)
    (hsmall : p^2 ≤ 5 * d → ℓ * Real.log p ≤ C * d * Real.log (5 * (d : ℝ)))
    (hF4 : 5 ≤ p → threshold d < p^2 → p ≤ threshold d → ℓ ≤ F4 d p r)
    (hbig : threshold d < p → ℓ ≤ 0) :
    OddSum.LossBound C d p ℓ := by
  have hT := threshold_le hd
  refine ⟨hsmall, ?_, fun h => hbig (hT.trans_lt h)⟩
  intro hs _
  by_cases ht : p ≤ threshold d
  · have hp5 : 5 ≤ p := by
      by_contra! h
      have hsq := Nat.pow_le_pow_left (show p ≤ 4 by omega) 2
      omega
    exact middle_of_F4 (by omega) hp hr (hF4 hp5 (hT.trans_lt hs) ht)
  exact (hbig (lt_of_not_ge ht)).trans
    (add_nonneg (mul_nonneg (Nat.cast_nonneg d) (Ψ_nonneg (by positivity))) (by norm_num))


#print axioms weight_eq
#print axioms window_eq_floor
#print axioms H_eq_floor
#print axioms threshold_le
#print axioms window_bounds
#print axioms H_bounds
#print axioms Retained.prefixBound
#print axioms kept_lower
#print axioms Rfin_le
#print axioms pospart_le
#print axioms rankInt_le
#print axioms Sfin_le
#print axioms grade_rank_le
#print axioms v_bounds
#print axioms v₂_bounds
#print axioms base_bounds
#print axioms Bfin_le
#print axioms min_lower
#print axioms Dfin_lower
#print axioms grade_endpoints_le
#print axioms min_upper
#print axioms Afin_le
#print axioms error_sum
#print axioms F4_le
#print axioms middle_of_F4
#print axioms lossBound_of_F4

end DyadicNine.OddRound
