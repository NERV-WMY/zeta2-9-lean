module

public import DyadicNine.Cofinal
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The nine signed profiles at odd primes

The positive parts in the rank bound and the subtraction for the
overlap are retained. The proof identifies each row with four signed
tents, including the negative initial values in rows one and two.
-/

@[expose] public noncomputable section

namespace DyadicNine.OddProfile

open Finset Filter
open DyadicNine.Tent

def L : ℝ := 90 / 20
def M : ℝ := 44 / 20
def R : ℝ := 37 / 10

def u : ℕ → ℝ
  | 0 => 22 / 20
  | 1 => 19 / 20
  | 2 => 16 / 20
  | 3 => 13 / 20
  | 4 => 11 / 20
  | 5 => 9 / 20
  | 6 => 8 / 20
  | 7 => 6 / 20
  | 8 => 2 / 20
  | _ => 0

def w (j : ℕ) : ℝ := ∑ n ∈ range j, u n
def h (j : ℕ) : ℝ := u (j - 1)
def hPrev (j : ℕ) : ℝ := u (j - 2)

def rankLine (n : ℕ) (z : ℝ) : ℝ := 1 + (8 - 2 * (n : ℝ)) * z / 12

def S (j : ℕ) (z : ℝ) : ℝ := ∑ n ∈ range j, max (rankLine n z) 0

def B (j : ℕ) (z : ℝ) : ℝ :=
  max (L - z - h j) 0 + max (M - z / 2 - h j) 0

def D (j : ℕ) (z : ℝ) : ℝ :=
  if j = 1 then 0 else
    max (min (min (hPrev j) (h j + z)) (min (L - z) (M - z / 2)) - h j) 0

def A (j : ℕ) (z : ℝ) : ℝ :=
  min R (min (S j z - w j) (B j z - D j z))

def Ψ (z : ℝ) : ℝ := ∑ j ∈ Icc 1 9, A j z

def Dstar (j : ℕ) : ℝ := L - h j
def Estar (j : ℕ) : ℝ := M - hPrev j
def a (j : ℕ) : ℝ := (j : ℝ) - w j
def s (j : ℕ) : ℝ := (j : ℝ) * (9 - (j : ℝ)) / 12

def x : ℕ → ℝ
  | 1 => 138 / 65
  | 2 => 141 / 80
  | 3 => 8 / 5
  | 4 => 3 / 2
  | 5 => 273 / 190
  | 6 => 7 / 5
  | 7 => 48 / 35
  | 8 => 27 / 20
  | _ => 0

def y : ℕ → ℝ
  | 1 => 138 / 65
  | 2 => 141 / 80
  | 3 => 8 / 5
  | 4 => 3 / 2
  | 5 => 273 / 190
  | 6 => 7 / 5
  | 7 => 43 / 30
  | 8 => 23 / 15
  | 9 => 26 / 15
  | _ => 0

def descending (j : ℕ) (z : ℝ) : ℝ :=
  max (Dstar j - z) 0 + (1 / 2) * max (2 * Estar j - z) 0

def tentRow (j : ℕ) (z : ℝ) : ℝ :=
  descending j z - (3 / 2) * max (y j - z) 0 - s j * max (x j - z) 0

def rowArea (j : ℕ) : ℝ :=
  Dstar j ^ 2 / 2 + (1 / 2) * ((2 * Estar j)^2 / 2) -
    (3 / 2) * (y j ^ 2 / 2) - s j * (x j ^ 2 / 2)

/-- The inequalities needed for the two breakpoints of a row. -/
structure RowFacts (j : ℕ) : Prop where
  h_nonneg : 0 ≤ h j
  h_le : h j ≤ hPrev j
  gap : hPrev j - h j ≤ y j
  slope : 0 ≤ s j
  x_nonneg : 0 ≤ x j
  xy : x j ≤ y j
  ye : y j ≤ 2 * Estar j
  ed : 2 * Estar j ≤ Dstar j
  support : Dstar j ≤ 22 / 5
  meet : a j + s j * x j = Dstar j + Estar j - (3 / 2) * y j
  top : a j + s j * x j ≤ R
  plateau : x j = y j ∨ a j + s j * x j = R
  active : j ≤ 5 ∨ x j ≤ 3 / 2
  intercept : 3 ≤ j → 0 ≤ a j
  positive : 0 ≤ a j + s j

set_option maxHeartbeats 2000000 in
theorem facts {j : ℕ} (hj : j ∈ Icc 1 9) : RowFacts j := by
  obtain ⟨h1, h9⟩ := mem_Icc.mp hj
  interval_cases j <;> constructor <;>
    norm_num [h, hPrev, x, y, Dstar, Estar, a, s, w, sum_range_succ, u, L, M, R]

theorem sum_rankLine (j : ℕ) (z : ℝ) :
    (∑ n ∈ range j, rankLine n z) = (j : ℝ) + s j * z := by
  induction j with
  | zero => simp [s]
  | succ j ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    unfold rankLine s
    push_cast
    ring

theorem rank_lower (j : ℕ) (z : ℝ) : a j + s j * z ≤ S j z - w j := by
  have hl : (∑ n ∈ range j, rankLine n z) ≤ S j z :=
    sum_le_sum fun n _ => le_max_left _ _
  rw [sum_rankLine] at hl
  unfold a
  linarith only [hl]

theorem rank_early {j : ℕ} (hj : j ∈ Icc 1 9) {z : ℝ} (hz : 0 ≤ z) (hx : z ≤ x j) :
    S j z - w j = a j + s j * z := by
  have he : S j z = ∑ n ∈ range j, rankLine n z := by
    refine sum_congr rfl fun n hn => max_eq_left ?_
    have hnj := mem_range.mp hn
    unfold rankLine
    rcases (facts hj).active with hj5 | hx'
    · have hn4 : (n : ℝ) ≤ 4 := by exact_mod_cast (show n ≤ 4 by omega)
      have hpos : 0 ≤ 8 - 2 * (n : ℝ) := by linarith
      exact add_nonneg zero_le_one (div_nonneg (mul_nonneg hpos hz) (by norm_num))
    · have hj9 := (mem_Icc.mp hj).2
      have hn8 : (n : ℝ) ≤ 8 := by exact_mod_cast (show n ≤ 8 by omega)
      nlinarith only [mul_le_mul_of_nonneg_right hn8 hz, hx, hx']
  rw [he, sum_rankLine, a]
  ring

theorem overlap_formula (j : ℕ) (z : ℝ) :
    D j z = max (min (min (hPrev j) (h j + z)) (min (L - z) (M - z / 2)) - h j) 0 := by
  unfold D
  split
  next hj =>
    subst j
    exact (max_eq_right (sub_nonpos.mpr
      ((min_le_left _ _).trans (min_le_left _ _)))).symm
  next => rfl

theorem overlap_upper (j : ℕ) (z : ℝ) :
    D j z ≤ max (min (hPrev j) (M - z / 2) - h j) 0 := by
  rw [overlap_formula]
  exact max_le_max (sub_le_sub (min_le_min (min_le_left _ _) (min_le_right _ _)) le_rfl) le_rfl

theorem overlap_late {j : ℕ} (hj : j ∈ Icc 1 9) {z : ℝ} (hz : y j ≤ z) :
    D j z = max (min (hPrev j) (M - z / 2) - h j) 0 := by
  have hd := facts hj
  refine le_antisymm (overlap_upper j z) ?_
  rcases le_total (M - z / 2) (h j) with hsmall | hlarge
  · rw [max_eq_right (sub_nonpos.mpr ((min_le_right _ _).trans hsmall)), overlap_formula]
    exact le_max_right _ _
  have hh : hPrev j ≤ h j + z := by linarith only [hd.gap, hz]
  have hL : M - z / 2 ≤ L - z := by
    have hm : 2 * M ≤ L := by norm_num [M, L]
    linarith only [hm, hd.h_nonneg, hlarge]
  rw [overlap_formula, min_eq_left hh, min_eq_right hL]

theorem overlap_split {j : ℕ} (hj : j ∈ Icc 1 9) (z : ℝ) :
    B j z = descending j z + max (min (hPrev j) (M - z / 2) - h j) 0 := by
  have hh := (facts hj).h_le
  have he : (1 / 2 : ℝ) * max (2 * Estar j - z) 0 = max (M - z / 2 - hPrev j) 0 := by
    unfold Estar
    rcases le_total (M - z / 2) (hPrev j) with hv | hv
    · rw [max_eq_right (by linarith : 2 * (M - hPrev j) - z ≤ 0),
        max_eq_right (sub_nonpos.mpr hv), mul_zero]
    rw [max_eq_left (by linarith : 0 ≤ 2 * (M - hPrev j) - z),
      max_eq_left (sub_nonneg.mpr hv)]
    ring
  rw [B, descending, he, Dstar, sub_right_comm L z (h j), add_assoc]
  congr 1
  rcases le_total (M - z / 2) (hPrev j) with hv | hv
  · rw [min_eq_right hv, max_eq_right (sub_nonpos.mpr hv), zero_add]
  rw [min_eq_left hv, max_eq_left (sub_nonneg.mpr (hh.trans hv)),
    max_eq_left (sub_nonneg.mpr hv), max_eq_left (sub_nonneg.mpr hh)]
  ring

theorem descending_le {j : ℕ} (hj : j ∈ Icc 1 9) (z : ℝ) :
    descending j z ≤ B j z - D j z := by
  linarith only [overlap_split hj z, overlap_upper j z]

theorem descending_eq {j : ℕ} (hj : j ∈ Icc 1 9) {z : ℝ} (hz : y j ≤ z) :
    B j z - D j z = descending j z := by
  linarith only [overlap_split hj z, overlap_late hj hz]

theorem descending_early {j : ℕ} (hj : j ∈ Icc 1 9) {z : ℝ} (hz : z ≤ y j) :
    descending j z = Dstar j + Estar j - (3 / 2) * z := by
  have hd := facts hj
  have he := hz.trans hd.ye
  rw [descending, max_eq_left (sub_nonneg.mpr (he.trans hd.ed)),
    max_eq_left (sub_nonneg.mpr he)]
  ring

theorem descending_late_le {j : ℕ} (hj : j ∈ Icc 1 9) {z : ℝ} (hz : y j ≤ z) :
    descending j z ≤ a j + s j * x j := by
  rw [(facts hj).meet, ← descending_early hj (le_refl (y j))]
  unfold descending
  exact add_le_add (max_le_max (by linarith) le_rfl)
    (mul_le_mul_of_nonneg_left (max_le_max (by linarith) le_rfl) (by norm_num))

theorem tentRow_le_descending {j : ℕ} (hj : j ∈ Icc 1 9) (z : ℝ) :
    tentRow j z ≤ descending j z := by
  unfold tentRow
  exact (sub_le_self _ (mul_nonneg (facts hj).slope (le_max_right _ _))).trans
    (sub_le_self _ (mul_nonneg (by norm_num) (le_max_right _ _)))

theorem tentRow_left {j : ℕ} (hj : j ∈ Icc 1 9) {z : ℝ} (hz : z ≤ y j) :
    tentRow j z = a j + s j * x j - s j * max (x j - z) 0 := by
  rw [tentRow, descending_early hj hz, max_eq_left (sub_nonneg.mpr hz), (facts hj).meet]
  ring

theorem tentRow_early {j : ℕ} (hj : j ∈ Icc 1 9) {z : ℝ} (hz : z ≤ x j) :
    tentRow j z = a j + s j * z := by
  rw [tentRow_left hj (hz.trans (facts hj).xy), max_eq_left (sub_nonneg.mpr hz)]
  ring

theorem tentRow_late {j : ℕ} (hj : j ∈ Icc 1 9) {z : ℝ} (hz : y j ≤ z) :
    tentRow j z = descending j z := by
  rw [tentRow, max_eq_right (sub_nonpos.mpr hz),
    max_eq_right (sub_nonpos.mpr ((facts hj).xy.trans hz))]
  ring

theorem tentRow_le_top {j : ℕ} (hj : j ∈ Icc 1 9) (z : ℝ) :
    tentRow j z ≤ a j + s j * x j := by
  rcases le_total z (y j) with hy | hy
  · rw [tentRow_left hj hy]
    exact sub_le_self _ (mul_nonneg (facts hj).slope (le_max_right _ _))
  exact (tentRow_le_descending hj z).trans (descending_late_le hj hy)

theorem A_eq_tentRow {j : ℕ} (hj : j ∈ Icc 1 9) {z : ℝ} (hz : 0 ≤ z) :
    A j z = tentRow j z := by
  have hd := facts hj
  have htop := tentRow_le_top hj z
  rw [A]
  refine le_antisymm ?_ (le_min (htop.trans hd.top) (le_min ?_
    ((tentRow_le_descending hj z).trans (descending_le hj z))))
  · rcases le_total z (x j) with hx | hx
    · rw [tentRow_early hj hx, rank_early hj hz hx]
      exact (min_le_right _ _).trans (min_le_left _ _)
    rcases le_or_gt (y j) z with hy | hy
    · rw [tentRow_late hj hy, descending_eq hj hy]
      exact (min_le_right _ _).trans (min_le_right _ _)
    have he := hd.plateau.resolve_left (ne_of_lt (lt_of_le_of_lt hx hy))
    rw [tentRow_left hj hy.le, max_eq_right (sub_nonpos.mpr hx), mul_zero, sub_zero, he]
    exact min_le_left _ _
  · refine le_trans ?_ (rank_lower j z)
    rcases le_total z (x j) with hx | hx
    · exact le_of_eq (tentRow_early hj hx)
    exact htop.trans (add_le_add_right (mul_le_mul_of_nonneg_left hx hd.slope) _)

theorem Ψ_eq_tents {z : ℝ} (hz : 0 ≤ z) :
    Ψ z = ∑ j ∈ Icc 1 9, tentRow j z :=
  sum_congr rfl fun _ hj => A_eq_tentRow hj hz

theorem Ψ_zero {z : ℝ} (hz : 22 / 5 ≤ z) : Ψ z = 0 := by
  rw [Ψ_eq_tents (by linarith : 0 ≤ z)]
  refine sum_eq_zero fun j hj => ?_
  have hd := facts hj
  have hzD := hd.support.trans hz
  have hzE := hd.ed.trans hzD
  rw [tentRow_late hj (hd.ye.trans hzE), descending, max_eq_right (sub_nonpos.mpr hzD),
    max_eq_right (sub_nonpos.mpr hzE)]
  ring

theorem rows : (Icc 1 9 : Finset ℕ) = {1, 2, 3, 4, 5, 6, 7, 8, 9} := by decide

theorem A_nonneg_of_rank {j : ℕ} (hj : j ∈ Icc 1 9) {z : ℝ}
    (ha : 0 ≤ a j + s j * z) : 0 ≤ A j z := by
  have hd : 0 ≤ descending j z := add_nonneg (le_max_right _ _)
    (mul_nonneg (by norm_num) (le_max_right _ _))
  exact le_min (by norm_num [R])
    (le_min (ha.trans (rank_lower j z)) (hd.trans (descending_le hj z)))

theorem A_lower_early {j : ℕ} (hj : j ∈ Icc 1 9) {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    (if j ≤ 3 then a j else 0) ≤ A j z := by
  have hpos := mul_nonneg (facts hj).slope hz
  split
  next hj3 =>
    have hx : 1 ≤ x j := by
      have hj1 := (mem_Icc.mp hj).1
      interval_cases j <;> norm_num [x]
    rw [A_eq_tentRow hj hz, tentRow_early hj (hz'.trans hx)]
    exact le_add_of_nonneg_right hpos
  next hj3 =>
    exact A_nonneg_of_rank hj (add_nonneg ((facts hj).intercept (by omega)) hpos)

/-- Nonnegativity is a property of the sum. The first two rows start below zero. -/
theorem Ψ_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ Ψ z := by
  rcases le_total 1 z with h | h
  · refine sum_nonneg fun j hj => A_nonneg_of_rank hj ?_
    have hd := facts hj
    linarith only [hd.positive, mul_le_mul_of_nonneg_left h hd.slope]
  have h0 : (∑ j ∈ Icc 1 9, if j ≤ 3 then a j else 0) = 0 := by
    rw [rows]
    norm_num [a, w, sum_range_succ, u]
  exact h0.ge.trans (sum_le_sum fun _ hj => A_lower_early hj hz h)

theorem Ψ_le (z : ℝ) : Ψ z ≤ 34 := by
  calc
    Ψ z ≤ ∑ _ ∈ (Icc 1 9 : Finset ℕ), R := sum_le_sum fun _ _ => min_le_left _ _
    _ ≤ 34 := by norm_num [rows, R]

/-- The area entries in the nine-row table, checked against the signed tents. -/
def areaTable : ℕ → ℝ
  | 1 => 2739 / 1300
  | 2 => 5391 / 1600
  | 3 => 1827 / 400
  | 4 => 4647 / 800
  | 5 => 105411 / 15200
  | 6 => 6387 / 800
  | 7 => 9271 / 1050
  | 8 => 11627 / 1200
  | 9 => 3311 / 300
  | _ => 0

set_option maxHeartbeats 800000 in
theorem rowArea_eq {j : ℕ} (hj : j ∈ Icc 1 9) :
    rowArea j = areaTable j := by
  obtain ⟨h1, h9⟩ := mem_Icc.mp hj
  interval_cases j <;>
    norm_num [rowArea, areaTable, h, hPrev, x, y, Dstar, Estar, s, u, L, M]

theorem sum_rowArea : (∑ j ∈ Icc 1 9, rowArea j) = 166887477 / 2766400 := by
  calc
    _ = ∑ j ∈ Icc 1 9, areaTable j := sum_congr rfl fun _ hj => rowArea_eq hj
    _ = _ := by rw [rows]; norm_num [areaTable]

theorem A_hasAverage {j : ℕ} (hj : j ∈ Icc 1 9) : HasAverage (A j) (rowArea j) := by
  have hd := facts hj
  have hy0 := hd.x_nonneg.trans hd.xy
  have he0 := hy0.trans hd.ye
  have hd0 := he0.trans hd.ed
  have hd5 : Dstar j ≤ 5 := hd.support.trans (by norm_num)
  have he5 := hd.ed.trans hd5
  have hy5 := hd.ye.trans he5
  have hx5 := hd.xy.trans hy5
  have hD := hasAverage_tent hd0 hd5
  have hE := (hasAverage_tent he0 he5).const_mul (1 / 2)
  have hY := (hasAverage_tent hy0 hy5).const_mul (3 / 2)
  have hX := (hasAverage_tent hd.x_nonneg hx5).const_mul (s j)
  have ht : HasAverage (tentRow j) (rowArea j) := ((hD.add hE).sub hY).sub hX
  exact ht.congr (fun _ hz _ => (A_eq_tentRow hj hz).symm) rfl

theorem Ψ_hasAverage : HasAverage Ψ (166887477 / 2766400) := by
  rw [← sum_rowArea]
  exact hasAverage_sum (Icc 1 9) A rowArea (fun _ hj => A_hasAverage hj)

theorem frequently_odd_le (X : ℕ → ℝ)
    (hX : ∀ ε : ℝ, 0 < ε → ∀ᶠ (d : ℕ) in atTop,
      X d ≤ (d : ℝ) * primeSum Ψ d + ε * (d : ℝ)^2) :
    ∃ᶠ (d : ℕ) in atTop, X d ≤ 60.38 * (d : ℝ)^2 :=
  Ψ_hasAverage.frequently_quadratic_le (by norm_num) X hX

#print axioms facts
#print axioms sum_rankLine
#print axioms rank_lower
#print axioms rank_early
#print axioms overlap_formula
#print axioms overlap_upper
#print axioms overlap_late
#print axioms overlap_split
#print axioms descending_le
#print axioms descending_eq

#print axioms descending_early
#print axioms descending_late_le
#print axioms tentRow_le_descending
#print axioms tentRow_left
#print axioms tentRow_early
#print axioms tentRow_late
#print axioms tentRow_le_top
#print axioms A_eq_tentRow
#print axioms Ψ_eq_tents
#print axioms Ψ_zero
#print axioms rows
#print axioms A_nonneg_of_rank
#print axioms A_lower_early
#print axioms Ψ_nonneg
#print axioms Ψ_le
#print axioms rowArea_eq
#print axioms sum_rowArea
#print axioms A_hasAverage
#print axioms Ψ_hasAverage
#print axioms frequently_odd_le

end DyadicNine.OddProfile
