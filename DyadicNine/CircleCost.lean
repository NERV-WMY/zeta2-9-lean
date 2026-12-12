module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ordinary cost of the four circles

The finite expression in (9.4), specialized to the weights and heights
of §10. The area bound is proved by derivative comparison up to the
endpoint 1. All five numerical bounds are obtained by squaring.
-/

@[expose] public section

noncomputable section

namespace DyadicNine.CircleCost

open Real Set

def ρ : Fin 4 → ℝ := ![8 / 5, 6 / 5, 4 / 5, 3 / 5]
def s : Fin 4 → ℝ := ![95 / 20, 49 / 20, 42 / 20, 54 / 20]
def B : Fin 5 → ℝ := ![0, 319 / 1920, 141 / 200, 1893 / 800, 1703 / 200]
def t (i : Fin 4) : ℝ := 2 * π * ρ i ^ 2

def arc (y : ℝ) : ℝ := arccos y - y * √(1 - y ^ 2)
def g (y : ℝ) : ℝ := if y < 1 then arc y else 0
def C (i j : Fin 4) : ℝ := 4 * π * (g (ρ i * ρ j) + g (2 * ρ i * ρ j) / 4)

def U : ℝ :=
  (∑ i : Fin 4, t i * (B i.succ - B i.castSucc)) +
    (1 / 24) * ∑ i : Fin 4, ∑ j : Fin 4, s i * s j * C i j

theorem ρ_lower (i : Fin 4) : 3 / 5 ≤ ρ i := by
  fin_cases i <;> norm_num [ρ]

theorem ρ_pos (i : Fin 4) : 0 < ρ i :=
  lt_of_lt_of_le (by norm_num) (ρ_lower i)

theorem s_pos (i : Fin 4) : 0 < s i := by
  fin_cases i <;> norm_num [s]

theorem sum_s : ∑ i : Fin 4, s i = 12 := by
  norm_num [Fin.sum_univ_succ, s]

theorem t_pos (i : Fin 4) : 0 < t i :=
  mul_pos (mul_pos (by norm_num) pi_pos) (pow_pos (ρ_pos i) _)

theorem t_strictAnti : StrictAnti t := by
  refine Fin.strictAnti_iff_succ_lt.mpr fun i => ?_
  apply mul_lt_mul_of_pos_left _ (mul_pos (by norm_num : (0 : ℝ) < 2) pi_pos)
  fin_cases i <;> norm_num [ρ]

theorem sqrt_tt (i j : Fin 4) : √(t i * t j) = 2 * π * (ρ i * ρ j) := by
  rw [show t i * t j = (2 * π * (ρ i * ρ j)) ^ 2 by unfold t; ring]
  exact sqrt_sq (mul_pos (mul_pos (by norm_num) pi_pos) (mul_pos (ρ_pos i) (ρ_pos j))).le

theorem g_tail (i j : Fin 4) {c : ℕ} (hc : 3 ≤ c) : g (c * ρ i * ρ j) = 0 := by
  have hc' : (3 : ℝ) ≤ c := by exact_mod_cast hc
  have hi := ρ_lower i
  have hj := ρ_lower j
  have h : 1 ≤ (c : ℝ) * ρ i * ρ j := by
    calc
      1 ≤ (3 : ℝ) * (3 / 5) * (3 / 5) := by norm_num
      _ ≤ (c : ℝ) * ρ i * ρ j := by gcongr
  exact ite_eq_right (not_lt.mpr h)

/- The vanishing radicands at 1 are handled by continuity only. -/
theorem arc_deriv {y : ℝ} (h0 : 0 < y) (h1 : y < 1) :
    HasDerivAt arc (-2 * √(1 - y ^ 2)) y := by
  have hq : 0 < 1 - y ^ 2 := by nlinarith
  have hs : 0 < √(1 - y ^ 2) := sqrt_pos_of_pos hq
  have hid := hasDerivAt_id' y
  have hd := ((hid.fun_pow 2).const_sub 1).sqrt hq.ne'
  convert! (hasDerivAt_arccos (by linarith : y ≠ -1) h1.ne).sub (hid.mul hd) using 1
  norm_num
  field_simp
  linarith [sq_sqrt hq.le]

def majorant (y : ℝ) : ℝ := (1 - y) * √(2 * (1 - y)) * (4 / 3 - (1 - y) / 5)

theorem majorant_deriv {y : ℝ} (h1 : y < 1) :
    HasDerivAt majorant (-2 * √(2 * (1 - y)) * (1 - (1 - y) / 4)) y := by
  have hq : 0 < 2 * (1 - y) := by linarith
  have hs : 0 < √(2 * (1 - y)) := sqrt_pos_of_pos hq
  have hv := (hasDerivAt_id' y).const_sub 1
  have hd : HasDerivAt (fun x : ℝ => (1 - x) * √(2 * (1 - x)))
      (-3 / 2 * √(2 * (1 - y))) y := by
    convert! hv.mul ((hv.const_mul 2).sqrt hq.ne') using 1
    field_simp
    linarith [sq_sqrt hq.le]
  convert! hd.mul ((hv.div_const 5).const_sub (4 / 3)) using 1
  ring

theorem sqrt_compare {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    √(1 - y ^ 2) ≤ √(2 * (1 - y)) * (1 - (1 - y) / 4) := by
  refine sqrt_le_iff.mpr ⟨mul_nonneg (sqrt_nonneg _) (by linarith), ?_⟩
  rw [mul_pow, sq_sqrt (by linarith : 0 ≤ 2 * (1 - y))]
  have h := pow_nonneg (sub_nonneg.mpr h1) 3
  ring_nf at h ⊢
  linarith only [h]

theorem arc_le_majorant {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    arc y ≤ majorant y := by
  have hm : MonotoneOn (fun x => arc x - majorant x) (Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (f' := fun x => -2 * √(1 - x ^ 2) - (-2 * √(2 * (1 - x)) * (1 - (1 - x) / 4)))
      ?_ ?_ ?_
    · unfold arc majorant
      fun_prop
    · intro x hx
      rw [interior_Icc] at hx
      exact ((arc_deriv hx.1 hx.2).sub (majorant_deriv hx.2)).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      linarith [sqrt_compare hx.1.le hx.2.le]
  have h := hm (show y ∈ Icc (0 : ℝ) 1 from ⟨h0, h1⟩) ⟨zero_le_one, le_rfl⟩ h1
  have he : arc 1 - majorant 1 = 0 := by norm_num [arc, majorant]
  exact sub_nonpos.mp (h.trans_eq he)

theorem g_bound {y u : ℝ} (h0 : 0 ≤ y) (h1 : y < 1)
    (hsq : 0 ≤ u / ((1 - y) * (4 / 3 - (1 - y) / 5)) ∧
      2 * (1 - y) ≤ (u / ((1 - y) * (4 / 3 - (1 - y) / 5))) ^ 2) :
    g y ≤ u := by
  rw [g, ite_eq_left h1]
  refine (arc_le_majorant h0 h1.le).trans ?_
  have hd : 0 < (1 - y) * (4 / 3 - (1 - y) / 5) :=
    mul_pos (sub_pos.mpr h1) (by linarith)
  rw [majorant, mul_right_comm, ← le_div_iff₀' hd]
  exact sqrt_le_iff.mpr hsq

theorem g24 : g (24 / 25) ≤ 15 / 1000 := by apply g_bound <;> norm_num
theorem g18 : g (18 / 25) ≤ 269 / 1000 := by apply g_bound <;> norm_num
theorem g16 : g (16 / 25) ≤ 386 / 1000 := by apply g_bound <;> norm_num
theorem g12 : g (12 / 25) ≤ 653 / 1000 := by apply g_bound <;> norm_num
theorem g9 : g (9 / 25) ≤ 873 / 1000 := by apply g_bound <;> norm_num

theorem first_sum : (∑ i : Fin 4, t i * (B i.succ - B i.castSucc)) = 134341 * π / 15000 := by
  norm_num [Fin.sum_univ_succ, t, ρ, B]
  ring

def weighted : ℝ :=
  1551 / 40 * g (24 / 25) + 6021 / 400 * g (18 / 25) + 441 / 100 * g (16 / 25) +
    567 / 50 * g (12 / 25) + 729 / 100 * g (9 / 25)

set_option maxHeartbeats 800000 in
theorem ordered_sum :
    (∑ i : Fin 4, ∑ j : Fin 4, s i * s j * C i j) = 4 * π * weighted := by
  norm_num [Fin.sum_univ_succ, s, C, ρ, g, weighted]
  ring

theorem weighted_le : weighted ≤ 20.1021975 := by
  unfold weighted
  linarith only [g24, g18, g16, g12, g9]

theorem U_le : U ≤ 324889829 / 8400000 := by
  rw [U, first_sum, ordered_sum]
  have hp : π ≤ 22 / 7 := le_trans pi_lt_d4.le (by norm_num)
  have hw := mul_le_mul_of_nonneg_left weighted_le pi_pos.le
  linarith only [hp, hw]

theorem U_lt : U < 38.68 := lt_of_le_of_lt U_le (by norm_num)

#print axioms ρ_lower
#print axioms ρ_pos
#print axioms s_pos
#print axioms sum_s
#print axioms t_pos
#print axioms t_strictAnti
#print axioms sqrt_tt
#print axioms g_tail
#print axioms arc_deriv
#print axioms majorant_deriv
#print axioms sqrt_compare
#print axioms arc_le_majorant
#print axioms g_bound
#print axioms g24
#print axioms g18
#print axioms g16
#print axioms g12
#print axioms g9
#print axioms first_sum
#print axioms ordered_sum
#print axioms weighted_le
#print axioms U_le
#print axioms U_lt

end DyadicNine.CircleCost
