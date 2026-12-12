module

public import DyadicNine.CircleEnergyPlaces
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Evaluate the positive part of the height difference by integrating
between its two real roots. The support fits inside the fixed
intervals used for bottom entries one and two.
-/

@[expose] public noncomputable section
namespace DyadicNine.CircleEnergy

open Real Set CircleCost

set_option maxHeartbeats 900000
set_option maxRecDepth 4096

def primitive (i j : Fin 4) (c x : ℝ) :=
  2*π/c * arctan (x/(c*Y i)) - t j*x

def edge (i j : Fin 4) (c : ℝ) :=
  ρ i / ρ j * √(1 - (c * ρ i * ρ j)^2)

variable (i j : Fin 4) {c : ℝ}

theorem denom_pos (hc : 0 < c) (x : ℝ) : 0 < x^2 + (c * Y i)^2 :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (mul_pos hc (Y_pos i)) _)

theorem raw_continuous (hc : 0 < c) : Continuous (raw i j c) := by
  unfold raw
  fun_prop (disch := exact fun x => (denom_pos i hc x).ne')

theorem bump_continuous (hc : 0 < c) : Continuous (bump i j c) :=
  (raw_continuous i j hc).max continuous_const

theorem primitive_deriv (hc : 0 < c) (x : ℝ) :
    HasDerivAt (primitive i j c) (raw i j c x) x := by
  have hd := (((hasDerivAt_id' x).div_const (c*Y i)).arctan.const_mul (2*π/c)).sub
    ((hasDerivAt_id' x).const_mul (t j))
  have hy := Y_pos i
  have hh := denom_pos i hc x
  unfold primitive raw
  convert! hd using 1
  field_simp
  ring

theorem raw_nonpos (hc : 0 < c) (x : ℝ) :
    raw i j c x ≤ 0 ↔ Y i ≤ Y j * (x^2 + (c*Y i)^2) := by
  change 2*π*(Y i / _) - 2*π*Y j ≤ 0 ↔ _
  rw [sub_nonpos, mul_le_mul_iff_right₀ two_pi_pos, div_le_iff₀ (denom_pos i hc x)]

theorem raw_nonneg (hc : 0 < c) (x : ℝ) :
    0 ≤ raw i j c x ↔ Y j * (x^2 + (c*Y i)^2) ≤ Y i := by
  change 0 ≤ 2*π*(Y i / _) - 2*π*Y j ↔ _
  rw [sub_nonneg, mul_le_mul_iff_right₀ two_pi_pos, le_div_iff₀ (denom_pos i hc x)]

theorem edge_nonneg (c : ℝ) : 0 ≤ edge i j c :=
  mul_nonneg (div_pos (ρ_pos i) (ρ_pos j)).le (sqrt_nonneg _)

theorem small_sq (hc : 0 < c) (hs : c*ρ i*ρ j < 1) :
    0 ≤ 1 - (c*ρ i*ρ j)^2 := by
  have hp := mul_pos (mul_pos hc (ρ_pos i)) (ρ_pos j)
  nlinarith

theorem edge_eq (hc : 0 < c) (hs : c*ρ i*ρ j < 1) :
    Y j * ((edge i j c)^2 + (c*Y i)^2) = Y i := by
  have hj := ρ_pos j
  rw [edge, mul_pow, sq_sqrt (small_sq i j hc hs)]
  unfold Y
  field_simp
  ring

theorem edge_le (hc : 0 < c) (hs : c*ρ i*ρ j < 1) {B : ℝ} (hb : 2 ≤ c*B) :
    edge i j c ≤ B := by
  let x := c*ρ i*ρ j
  have hx : 0 ≤ 1 - x^2 := small_sq i j hc hs
  have hm : x * √(1-x^2) ≤ 1/2 := by
    nlinarith [sq_nonneg (x - √(1-x^2)), sq_sqrt hx]
  have he : (c*edge i j c)*Y j = x * √(1-x^2) := by
    have hj := ρ_pos j
    unfold x Y edge
    field_simp
  apply (mul_le_mul_iff_right₀ hc).mp
  apply le_trans _ hb
  apply (mul_le_mul_iff_left₀ (Y_pos j)).mp
  rw [he]
  linarith [Y_min j]

theorem bump_vanish (hc : 0 < c) (hs : 1 ≤ c*ρ i*ρ j) (x : ℝ) :
    bump i j c x = 0 := by
  apply max_eq_right
  apply (raw_nonpos i j hc x).mpr
  have hh : 1 ≤ (c*ρ i*ρ j)^2 := by nlinarith
  have hy := mul_le_mul_of_nonneg_left hh (Y_pos i).le
  have hx := mul_nonneg (Y_pos j).le (sq_nonneg x)
  unfold Y at *
  nlinarith only [hy, hx]

theorem inside (hc : 0 < c) (hs : c*ρ i*ρ j < 1) (x : ℝ)
    (hx : x^2 ≤ (edge i j c)^2) : bump i j c x = raw i j c x := by
  apply max_eq_left
  apply (raw_nonneg i j hc x).mpr
  exact (mul_le_mul_of_nonneg_left (add_le_add_left hx _) (Y_pos j).le).trans_eq (edge_eq i j hc hs)

theorem outside (hc : 0 < c) (hs : c*ρ i*ρ j < 1) (x : ℝ)
    (hx : (edge i j c)^2 ≤ x^2) : bump i j c x = 0 := by
  apply max_eq_right
  apply (raw_nonpos i j hc x).mpr
  exact (edge_eq i j hc hs).symm.trans_le
    (mul_le_mul_of_nonneg_left (add_le_add_left hx _) (Y_pos j).le)

theorem area_cut (hc : 0 < c) (hs : c*ρ i*ρ j < 1) {B : ℝ} (hb : 2 ≤ c*B) :
    (∫ x in -B..B, bump i j c x) =
      primitive i j c (edge i j c) - primitive i j c (-(edge i j c)) := by
  let r := edge i j c
  have hr : 0 ≤ r := edge_nonneg i j c
  have hr' : r ≤ B := edge_le i j hc hs hb
  have hcont := bump_continuous i j hc
  have left : (∫ x in -B..-r, bump i j c x) = 0 := by
    have hzero : EqOn (bump i j c) (fun _ => 0) (uIcc (-B) (-r)) := by
      rw [uIcc_of_le (neg_le_neg hr')]
      intro x hx
      apply outside i j hc hs
      change r^2 ≤ x^2
      nlinarith [hx.2]
    rw [intervalIntegral.integral_congr hzero]
    simp
  have right : (∫ x in r..B, bump i j c x) = 0 := by
    have hzero : EqOn (bump i j c) (fun _ => 0) (uIcc r B) := by
      rw [uIcc_of_le hr']
      exact fun x hx => outside i j hc hs x (pow_le_pow_left₀ hr hx.1 _)
    rw [intervalIntegral.integral_congr hzero]
    simp
  have mid : EqOn (bump i j c) (raw i j c) (uIcc (-r) r) := by
    rw [uIcc_of_le (by linarith)]
    intro x hx
    apply inside i j hc hs
    change x^2 ≤ r^2
    nlinarith [hx.1,hx.2]
  rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (-B) (-r)) (hcont.intervalIntegrable (-r) B),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (-r) r) (hcont.intervalIntegrable r B),
      left,right,zero_add,add_zero, intervalIntegral.integral_congr mid]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => primitive_deriv i j hc x)
    ((raw_continuous i j hc).intervalIntegrable _ _)

theorem area (hc : 0 < c) {B : ℝ} (hb : 2 ≤ c*B) :
    (∫ x in -B..B, bump i j c x) = 4*π/c * g (c*ρ i*ρ j) := by
  by_cases hs : c*ρ i*ρ j < 1
  · have hi := ρ_pos i
    have hj := ρ_pos j
    have hx := mul_pos (mul_pos hc hi) hj
    have he : edge i j c / (c*Y i) = √(1 - (c*ρ i*ρ j)^2) / (c*ρ i*ρ j) := by
      unfold edge Y
      field_simp
    rw [area_cut i j hc hs hb, primitive, primitive, neg_div, arctan_neg, he,
      g, ite_eq_left hs, arc, arccos_eq_arctan hx]
    unfold t edge
    field_simp
    ring
  simp [bump_vanish i j hc (le_of_not_gt hs), g, hs]

#print axioms primitive
#print axioms edge
#print axioms denom_pos
#print axioms raw_continuous
#print axioms bump_continuous
#print axioms primitive_deriv
#print axioms raw_nonpos
#print axioms raw_nonneg
#print axioms edge_nonneg
#print axioms small_sq
#print axioms edge_eq
#print axioms edge_le
#print axioms bump_vanish
#print axioms inside
#print axioms outside
#print axioms area_cut
#print axioms area

end DyadicNine.CircleEnergy
end
