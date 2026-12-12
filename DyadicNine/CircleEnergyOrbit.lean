module

public import DyadicNine.CircleEnergyData
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The six possible bottom rows for the four radii. Equal bottom rows
give the same point in the q-disc.
-/

@[expose] public noncomputable section
namespace DyadicNine.CircleEnergy

open Real Set UpperHalfPlane Function
open scoped MatrixGroups

set_option maxHeartbeats 850000
set_option maxRecDepth 4096

def Y (i : Fin 4) : ℝ := CircleCost.ρ i ^ 2

theorem Y_min (i : Fin 4) : (9:ℝ)/25 ≤ Y i := by
  unfold Y
  nlinarith [CircleCost.ρ_lower i]

theorem Y_pos (i : Fin 4) : 0 < Y i := by linarith [Y_min i]

def τ (i : Fin 4) (u : ℝ) : ℍ :=
  ⟨⟨u, Y i⟩, Y_pos i⟩

def qval (z : ℍ) := Periodic.qParam 1 z

theorem qval_ne (z : ℍ) : qval z ≠ 0 := Periodic.qParam_ne_zero _

theorem qval_norm (z : ℍ) : ‖qval z‖ = exp (-2*π*z.im) := by
  rw [qval, Periodic.norm_qParam, div_one]
  rfl

theorem qval_τ (i : Fin 4) (u : ℝ) : qval (τ i u) = point i u := by
  have h : ((τ i u : ℍ) : ℂ) = (u:ℂ) + Y i * Complex.I := by
    apply Complex.ext <;> simp [τ]
  rw [qval, Periodic.qParam, h, point, circleMap, zero_add, radius,
    Complex.ofReal_exp, ← Complex.exp_add, CircleCost.t]
  push_cast
  congr 1
  change 2 * (π:ℂ) * Complex.I * ((u:ℂ) + Y i * Complex.I) / 1 =
    -(2 * (π:ℂ) * (CircleCost.ρ i:ℂ)^2) + 2 * π * u * Complex.I
  simp only [Y, Complex.ofReal_pow, div_one]
  linear_combination 2 * (π:ℂ) * (CircleCost.ρ i:ℂ)^2 * Complex.I_sq

theorem qval_translate (z : ℍ) (n : ℤ) : qval (ModularGroup.T ^ n • z) = qval z := by
  rw [modular_T_zpow_smul, qval, qval, Periodic.qParam, Periodic.qParam,
    coe_vadd, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨n, ?_⟩
  push_cast
  ring

theorem determinant (g : SL(2, ℤ)) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 :=
  (Matrix.det_fin_two _).symm.trans g.2

theorem same_bottom {g h : SL(2, ℤ)} (hc : g 1 0 = h 1 0) (hd : g 1 1 = h 1 1)
    (z : ℍ) : qval (g • z) = qval (h • z) := by
  let n := g 0 1 * h 0 0 - g 0 0 * h 0 1
  have hg := determinant g
  rw [hc,hd] at hg
  have he : g = ModularGroup.T ^ n * h := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow,
        Matrix.mul_apply, Fin.sum_univ_succ, hc, hd]
    · unfold n
      linear_combination h 0 0 * hg - g 0 0 * determinant h
    unfold n
    linear_combination h 0 1 * hg - g 0 1 * determinant h
  rw [he,mul_smul,qval_translate]

def rowC : Fin 6 → ℤ := ![0,1,1,1,1,2]

def rowD : Fin 6 → ℤ := ![1,-2,-1,0,1,-1]

def representative (a : Fin 6) : SL(2, ℤ) :=
  .mk !![![1,0,0,0,0,-1] a, ![0,-1,-1,-1,-1,0] a; rowC a, rowD a]
    (by fin_cases a <;> norm_num [Matrix.det_fin_two_of, rowC, rowD])

def place (i : Fin 4) (u : ℝ) (a : Fin 6) : ℂ :=
  qval (representative a • τ i u)

def denomSq (i : Fin 4) (u c d : ℝ) : ℝ := (c*u+d)^2 + (c*Y i)^2

theorem im_formula (g : SL(2, ℤ)) (i : Fin 4) (u : ℝ) :
    (g • τ i u).im = Y i / denomSq i u (g 1 0) (g 1 1) := by
  rw [ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_apply, Complex.normSq_apply]
  simp [τ, denomSq, pow_two]

theorem place_norm (i : Fin 4) (u : ℝ) (a : Fin 6) :
    -log ‖place i u a‖ = 2*π*(Y i / denomSq i u (rowC a) (rowD a)) := by
  rw [place, qval_norm, log_exp, im_formula, neg_mul, neg_mul, neg_neg]
  rfl

theorem classify (i j : Fin 4) {u : ℝ} (hu : u ∈ Ioc (0:ℝ) 1)
    {a b c d : ℤ} (hd : a*d-b*c = 1) (hc : 0 ≤ c) (hs : c = 0 → 0 ≤ d)
    (h : Y j < Y i / denomSq i u c d) :
    ∃ k : Fin 6, c = rowC k ∧ d = rowD k := by
  have hp : 0 < denomSq i u c d := by
    have hn : 0 ≤ denomSq i u c d := by unfold denomSq; positivity
    by_contra! he
    rw [le_antisymm he hn, div_zero] at h
    exact (Y_pos j).not_ge h.le
  have he := (lt_div_iff₀ hp).mp ((Y_min j).trans_lt h)
  unfold denomSq at he
  have hsmall : c < 3 := by
    by_contra! hlarge
    have hc' : (3:ℝ) ≤ c := by exact_mod_cast hlarge
    have hm := mul_le_mul_of_nonneg_right hc' (Y_pos i).le
    have hd' : (3*Y i)^2 ≤ ((c:ℝ)*Y i)^2 :=
      pow_le_pow_left₀ (by linarith [Y_pos i]) hm _
    nlinarith only [he, hd', sq_nonneg ((c:ℝ)*u+d),
      mul_le_mul_of_nonneg_right (Y_min i) (Y_pos i).le, Y_pos i]
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl
  · rw [mul_zero, sub_zero] at hd
    have hh : IsUnit d := isUnit_iff_dvd_one.mpr ⟨a, by rw [mul_comm, hd]⟩
    have hd' := Int.isUnit_iff_abs_eq.mp hh
    rw [abs_of_nonneg (hs rfl)] at hd'
    exact ⟨0,rfl,hd'⟩
  · norm_num at he
    have hsmall' : (u+d)^2 < 4 := by nlinarith [sq_nonneg (18*Y i-25)]
    have hl : (-3:ℝ) < d := by nlinarith [hu.2,sq_nonneg (u+d+2)]
    have hr : (d:ℝ) < 2 := by nlinarith [hu.1,sq_nonneg (u+d-2)]
    have hl' : -3 < d := by exact_mod_cast hl
    have hr' : d < 2 := by exact_mod_cast hr
    rcases (show d = -2 ∨ d = -1 ∨ d = 0 ∨ d = 1 by omega) with rfl | rfl | rfl | rfl
    · exact ⟨1,rfl,rfl⟩
    · exact ⟨2,rfl,rfl⟩
    · exact ⟨3,rfl,rfl⟩
    exact ⟨4,rfl,rfl⟩
  norm_num at he
  have hsmall' : (2*u+d)^2 < 1 := by nlinarith [sq_nonneg (72*Y i-25)]
  have hl : (-3:ℝ) < d := by nlinarith [hu.2,sq_nonneg (2*u+d+1)]
  have hr : (d:ℝ) < 1 := by nlinarith [hu.1,sq_nonneg (2*u+d-1)]
  have hl' : -3 < d := by exact_mod_cast hl
  have hr' : d < 1 := by exact_mod_cast hr
  rcases (show d = -2 ∨ d = -1 ∨ d = 0 by omega) with rfl | rfl | rfl
  · omega
  · exact ⟨5,rfl,rfl⟩
  omega

theorem translate_mem (i j : Fin 4) {u : ℝ} (hu : u ∈ Ioc (0:ℝ) 1)
    (g : SL(2, ℤ)) (h : Y j < (g • τ i u).im) :
    qval (g • τ i u) ∈ range (place i u) := by
  have aux (m : SL(2, ℤ)) (hm : Y j < (m • τ i u).im)
      (hc : 0 ≤ m 1 0) (hs : m 1 0 = 0 → 0 ≤ m 1 1) :
      qval (m • τ i u) ∈ range (place i u) := by
    rw [im_formula] at hm
    obtain ⟨k,hk,hk'⟩ := classify i j hu (determinant m) hc hs hm
    exact ⟨k,(same_bottom (g := m) (h := representative k) hk hk' (τ i u)).symm⟩
  by_cases he : 0 ≤ g 1 0 ∧ (g 1 0 = 0 → 0 ≤ g 1 1)
  · exact aux g h he.1 he.2
  rw [← ModularGroup.SL_neg_smul]
  apply aux
  · rwa [ModularGroup.SL_neg_smul]
  · change 0 ≤ -(g 1 0)
    omega
  change -(g 1 0) = 0 → 0 ≤ -(g 1 1)
  omega

theorem place_complete {J : ℂ → ℂ} (h : Coordinate J) (i j : Fin 4)
    {u : ℝ} (hu : u ∈ Ioc (0:ℝ) 1) (q : ℂ)
    (h0 : q ≠ 0) (hq : ‖q‖ < radius j) (he : J q = J (point i u)) :
    q ∈ range (place i u) := by
  let w : ℍ := ⟨Periodic.invQParam 1 q,
    Periodic.im_invQParam_pos_of_norm_lt_one one_pos (hq.trans (radius_lt j)) h0⟩
  have hw : qval w = q := Periodic.qParam_right_inv one_ne_zero h0
  have hw' : Y j < w.im := by
    rw [← hw, qval_norm, radius, exp_lt_exp] at hq
    change -2*π*w.im < -(2*π*Y j) at hq
    exact (mul_lt_mul_iff_right₀ two_pi_pos).mp (by linarith)
  have hor : J (qval (τ i u)) = J (qval w) := by rw [hw, he, qval_τ]
  obtain ⟨g,hg⟩ := (h.orbit (τ i u) w).mp hor
  rw [← hw, ← hg]
  exact translate_mem i j hu g (by rwa [hg])

#print axioms Y
#print axioms Y_min
#print axioms Y_pos
#print axioms τ
#print axioms qval
#print axioms qval_ne
#print axioms qval_norm
#print axioms qval_τ
#print axioms qval_translate
#print axioms determinant
#print axioms same_bottom
#print axioms rowC
#print axioms rowD
#print axioms representative
#print axioms place
#print axioms denomSq
#print axioms im_formula
#print axioms place_norm
#print axioms classify
#print axioms translate_mem
#print axioms place_complete

end DyadicNine.CircleEnergy
end
