module

public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Tactic.LinearCombination
public import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
The rational Riccati obstruction for the weight-nine proof.
Here x is the coordinate j, and A/B is j(j-1728) times the
logarithmic derivative of the weight-two form.
-/

@[expose] public noncomputable section
open Polynomial

namespace DyadicNine.Riccati

def barX : ℚ[X] := X - C 1728
def euler (P : ℚ[X]) : ℚ[X] := P.derivative * X

/-- The polynomial 4 T² P for the projective potential of j. -/
def potential : ℚ[X] :=
  barX * barX * C (-8/9) + X * X * C (-3/4) + X * barX * C (23/36)

/-- Clearing the two denominators of 2u' + u² = 4P, with u=A/(BT). -/
def Equation (A B : ℚ[X]) : Prop :=
  A * (A - euler B * barX * C 2) =
  B * (B * potential + (A * (X + barX) - euler A * barX) * C 2)

/-- A degree bound and the coefficient at that bound, allowing zero. -/
structure Edge (P : ℚ[X]) (n : ℕ) (a : ℚ) : Prop where
  deg : P.natDegree ≤ n
  atDeg : P.coeff n = a

namespace Edge

variable {P Q : ℚ[X]} {m n : ℕ} {a b : ℚ}

theorem add (hp : Edge P n a) (hq : Edge Q n b) : Edge (P + Q) n (a+b) :=
  ⟨(natDegree_add_le _ _).trans (max_le hp.deg hq.deg),
    by rw [coeff_add, hp.atDeg, hq.atDeg]⟩

theorem sub (hp : Edge P n a) (hq : Edge Q n b) : Edge (P - Q) n (a-b) :=
  ⟨(natDegree_sub_le _ _).trans (max_le hp.deg hq.deg),
    by rw [coeff_sub, hp.atDeg, hq.atDeg]⟩

theorem mul (hp : Edge P m a) (hq : Edge Q n b) :
    Edge (P * Q) (m+n) (a*b) :=
  ⟨natDegree_mul_le_of_le hp.deg hq.deg,
    by rw [coeff_mul_add_eq_of_natDegree_le hp.deg hq.deg, hp.atDeg, hq.atDeg]⟩

theorem scale (hp : Edge P m a) (t : ℚ) : Edge (P * C t) m (a*t) :=
  hp.mul (show Edge (C t) 0 t from ⟨le_of_eq (natDegree_C _), by simp⟩)

theorem euler_step (hp : Edge P n a) : Edge (euler P) n (a*n) := by
  rcases n with _ | n
  · have e := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp.deg)
    unfold euler
    rw [e, derivative_C, zero_mul]
    exact ⟨by simp, by simp⟩
  · have h : P.derivative.natDegree ≤ n :=
      le_trans (natDegree_derivative_le P) (by have := hp.deg; omega)
    exact ⟨natDegree_mul_le_of_le h (le_of_eq natDegree_X),
      by rw [euler, coeff_mul_X, coeff_derivative, hp.atDeg, Nat.cast_succ]⟩

theorem agree (hp : Edge P m a) (hq : Edge Q n b) (he : P = Q) (hm : m = n) :
    a = b := by
  rw [← hp.atDeg, ← hq.atDeg, he, hm]

end Edge

theorem edge_X : Edge X 1 1 := ⟨le_of_eq natDegree_X, by simp⟩

theorem edge_barX : Edge barX 1 1 := by
  unfold barX
  exact ⟨(natDegree_sub_le _ _).trans (by simp), by simp⟩

theorem edge_potential : Edge potential 2 (-1) := by
  have h := (((edge_barX.mul edge_barX).scale (-8/9)).add
    ((edge_X.mul edge_X).scale (-3/4))).add ((edge_X.mul edge_barX).scale (23/36))
  rw [show 1 * (1 : ℚ) * (-8/9) + 1 * 1 * (-3/4) + 1 * 1 * (23/36) = -1 by norm_num] at h
  exact h

theorem equation_edge {A B : ℚ[X]} {n : ℕ} {a b : ℚ} (h : Equation A B)
    (ha : Edge A (n+1) a) (hb : Edge B n b) : a = b := by
  have hl := ha.mul (ha.sub ((hb.euler_step.mul edge_barX).scale 2))
  have hr := hb.mul ((hb.mul edge_potential).add
    (((ha.mul (edge_X.add edge_barX)).sub (ha.euler_step.mul edge_barX)).scale 2))
  have he := hl.agree hr h (by omega)
  rw [Nat.cast_add, Nat.cast_one] at he
  have hsq : (a-b)^2 = 0 := by linarith only [he]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

theorem equation_degree {A B : ℚ[X]} (h : Equation A B) :
    A.natDegree ≤ B.natDegree + 1 := by
  by_contra! hbig
  let n := A.natDegree - 1
  have ha : A.natDegree = n + 1 := by unfold n; omega
  have hb : B.natDegree < n := by unfold n; omega
  have hn : A ≠ 0 := by
    intro hz
    rw [hz, natDegree_zero] at ha
    omega
  have he := equation_edge h
    (show Edge A (n+1) A.leadingCoeff from ⟨ha.le, by rw [← ha, coeff_natDegree]⟩)
    (show Edge B n 0 from ⟨hb.le, coeff_eq_zero_of_natDegree_lt hb⟩)
  exact leadingCoeff_ne_zero.mpr hn he

theorem equation_split {A B : ℚ[X]} (h : Equation A B)
    (hcop : IsCoprime A B) (hb : B ≠ 0) :
    ∃ F : ℚ[X], A - euler B * barX * C 2 = B * F ∧
      F.natDegree ≤ 1 ∧ F.coeff 1 = 1 - 2 * (B.natDegree : ℚ) := by
  have hd : B ∣ A - euler B * barX * C 2 :=
    hcop.symm.dvd_of_dvd_mul_left ⟨_, h⟩
  obtain ⟨F, hF⟩ := hd
  have hB : Edge B B.natDegree B.leadingCoeff := ⟨le_rfl, coeff_natDegree⟩
  have hA : Edge A (B.natDegree+1) (A.coeff (B.natDegree+1)) :=
    ⟨equation_degree h, rfl⟩
  have ht := hA.sub ((hB.euler_step.mul edge_barX).scale 2)
  have hdeg : F.natDegree ≤ 1 := by
    by_cases hf : F = 0
    · simp [hf]
    have hm := ht.deg
    rw [hF, natDegree_mul hb hf] at hm
    omega
  have hc := ht.agree (hB.mul (show Edge F 1 (F.coeff 1) from ⟨hdeg, rfl⟩)) hF rfl
  rw [equation_edge h hA hB] at hc
  refine ⟨F, hF, hdeg, ?_⟩
  apply mul_left_cancel₀ (leadingCoeff_ne_zero.mpr hb)
  linarith only [hc]

theorem equation_value {A B F : ℚ[X]} (h : Equation A B) (hcop : IsCoprime A B)
    (hF : A - euler B * barX * C 2 = B * F) {z : ℚ} (hz : z*(z-1728) = 0) :
    F.eval z * F.eval z = potential.eval z + F.eval z * (z+(z-1728)) * 2 := by
  have he (P : ℚ[X]) : eval z (euler P) * eval z barX = 0 := by
    simp only [euler, barX, eval_mul, eval_X, eval_sub, eval_C]
    rw [mul_assoc, hz, mul_zero]
  have hA := congrArg (eval z) hF
  simp only [eval_sub, eval_mul, eval_C, he, zero_mul, sub_zero] at hA
  have hn : eval z B ≠ 0 := by
    intro hb
    have hh := hcop.map (evalRingHom z)
    change IsCoprime (eval z A) (eval z B) at hh
    rw [hA, hb, zero_mul] at hh
    exact not_isCoprime_zero_zero hh
  unfold Equation at h
  have hr := congrArg (eval z) h
  simp only [eval_mul, eval_sub, eval_add, eval_C, he, zero_mul, sub_zero] at hr
  rw [hA] at hr
  simp only [barX, eval_X, eval_sub, eval_C] at hr
  apply mul_left_cancel₀ (mul_ne_zero hn hn)
  linear_combination hr

/-- No reduced rational function can satisfy the projective Riccati equation. -/
theorem no_solution {A B : ℚ[X]} (hcop : IsCoprime A B) (hb : B ≠ 0) :
    ¬ Equation A B := by
  intro h
  obtain ⟨F, hF, hdeg, hc⟩ := equation_split h hcop hb
  have h0 := equation_value h hcop hF (z := 0) (by norm_num)
  have h1 := equation_value h hcop hF (z := 1728) (by norm_num)
  norm_num [potential, barX] at h0 h1
  have h0' : (F.eval 0 + 1152) * (F.eval 0 + 2304) = 0 := by linarith only [h0]
  have h1' : (F.eval 1728 - 864) * (F.eval 1728 - 2592) = 0 := by linarith only [h1]
  have lo : F.eval 0 ≤ -1152 := by
    rcases mul_eq_zero.mp h0' with he | he <;> linarith only [he]
  have hi : 864 ≤ F.eval 1728 := by
    rcases mul_eq_zero.mp h1' with he | he <;> linarith only [he]
  have affine := eq_X_add_C_of_natDegree_le_one hdeg
  rw [affine, eval_add, eval_mul, eval_X, eval_C, eval_C] at lo hi
  linarith only [lo, hi, hc, Nat.cast_nonneg (α := ℚ) B.natDegree]

#print axioms Edge.add
#print axioms Edge.sub
#print axioms Edge.mul
#print axioms Edge.scale
#print axioms Edge.euler_step
#print axioms Edge.agree
#print axioms edge_X
#print axioms edge_barX
#print axioms edge_potential
#print axioms equation_edge
#print axioms equation_degree
#print axioms equation_split
#print axioms equation_value
#print axioms no_solution

end DyadicNine.Riccati
end
