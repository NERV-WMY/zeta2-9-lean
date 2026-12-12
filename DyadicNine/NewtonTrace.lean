module

public import DyadicNine.BinaryTrace
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
Integral Newton polynomials for the three reciprocal roots. The only
application here is a finite polynomial identity.
-/

@[expose] public noncomputable section
namespace DyadicNine.NewtonTrace

open Polynomial BinaryTrace

def S : ℕ → ℤ[X]
  | 0 => 3
  | 1 => X-3
  | 2 => (X-3)^2-6
  | j+3 => (X-3)*S (j+2) - 3*S (j+1) - S j

def R (j : ℕ) : ℤ[X] := S j + 2*S (j+1) + S (j+2)

theorem deg_S : ∀ n, (S n).natDegree ≤ n
  | 0 => by rw [S, natDegree_ofNat]
  | 1 => by rw [S]; compute_degree
  | 2 => by rw [S]; compute_degree
  | j+3 => by
    have h₀ := deg_S j
    have h₁ := deg_S (j+1)
    have h₂ := deg_S (j+2)
    have hx : (X-3 : ℤ[X]).natDegree ≤ 1 := by compute_degree
    have hy : ((3:ℤ[X])*S (j+1)).natDegree ≤ j+1 := by
      refine natDegree_mul_le.trans ?_
      rw [natDegree_ofNat, zero_add]
      exact h₁
    have hz := natDegree_mul_le (p := (X-3:ℤ[X])) (q := S (j+2))
    rw [S]
    refine (natDegree_sub_le _ _).trans (max_le ?_ (by omega))
    exact (natDegree_sub_le _ _).trans (max_le (by omega) (by omega))

theorem deg_R (j : ℕ) : (R j).natDegree ≤ j+2 := by
  have h₀ := deg_S j
  have h₁ := deg_S (j+1)
  unfold R
  refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (by omega) ?_) (deg_S _)
  refine natDegree_mul_le.trans ?_
  rw [natDegree_ofNat]
  omega

variable {K : Type*} [Field K] {I a u v s : K}
def Root (t z : K) : Prop := z^3 = (t-3)*z^2 - 3*z - 1

theorem Root.diff (ha : Root I a) (hu : Root I u) (hne : a ≠ u) :
    a^2+a*u+u^2 = (I-3)*(a+u)-3 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  unfold Root at ha hu
  linear_combination ha - hu

structure Triple (t a u v : K) : Prop where
  first : Root t a
  second : Root t u
  third : Root t v
  ne₁ : a ≠ u
  ne₂ : a ≠ v
  ne₃ : u ≠ v

theorem Triple.sum (h : Triple I a u v) : a + u + v = I-3 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr h.ne₃)
  linear_combination h.first.diff h.second h.ne₁ - h.first.diff h.third h.ne₂

theorem Triple.pairs (h : Triple I a u v) : a*u+a*v+u*v = 3 := by
  linear_combination (u+v)*h.sum - h.second.diff h.third h.ne₃

theorem Triple.other (h : Triple I s⁻¹ u v) (hs : s ≠ 0) (hi : I = (1+s)^3/s) :
    u+v = s*(3+s) ∧ u*v = -s := by
  have h₁ : u+v = s*(3+s) := by
    have he := h.sum
    rw [hi] at he
    field_simp at he
    apply mul_left_cancel₀ hs
    linear_combination he
  refine ⟨h₁, ?_⟩
  have he := h.pairs
  rw [← mul_add, h₁, inv_mul_cancel_left₀ hs] at he
  linear_combination he

theorem Root.step (h : Root I a) (n : ℕ) :
    a^(n+3) = (I-3)*a^(n+2) - 3*a^(n+1) - a^n := by
  unfold Root at h
  rw [pow_add, h, pow_add, pow_succ]
  ring

theorem Triple.eval_S (h : Triple I a u v) :
    ∀ n, aeval I (S n) = a^n + u^n + v^n
  | 0 => by rw [S, map_ofNat]; ring
  | 1 => by rw [S, map_sub, aeval_X, map_ofNat, pow_one, pow_one, pow_one, h.sum]
  | 2 => by
    rw [S, map_sub, map_pow, map_sub, aeval_X, map_ofNat, map_ofNat, ← h.sum]
    linear_combination 2*h.pairs
  | n+3 => by
    rw [S, map_sub, map_sub, map_mul, map_mul, map_sub, aeval_X, map_ofNat,
      Triple.eval_S h (n+2), Triple.eval_S h (n+1), Triple.eval_S h n,
      h.first.step, h.second.step, h.third.step]
    ring

theorem Triple.eval_R (h : Triple I a u v) (n : ℕ) :
    aeval I (R n) = term n a + term n u + term n v := by
  rw [R, map_add, map_add, map_mul, map_ofNat, h.eval_S, h.eval_S, h.eval_S]
  unfold term
  simp only [pow_succ]
  ring

theorem Triple.trace (h : Triple I s⁻¹ u v) (hs : s ≠ 0) (hi : I = (1+s)^3/s)
    (n : ℕ) : aeval I (R n) = term n s⁻¹ + (1+s)^2 * aeval s (Q n) := by
  obtain ⟨ha, hp⟩ := h.other hs hi
  rw [h.eval_R, add_assoc, two_roots ha hp]

#print axioms deg_S
#print axioms deg_R
#print axioms Root.diff
#print axioms Triple.sum
#print axioms Triple.pairs
#print axioms Triple.other
#print axioms Root.step
#print axioms Triple.eval_S
#print axioms Triple.eval_R
#print axioms Triple.trace

end DyadicNine.NewtonTrace
end
