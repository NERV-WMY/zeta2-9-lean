module

public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
Integral polynomials for the two reciprocal roots in the level-two
cubic. The support and the leading coefficient follow from a recurrence.
-/

@[expose] public noncomputable section
namespace DyadicNine.BinaryTrace

open Polynomial

def Q : ℕ → ℤ[X]
  | 0 => C 2 + X * (C 4 + X)
  | 1 => X * (C 7 + X * (C 14 + X * (C 7 + X)))
  | j + 2 => X * ((C 3 + X) * Q (j+1) + Q j)

theorem step (j n : ℕ) :
    (Q (j+2)).coeff (n+1) =
      3 * (Q (j+1)).coeff n + (X * Q (j+1)).coeff n + (Q j).coeff n := by
  rw [Q, coeff_X_mul, coeff_add, add_mul, coeff_add, coeff_C_mul]

theorem low (j n : ℕ) (h : 2*n < j) : (Q j).coeff n = 0 := by
  induction j using Nat.twoStepInduction generalizing n with
  | zero => omega
  | one =>
    have : n = 0 := by omega
    rw [this, Q, coeff_X_mul_zero]
  | more j h₀ h₁ =>
    cases n with
    | zero => rw [Q, coeff_X_mul_zero]
    | succ n =>
      rw [step, h₀ n (by omega), h₁ n (by omega), mul_zero, zero_add, add_zero]
      cases n with
      | zero => exact coeff_X_mul_zero _
      | succ n => exact (coeff_X_mul _ _).trans (h₁ n (by omega))

theorem high (j : ℕ) : (Q j).natDegree ≤ 2*j+2 := by
  induction j using Nat.twoStepInduction with
  | zero => rw [Q]; compute_degree
  | one => rw [Q]; compute_degree
  | more j h₀ h₁ =>
    rw [Q]
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X]
    have ha := natDegree_add_le ((C (3:ℤ) + X) * Q (j+1)) (Q j)
    have hb := natDegree_mul_le (p := C (3:ℤ) + X) (q := Q (j+1))
    have hc : (C (3:ℤ) + X).natDegree ≤ 1 := by compute_degree
    omega

theorem support (j n : ℕ) (h : (Q j).coeff n ≠ 0) : j ≤ 2*n ∧ n ≤ 2*j+2 :=
  ⟨le_of_not_gt (fun h' => h (low j n h')), (le_natDegree_of_ne_zero h).trans (high j)⟩

theorem diagonal (n : ℕ) : (Q (2*n)).coeff n = 2 := by
  induction n with
  | zero => rw [Nat.mul_zero, Q, coeff_add, coeff_C_zero, coeff_X_mul_zero, add_zero]
  | succ n ih =>
    rw [Nat.mul_succ, step, ih, low (2*n+1) n (by omega), mul_zero, zero_add]
    have h : (X * Q (2*n+1)).coeff n = 0 := by
      cases n with
      | zero => exact coeff_X_mul_zero _
      | succ m => exact (coeff_X_mul _ _).trans (low _ _ (by omega))
    rw [h, zero_add]

variable {K : Type*} [Field K] {s u v : K}

def term (j : ℕ) (z : K) : K := (1+z)^2 * z^j

theorem term_step (h : u^2 = s*((3+s)*u+1)) (j : ℕ) :
    term (j+2) u = s*((3+s)*term (j+1) u + term j u) := by
  unfold term
  rw [pow_add, h, pow_succ]
  ring

theorem two_roots (ha : u+v = s*(3+s)) (hm : u*v = -s) (j : ℕ) :
    term j u + term j v = (1+s)^2 * aeval s (Q j) := by
  induction j using Nat.twoStepInduction with
  | zero =>
    have he : term 0 u + term 0 v = 2 + 2*(u+v) + (u+v)^2 - 2*(u*v) := by
      unfold term
      ring
    rw [he, ha, hm, Q]
    simp only [map_add, map_mul, aeval_X, map_ofNat]
    ring
  | one =>
    have he : term 1 u + term 1 v =
        (u+v) + 2*((u+v)^2-2*(u*v)) + (u+v)^3 - 3*(u*v)*(u+v) := by
      unfold term
      ring
    rw [he, ha, hm, Q]
    simp only [map_add, map_mul, aeval_X, map_ofNat]
    ring
  | more j h₀ h₁ =>
    have hu : u^2 = s*((3+s)*u+1) := by linear_combination u*ha - hm
    have hv : v^2 = s*((3+s)*v+1) := by linear_combination v*ha - hm
    rw [term_step hu, term_step hv, Q]
    simp only [map_mul, map_add, aeval_X, map_ofNat]
    linear_combination s * h₀ + s * (3+s) * h₁

#print axioms step
#print axioms low
#print axioms high
#print axioms support
#print axioms diagonal
#print axioms term_step
#print axioms two_roots

end DyadicNine.BinaryTrace
end
