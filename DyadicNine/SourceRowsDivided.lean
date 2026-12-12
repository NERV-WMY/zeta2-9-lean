module

public import DyadicNine.SourceRowsHigh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
A bound for the lowest exponent of the divided difference on the two
roots at infinity. Multiplication by a fixed power of s clears every
negative exponent in the low part.
-/

@[expose] public noncomputable section
namespace DyadicNine.SourceRows

open LevelTwo LaurentSign DoubleParameter Polynomial
local notation "L" => LaurentSeries ℚ

def u : L := 256*dual x
def v : L := 256*sign (dual x)

theorem u_ne : u ≠ 0 := mul_ne_zero (by let := LevelTwo.charL; norm_num) dual_ne

theorem v_ne : v ≠ 0 := mul_ne_zero (by let := LevelTwo.charL; norm_num) ord_x₂.ne

theorem diff_ne : u-v ≠ 0 := by
  rw [u, v, ← mul_sub]
  let := LevelTwo.charL
  exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr sign_dual.symm)

theorem reciprocal_pair : u⁻¹+v⁻¹ = scaledX*(3+scaledX) ∧ u⁻¹*v⁻¹ = -scaledX :=
  actual_triple.other scaledX_ne scaledJ

theorem pair_prod : u*v = -scaledX⁻¹ := by
  apply inv_injective
  rw [mul_inv, reciprocal_pair.2, show (-scaledX⁻¹)⁻¹ = -((scaledX⁻¹)⁻¹) from inv_neg, inv_inv]

theorem pair_sum : u+v = -(3+scaledX) := by
  have hu := u_ne
  have hv := v_ne
  have hs := scaledX_ne
  calc
    _ = (u⁻¹+v⁻¹)*(u*v) := by field_simp; ring
    _ = _ := by rw [reciprocal_pair.1, pair_prod]; field_simp

abbrev poly : Subalgebra ℤ L := (aeval scaledX : ℤ[X] →ₐ[ℤ] L).range

theorem s_mem : scaledX ∈ poly := ⟨X, aeval_X scaledX⟩

def divided (a b : L) (n : ℕ) := (a^n-b^n)/(u-v)

theorem divided_zero (a b : L) : divided a b 0 = 0 := by simp [divided]

theorem divided_step (a b : L) (n : ℕ) :
    divided a b (n+2) = (a+b)*divided a b (n+1) - (a*b)*divided a b n := by
  unfold divided
  ring

theorem positive_mem (n m : ℕ) (hn : n ≤ 2*m+2) :
    scaledX^m * divided u v n ∈ poly := by
  induction n using Nat.twoStepInduction generalizing m with
  | zero =>
    rw [divided_zero, mul_zero]
    exact zero_mem _
  | one =>
    rw [divided, pow_one, pow_one, div_self diff_ne, mul_one]
    exact pow_mem s_mem _
  | more n h₀ h₁ =>
    rw [divided_step, pair_sum, pair_prod, neg_mul scaledX⁻¹, sub_neg_eq_add, mul_add,
      mul_left_comm (scaledX^m) (-(3+scaledX))]
    apply add_mem (mul_mem (neg_mem (add_mem (ofNat_mem _ _) s_mem)) (h₁ m (by omega)))
    cases m with
    | zero =>
      rw [show n = 0 by omega, divided_zero, mul_zero, mul_zero]
      exact zero_mem _
    | succ m =>
      rw [pow_succ, mul_assoc, mul_inv_cancel_left₀ scaledX_ne]
      exact h₀ m (by omega)

theorem negative_mem (n : ℕ) : divided u⁻¹ v⁻¹ n ∈ poly := by
  induction n using Nat.twoStepInduction with
  | zero => rw [divided_zero]; exact zero_mem _
  | one =>
    have hu := u_ne
    have hv := v_ne
    have h : u⁻¹-v⁻¹ = scaledX*(u-v) := by
      rw [show scaledX = -(u⁻¹*v⁻¹) by rw [reciprocal_pair.2, neg_neg]]
      field_simp
      ring
    rw [divided, pow_one, pow_one, h, mul_div_cancel_right₀ _ diff_ne]
    exact s_mem
  | more n h₀ h₁ =>
    rw [divided_step, reciprocal_pair.1, reciprocal_pair.2]
    exact sub_mem (mul_mem (mul_mem s_mem (add_mem (ofNat_mem _ _) s_mem)) h₁)
      (mul_mem (neg_mem s_mem) h₀)

theorem divided_mem (m : ℕ) (n : ℤ) (hn : n ≤ 2*m+2) :
    scaledX^m * ((u^n-v^n)/(u-v)) ∈ poly := by
  cases n with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast] at hn
    rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast]
    exact positive_mem n m (by omega)
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow]
    exact mul_mem (pow_mem s_mem _) (negative_mem _)

#print axioms u_ne
#print axioms v_ne
#print axioms diff_ne
#print axioms reciprocal_pair
#print axioms pair_prod
#print axioms pair_sum
#print axioms s_mem
#print axioms divided_zero
#print axioms divided_step
#print axioms positive_mem
#print axioms negative_mem
#print axioms divided_mem

end DyadicNine.SourceRows
end
