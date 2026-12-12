module

public import Mathlib.FieldTheory.Differential.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Algebra.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
An upper exponent bound for Laurent polynomials. At an invertible
coordinate z, exponent at most n means z^n times a polynomial in z⁻¹.
-/

@[expose] public noncomputable section
namespace DyadicNine

open Polynomial Differential

variable {K : Type*} [Field K] [CharZero K]

def Upper (z : K) (n : ℕ) (x : K) : Prop := ∃ p : ℚ[X], x = z^n * aeval z⁻¹ p

namespace Upper

variable {z x y : K} {m n : ℕ}

theorem rat (z : K) (a : ℚ) : Upper z 0 (algebraMap ℚ K a) :=
  ⟨C a, by rw [pow_zero, one_mul, aeval_C]⟩

theorem nat (z : K) (a : ℕ) : Upper z 0 (a:K) := by
  simpa only [map_natCast] using rat z (a:ℚ)

theorem zero (z : K) (n : ℕ) : Upper z n 0 := ⟨0, by rw [map_zero, mul_zero]⟩

theorem one (z : K) : Upper z 0 1 := ⟨1, by rw [pow_zero, map_one, mul_one]⟩

theorem self (z : K) : Upper z 1 z := ⟨1, by rw [pow_one, map_one, mul_one]⟩

theorem inverse (z : K) : Upper z 0 z⁻¹ := ⟨X, by rw [pow_zero, one_mul, aeval_X]⟩

theorem add (hx : Upper z n x) (hy : Upper z n y) : Upper z n (x+y) := by
  obtain ⟨p, rfl⟩ := hx
  obtain ⟨q, rfl⟩ := hy
  exact ⟨p+q, by rw [map_add, mul_add]⟩

theorem sub (hx : Upper z n x) (hy : Upper z n y) : Upper z n (x-y) := by
  obtain ⟨p, rfl⟩ := hx
  obtain ⟨q, rfl⟩ := hy
  exact ⟨p-q, by rw [map_sub, mul_sub]⟩

theorem mul (hx : Upper z m x) (hy : Upper z n y) : Upper z (m+n) (x*y) := by
  obtain ⟨p, rfl⟩ := hx
  obtain ⟨q, rfl⟩ := hy
  exact ⟨p*q, by rw [map_mul, pow_add, mul_mul_mul_comm]⟩

theorem pow (hx : Upper z n x) (i : ℕ) : Upper z (n*i) (x^i) := by
  obtain ⟨p, rfl⟩ := hx
  exact ⟨p^i, by rw [map_pow, pow_mul, mul_pow]⟩

theorem mul_left (hx : Upper z 0 x) (hy : Upper z n y) : Upper z n (x*y) := by
  simpa only [zero_add] using hx.mul hy

theorem sum {ι : Type*} {s : Finset ι} {f : ι → K} (h : ∀ i ∈ s, Upper z n (f i)) :
    Upper z n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero _ _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem mono (hx : Upper z m x) (hz : z ≠ 0) (hmn : m ≤ n) : Upper z n x := by
  obtain ⟨p, rfl⟩ := hx
  refine ⟨X^(n-m) * p, ?_⟩
  rw [map_mul, map_pow, aeval_X, ← mul_assoc, inv_pow,
    ← pow_sub₀ _ hz (by omega), Nat.sub_sub_self hmn]

theorem zpow (hz : z ≠ 0) (k : ℤ) (hk : k ≤ n) : Upper z n (z^k) := by
  refine ⟨X^((n:ℤ)-k).toNat, ?_⟩
  rw [map_pow, aeval_X, ← zpow_natCast, ← zpow_natCast, Int.toNat_of_nonneg (by omega),
    inv_zpow, ← zpow_neg, ← zpow_add₀ hz, show (n:ℤ) + -((n:ℤ)-k) = k by omega]

variable [Differential K]

theorem deriv_rat (a : ℚ) : (algebraMap ℚ K a)′ = 0 := by
  rw [eq_ratCast, Rat.cast_def, Derivation.leibniz_div, Derivation.map_natCast,
    Derivation.map_intCast, smul_zero, smul_zero, sub_zero, smul_zero]

theorem deriv_mul (hx : Upper z m x) (hx' : Upper z (m+2) x′)
    (hy : Upper z n y) (hy' : Upper z (n+2) y′) : Upper z (m+n+2) (x*y)′ := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have h := hx.mul hy'
  have k := hy.mul hx'
  rw [← Nat.add_assoc] at h
  rw [← Nat.add_assoc, Nat.add_comm n m] at k
  exact h.add k

theorem deriv_power (hd : Upper z 3 z′) (n : ℕ) : Upper z (n+2) (z^n)′ := by
  induction n with
  | zero => rw [pow_zero, Derivation.map_one_eq_zero]; exact zero _ _
  | succ n ih =>
    rw [pow_succ]
    have hn : Upper z n (z^n) := by simpa using (self z).pow n
    exact deriv_mul hn ih (self z) hd

theorem deriv_inverse (hz : z ≠ 0) (hd : Upper z 3 z′) : Upper z 2 (z⁻¹)′ := by
  obtain ⟨p, hp⟩ := hd
  refine ⟨-(X*p), ?_⟩
  rw [Derivation.leibniz_inv, smul_eq_mul, hp, map_neg, map_mul, aeval_X]
  field_simp

omit [Differential K] in
theorem eval_inverse (z : K) (p : ℚ[X]) : Upper z 0 (aeval z⁻¹ p) :=
  ⟨p, by rw [pow_zero, one_mul]⟩

theorem deriv_eval (hz : z ≠ 0) (hd : Upper z 3 z′) (p : ℚ[X]) :
    Upper z 2 (aeval z⁻¹ p)′ := by
  induction p using Polynomial.induction_on with
  | C c => rw [aeval_C, deriv_rat]; exact zero _ _
  | add p q hp hq => rw [map_add, map_add]; exact hp.add hq
  | monomial n c ih =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    exact deriv_mul (eval_inverse z _) ih (inverse z) (deriv_inverse hz hd)

theorem deriv (hx : Upper z n x) (hz : z ≠ 0) (hd : Upper z 3 z′) :
    Upper z (n+2) x′ := by
  obtain ⟨p, rfl⟩ := hx
  have hn : Upper z n (z^n) := by simpa using (self z).pow n
  exact deriv_mul hn (deriv_power hd n) (eval_inverse z p) (deriv_eval hz hd p)

theorem iterate (hx : Upper z n x) (hz : z ≠ 0) (hd : Upper z 3 z′) (i : ℕ) :
    Upper z (n+2*i) ((Differential.deriv : Derivation ℤ K K)^[i] x) := by
  induction i with
  | zero => exact hx
  | succ i ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, Function.iterate_succ_apply']
    exact ih.deriv hz hd

#print axioms rat
#print axioms nat
#print axioms zero
#print axioms one
#print axioms self
#print axioms inverse
#print axioms add
#print axioms sub
#print axioms mul
#print axioms pow
#print axioms mul_left
#print axioms sum
#print axioms mono
#print axioms zpow
#print axioms deriv_rat
#print axioms deriv_mul
#print axioms deriv_power
#print axioms deriv_inverse
#print axioms eval_inverse
#print axioms deriv_eval
#print axioms deriv
#print axioms iterate

end Upper
end DyadicNine
end
