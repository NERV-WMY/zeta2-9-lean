module

public import DyadicNine.RiccatiField
public import DyadicNine.LevelTwo
public import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
There is no rational section of the cubic level-two cover.
At j = 0 both the value and the first derivative of a cube
vanish if its base vanishes.
-/

@[expose] public noncomputable section
namespace DyadicNine.CubicCover

open Polynomial IntermediateField

theorem obstruction {A B : ℚ[X]} (hc : IsCoprime A B)
    (h : (B + 256*A)^3 = X * (A*B^2)) : False := by
  have h₀ := congrArg (eval 0) h
  simp only [eval_pow, eval_mul, eval_X, zero_mul] at h₀
  have he : eval 0 (B + 256*A) = 0 := eq_zero_of_pow_eq_zero h₀
  have hd := congrArg (eval 0) (congrArg derivative h)
  rw [derivative_pow, derivative_mul, derivative_X] at hd
  simp only [eval_mul, eval_pow, he, eval_add, eval_X, zero_mul, mul_zero,
    one_mul, add_zero, Nat.reduceSub, zero_pow (by decide : 2 ≠ 0)] at hd
  have e : eval 0 B + 256*eval 0 A = 0 := by
    simpa only [eval_add, eval_mul, eval_ofNat] using he
  have hA : eval 0 A = 0 := by
    rcases mul_eq_zero.mp hd.symm with hz | hz
    · exact hz
    · have hB : eval 0 B = 0 := eq_zero_of_pow_eq_zero hz
      rw [hB, zero_add] at e
      exact (mul_eq_zero.mp e).resolve_left (by norm_num)
  have hB : eval 0 B = 0 := by simpa only [hA, mul_zero, add_zero] using e
  obtain ⟨u, v, huv⟩ := hc
  have hc₀ := congrArg (eval 0) huv
  simp only [eval_add, eval_mul, eval_one, hA, hB, mul_zero, add_zero] at hc₀
  exact zero_ne_one hc₀

variable {L : Type*} [Field L] [CharZero L] {j : L}

theorem no_section (hj : Transcendental ℚ j) {x : L} (hx : x ∈ adjoin ℚ {j}) :
    (1+256*x)^3 ≠ j*x := by
  intro he
  obtain ⟨A, B, hc, _, h⟩ := Riccati.exists_reduced hx
  apply obstruction hc
  apply transcendental_iff_injective.mp hj
  simp only [map_pow, map_add, map_mul, map_ofNat, aeval_X]
  rw [← h]
  linear_combination (aeval j B)^3 * he

variable {K : Type*} [Field K]

def cover (J : K) : K[X] := (1 + C 256*X)^3 - C J*X

theorem root_iff (J x : K) : IsRoot (cover J) x ↔ (1+256*x)^3 = J*x := by
  simp only [IsRoot, cover, eval_sub, eval_pow, eval_add, eval_mul, eval_C, eval_one,
    eval_X, sub_eq_zero]

theorem from_Z {J x : K} (hx : x ≠ 0) (hz : LevelTwo.Z x = J) :
    IsRoot (cover J) x := (root_iff J x).mpr ((div_eq_iff hx).mp hz)

theorem cover_degree [CharZero K] (J : K) : (cover J).natDegree = 3 := by
  have hs : (1 + C (256:K)*X).natDegree = 1 := by
    rw [natDegree_add_eq_right_of_natDegree_lt, natDegree_C_mul_X _ (by norm_num)]
    rw [natDegree_C_mul_X _ (by norm_num), natDegree_one]
    decide
  have ht : (C J * X).natDegree ≤ 1 := by
    simpa only [natDegree_C, natDegree_X, zero_add] using natDegree_mul_le (p := C J) (q := X)
  rw [cover, natDegree_sub_eq_left_of_natDegree_lt, natDegree_pow, hs, mul_one]
  rw [natDegree_pow, hs, mul_one]
  exact lt_of_le_of_lt ht (by decide)

theorem irreducible [CharZero K] [Algebra K L] (J : K) (hj : Transcendental ℚ j)
    (hJ : algebraMap K L J = j) (hk : ∀ t : K, algebraMap K L t ∈ adjoin ℚ {j}) :
    Irreducible (cover J) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [cover_degree, Finset.mem_Icc]
    decide
  intro t ht
  have he := congrArg (algebraMap K L) ((root_iff J t).mp ht)
  rw [map_pow, map_add, map_one, map_mul, map_ofNat, map_mul, hJ] at he
  exact no_section hj (hk t) he

#print axioms obstruction
#print axioms no_section
#print axioms root_iff
#print axioms from_Z
#print axioms cover_degree
#print axioms irreducible

end DyadicNine.CubicCover
end
