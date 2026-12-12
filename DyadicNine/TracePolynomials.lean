module

public import DyadicNine.TraceTail
public import DyadicNine.NewtonTrace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
One finite polynomial in j and its two complementary Laurent parts.
The coefficient of the ordinary part is the finite recurrence sum.
-/

@[expose] public noncomputable section
namespace DyadicNine.FiniteTrace

open Polynomial TraceTail NewtonTrace BinaryTrace

def dilate (t : ℚ) (p : ℤ[X]) : ℚ[X] :=
  (p.map (Int.castRingHom ℚ)).comp (C t * X)

theorem comp_scale_coeff (t : ℚ) (p : ℚ[X]) (n : ℕ) :
    (p.comp (C t * X)).coeff n = p.coeff n * t^n := by
  induction p using Polynomial.induction_on generalizing n with
  | C c =>
    rw [C_comp]
    cases n with
    | zero => rw [pow_zero, mul_one]
    | succ n => rw [coeff_C_of_ne_zero (Nat.succ_ne_zero _), zero_mul]
  | add p q hp hq => rw [add_comp, coeff_add, coeff_add, hp, hq, add_mul]
  | monomial k c ih =>
    rw [pow_succ, ← mul_assoc, mul_comp, X_comp, mul_left_comm _ (C t)]
    cases n with
    | zero => rw [coeff_C_mul, coeff_mul_X_zero, coeff_mul_X_zero, mul_zero, zero_mul]
    | succ n => rw [coeff_C_mul, coeff_mul_X, coeff_mul_X, ih, pow_succ]; ring

theorem dilate_coeff (t : ℚ) (p : ℤ[X]) (n : ℕ) :
    (dilate t p).coeff n = (p.coeff n : ℚ) * t^n := by
  rw [dilate, comp_scale_coeff, coeff_map]
  rfl

def pos (b : ℕ → ℚ) (N : ℕ) : ℚ[X] :=
  ∑ j ∈ Finset.range (N+1), C (mass b j/2) * dilate 256 (Q j)

def source (b : ℕ → ℚ) (N : ℕ) : ℚ[X] :=
  (X * (X - 1728))^2 *
    ∑ j ∈ Finset.range (N+1), C (mass b j) * dilate (1/256) (R j)

theorem pos_coeff (b : ℕ → ℚ) (N n : ℕ) :
    (pos b N).coeff n = ∑ j ∈ Finset.range (N+1), link b n j := by
  rw [pos, finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_C_mul, dilate_coeff, link]
  ring

variable {K : Type*} [Field K] [Algebra ℚ K]

theorem eval_dilate (z : K) (t : ℚ) (p : ℤ[X]) :
    aeval z (dilate t p) = aeval (algebraMap ℚ K t * z) p := by
  rw [dilate, aeval_comp, map_mul, aeval_C, aeval_X]
  exact (aeval_eq_aeval_map (φ := Int.castRingHom ℚ) (Subsingleton.elim _ _) p _).symm

def piece (b : ℕ → ℚ) (N : ℕ) (j z : K) : K :=
  (j * (j-1728))^2 * ∑ i ∈ Finset.range (N+1), algebraMap ℚ K (mass b i) * term i z

theorem eval_source (b : ℕ → ℚ) (N : ℕ) (j : K) :
    aeval j (source b N) = (j*(j-1728))^2 *
      ∑ i ∈ Finset.range (N+1), algebraMap ℚ K (mass b i) * aeval (j/256) (R i) := by
  simp only [source, map_mul, map_pow, map_sub, map_sum, map_ofNat, aeval_X, aeval_C,
    eval_dilate, one_div, map_inv₀, inv_mul_eq_div]

theorem eval_triple (b : ℕ → ℚ) (N : ℕ) {j a u v : K} (h : Triple (j/256) a u v) :
    aeval j (source b N) = piece b N j a + piece b N j u + piece b N j v := by
  rw [eval_source]
  simp only [h.eval_R, mul_add, Finset.sum_add_distrib, piece]

theorem eval_pos (b : ℕ → ℚ) (N : ℕ) (z : K) :
    aeval z (pos b N) = ∑ i ∈ Finset.range (N+1),
      algebraMap ℚ K (mass b i)/2 * aeval (256*z) (Q i) := by
  simp only [pos, map_sum, map_mul, aeval_C, eval_dilate, map_div₀, map_ofNat]

variable [CharZero K]

theorem eval_pair (b : ℕ → ℚ) (N : ℕ) {j z u v : K}
    (h : Triple (j/256) (256*z)⁻¹ u v) (hz : 256*z ≠ 0)
    (hi : j/256 = (1+256*z)^3/(256*z)) :
    piece b N j u + piece b N j v =
      2*((j*(j-1728))^2 * (1+256*z)^2 * aeval z (pos b N)) := by
  obtain ⟨ha, hp⟩ := h.other hz hi
  rw [piece, piece, eval_pos, ← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_add, two_roots ha hp]
  ring

#print axioms comp_scale_coeff
#print axioms dilate_coeff
#print axioms pos_coeff
#print axioms eval_dilate
#print axioms eval_source
#print axioms eval_triple
#print axioms eval_pos
#print axioms eval_pair

end DyadicNine.FiniteTrace
end
