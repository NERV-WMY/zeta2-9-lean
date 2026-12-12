module

public import DyadicNine.CoordinateOrders
public import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Finite polynomial expansions at the positive cusp. Agreement through
a given exponent of a parameter of order two is tested by Laurent order.
-/

@[expose] public noncomputable section
namespace DyadicNine

open LevelTwo Polynomial
local notation "L" => LaurentSeries ℚ

theorem AtLeast.doubled {f : L} {n : ℤ} (h : AtLeast n f) :
    AtLeast (2*n) (dbl f) := by
  by_cases hz : f = 0
  · rw [hz, map_zero]
    exact .zero _
  have hf : ExactOrder f.order f := exactOrder_iff.mpr ⟨hz, rfl⟩
  exact hf.doubled.lower.mono (by have := hf.upper h; omega)

theorem AtLeast.remove_left {f g : L} {n m : ℤ}
    (h : AtLeast n (f*g)) (hf : ExactOrder m f) : AtLeast (n-m) g := by
  have hh := hf.inv.lower.mul h
  rw [inv_mul_cancel_left₀ hf.ne] at hh
  exact hh.mono (by omega)

theorem AtLeast.remove_right {f g : L} {n m : ℤ}
    (h : AtLeast n (f*g)) (hg : ExactOrder m g) : AtLeast (n-m) f := by
  rw [mul_comm] at h
  exact h.remove_left hg

namespace TraceExpansion

def cut (b : ℕ → ℚ) (N : ℕ) : ℚ[X] :=
  ∑ j ∈ Finset.range (N+1), C (b j) * X^j

def Expansion (c : ℚ) (b : ℕ → ℚ) : Prop :=
  ∀ N : ℕ, AtLeast ((N:ℤ)+1)
    (B^4 * shift c - (1+64*x)^2 * aeval x (cut b N))

theorem cut_coeff (b : ℕ → ℚ) {n N : ℕ} (h : n ≤ N) :
    (cut b N).coeff n = b n := by
  simp only [cut, finsetSum_coeff, C_mul_X_pow_eq_monomial, coeff_monomial,
    Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_iff, h, ↓reduceIte]

theorem eval_cut (b : ℕ → ℚ) (N : ℕ) (z : L) :
    aeval z (cut b N) =
      ∑ j ∈ Finset.range (N+1), algebraMap ℚ L (b j) * z^j := by
  simp only [cut, map_sum, map_mul, map_pow, aeval_C, aeval_X]

variable {z : L}

theorem eval_lower (hz : ExactOrder 2 z) (p : ℚ[X]) : AtLeast 0 (aeval z p) := by
  induction p using Polynomial.induction_on with
  | C c =>
    rw [aeval_C, LaurentSeries.algebraMap_apply]
    by_cases h : c = 0
    · rw [h, map_zero]
      exact .zero _
    exact (exactOrder_rat h).lower
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | monomial n c ih =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    exact (ih.mul hz.lower).mono (by omega)

theorem zero_coeff (hz : ExactOrder 2 z) (p : ℚ[X]) (h : AtLeast 1 (aeval z p)) :
    p.coeff 0 = 0 := by
  have ht := (eval_lower hz p.divX).mul hz.lower
  rw [← p.divX_mul_X_add, map_add, map_mul, aeval_X, aeval_C, LaurentSeries.algebraMap_apply] at h
  have hc := h.sub (ht.mono (by omega))
  rw [add_sub_cancel_left] at hc
  by_contra hn
  have := (exactOrder_rat hn).upper hc
  omega

theorem recover (hz : ExactOrder 2 z) (p : ℚ[X]) (n : ℕ)
    (h : AtLeast (2*(n:ℤ)+1) (aeval z p)) : p.coeff n = 0 := by
  induction n generalizing p with
  | zero => exact zero_coeff hz p (h.mono (by omega))
  | succ n ih =>
    have hp := zero_coeff hz p (h.mono (by omega))
    have he := p.divX_mul_X_add
    rw [hp, map_zero, add_zero] at he
    rw [← he, map_mul, aeval_X] at h
    rw [← coeff_divX]
    exact ih p.divX ((h.remove_right hz).mono (by omega))

theorem compare (hz : ExactOrder 2 z) (p q : ℚ[X]) (n : ℕ)
    (h : AtLeast (2*(n:ℤ)+1) (aeval z p - aeval z q)) : p.coeff n = q.coeff n := by
  rw [← map_sub] at h
  exact sub_eq_zero.mp ((coeff_sub p q n).symm.trans (recover hz _ n h))

end TraceExpansion

#print axioms AtLeast.doubled
#print axioms AtLeast.remove_left
#print axioms AtLeast.remove_right
#print axioms TraceExpansion.cut_coeff
#print axioms TraceExpansion.eval_cut
#print axioms TraceExpansion.eval_lower
#print axioms TraceExpansion.zero_coeff
#print axioms TraceExpansion.recover
#print axioms TraceExpansion.compare

end DyadicNine
end
