module

public import DyadicNine.TracePolynomials
import Mathlib.Tactic.NormNum

/-!
Uniform two-adic bound for every coefficient of the one polynomial
shared by the two cusp families after all derivatives and shifts.
-/

@[expose] public noncomputable section
namespace DyadicNine.FiniteTrace

open Polynomial TraceTail NewtonTrace

def CoeffBound (a : ℤ) (p : ℚ[X]) : Prop := ∀ n : ℕ, V2 a (p.coeff n)

def delta (p : ℚ[X]) : ℚ[X] := X * (X-1728) * derivative p

def jetSource (b : ℕ → ℚ) (N i k : ℕ) : ℚ[X] :=
  X^k * delta^[i] (source b N)

def cost (N : ℕ) : ℤ := -12 - (JetTail.loss N : ℤ)

variable {a t : ℤ} {p q : ℚ[X]}

theorem CoeffBound.mul (hp : CoeffBound a p) (hq : CoeffBound t q) :
    CoeffBound (a+t) (p*q) := by
  intro n
  rw [coeff_mul]
  exact OddDet.AtLeast.sum Nat.prime_two fun i _ =>
    OddDet.AtLeast.mul Nat.prime_two (hp i.1) (hq i.2)

theorem CoeffBound.int (p : ℤ[X]) : CoeffBound 0 (p.map (Int.castRingHom ℚ)) := by
  intro n
  rw [coeff_map]
  exact OddDet.AtLeast.intCast 2 (p.coeff n)

theorem CoeffBound.left (hp : CoeffBound 0 p) (hq : CoeffBound t q) :
    CoeffBound t (p*q) := by
  simpa only [zero_add] using hp.mul hq

theorem integral_T : CoeffBound 0 (X * (X-1728)) := by
  have h := CoeffBound.int (X * (X-1728))
  rw [Polynomial.map_mul, Polynomial.map_sub, map_X, Polynomial.map_ofNat] at h
  exact h

theorem CoeffBound.diff (hp : CoeffBound a p) : CoeffBound a (derivative p) := by
  intro n
  rw [coeff_derivative]
  have hc : V2 0 ((n:ℚ)+1) := by
    simpa only [Int.cast_add, Int.cast_natCast, Int.cast_one] using
      OddDet.AtLeast.intCast 2 ((n:ℤ)+1)
  exact (OddDet.AtLeast.mul Nat.prime_two (hp (n+1)) hc).mono (by omega)

theorem CoeffBound.iterate (hp : CoeffBound a p) (i : ℕ) : CoeffBound a (delta^[i] p) := by
  induction i with
  | zero => exact hp
  | succ i hi =>
    rw [Function.iterate_succ_apply']
    exact integral_T.left hi.diff

theorem loss_mono {m n : ℕ} (hmn : m ≤ n) : JetTail.loss m ≤ JetTail.loss n := by
  exact JetTail.loss_growth (d := 0) (a := 1) (b := 1) (by decide) (by omega) (by decide)

theorem inv_order (n : ℕ) : V2 (-8*(n:ℤ)) ((1/256 : ℚ)^n) := by
  intro _
  rw [padicValRat.pow, padicValRat.div one_ne_zero (by norm_num), v256,
    padicValRat.one]
  omega

theorem source_term_bound {b : ℕ → ℚ} (hb : ∀ i : ℕ, V2 (8*(i:ℤ)+4-JetTail.loss i) (mass b i))
    {i N : ℕ} (hi : i ≤ N) :
    CoeffBound (cost N) (C (mass b i) * dilate (1/256) (R i)) := by
  intro n
  rw [coeff_C_mul, dilate_coeff]
  by_cases hn : (R i).coeff n = 0
  · rw [hn, Int.cast_zero, zero_mul, mul_zero]
    exact OddDet.AtLeast.zero _ _
  have hl := (le_natDegree_of_ne_zero hn).trans (deg_R i)
  have h := OddDet.AtLeast.mul Nat.prime_two (hb i)
    (OddDet.AtLeast.mul Nat.prime_two (OddDet.AtLeast.intCast 2 ((R i).coeff n)) (inv_order n))
  have h' := loss_mono hi
  exact h.mono (by unfold cost; omega)

theorem source_bound {b : ℕ → ℚ} (hb : ∀ i : ℕ, V2 (8*(i:ℤ)+4-JetTail.loss i) (mass b i))
    (N : ℕ) : CoeffBound (cost N) (source b N) := by
  rw [source, pow_two]
  apply (integral_T.left integral_T).left
  intro n
  rw [finsetSum_coeff]
  apply OddDet.AtLeast.sum Nat.prime_two
  intro i hi
  exact source_term_bound hb (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) n

theorem jet_bound {b : ℕ → ℚ} (hb : ∀ i : ℕ, V2 (8*(i:ℤ)+4-JetTail.loss i) (mass b i))
    (N i k : ℕ) : CoeffBound (cost N) (jetSource b N i k) := by
  have h : CoeffBound 0 (X^k) := by
    have h := CoeffBound.int (X^k)
    rw [Polynomial.map_pow, map_X] at h
    exact h
  exact h.left ((source_bound hb N).iterate i)

#print axioms CoeffBound.mul
#print axioms CoeffBound.int
#print axioms CoeffBound.left
#print axioms integral_T
#print axioms CoeffBound.diff
#print axioms CoeffBound.iterate
#print axioms loss_mono
#print axioms inv_order
#print axioms source_term_bound
#print axioms source_bound
#print axioms jet_bound

end DyadicNine.FiniteTrace
end
