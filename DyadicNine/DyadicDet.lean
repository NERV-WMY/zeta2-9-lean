module

public import DyadicNine.DyadicDetExpand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
The retained determinant itself satisfies the numerical two-adic
lower bound for every sufficiently large degree, assuming the
finite two-step row expansion.
-/

@[expose] public noncomputable section
namespace DyadicNine.DyadicDet

open Finset DoubleParameter RowLabel Filter

set_option maxHeartbeats 900000
set_option maxRecDepth 4096

variable {d : ℕ} {s : ℚ} {f : Column d → RowLabel}

def tailRows (f : Column d → RowLabel) (i : Jet d) : RowLabel := f (.inr i)

theorem ready (h : Retention.Certificate d s f) : Ready d (tailRows f) := by
  intro i b t he
  change f (.inr i) = .inl (b,t) at he
  have hv := h.valid (.inr i)
  rw [he, Valid] at hv
  refine ⟨hv, ?_⟩
  rintro rfl
  by_contra! hn
  let k : Fin (3*(d+12)) := ⟨t, hn⟩
  have hr := h.initial (finProdFinEquiv.symm k)
  rw [Retention.first, Equiv.apply_symm_apply] at hr
  have heq := h.injective (hr.trans he.symm)
  contradiction

theorem number_side (h : Retention.Certificate d s f) (b : Bool) :
    Retention.number d f (.inl b) =
      (if b then 0 else 3*(d+12)) + (side (tailRows f) b).card := by
  let w := fun i => if Retention.block (f i) = .inl b then (1:ℕ) else 0
  have hN : Retention.number d f (.inl b) = ∑ i, w i := by
    simp [w, Retention.number]
  have ht : ∑ i : Jet d, w (.inr i) = (side (tailRows f) b).card :=
    Finset.sum_boole (R := ℕ) (fun i => Retention.block (tailRows f i) = .inl b) univ
  rw [hN, Fintype.sum_sum_type, ht]
  cases b <;> simp [w, h.initial, Retention.first, Retention.block]

theorem counts (h : Retention.Certificate d s f) :
    3*d ≤ 2*(side (tailRows f) false).card + 262 ∧
    11*d ≤ 5*(side (tailRows f) true).card + 475 ∧
    (side (tailRows f) false).card + (side (tailRows f) true).card ≤ 9*d := by
  have ha := (h.number_bounds (.inl false)).2
  have ho := (h.number_bounds (.inl true)).2
  rw [number_side h] at ha ho
  simp only [Retention.width, OddGrade.width, OddRound.l₀, OddRound.l₁, OddRound.window,
    Bool.false_eq_true, ↓reduceIte] at ha ho
  refine ⟨by omega, by omega, ?_⟩
  rw [← card_cusps]
  simpa [Jet] using card_le_univ (cusps (tailRows f))

theorem factor (h : Retention.Certificate d s f) (E : Expansion d s) :
    (matrix d s f).det = (algebraicMinor d s).det * (reduced E (tailRows f)).det := by
  let C : Matrix (Jet d) (Retention.Algebraic d) ℚ :=
    Matrix.of fun i a => eval d s (tailRows f i) (.inl a)
  let T : Matrix (Retention.Algebraic d) (Jet d) ℚ := Matrix.of fun a j => E.elim j a
  let D := reduced E (tailRows f)
  have he : matrix d s f = Matrix.fromBlocks (algebraicMinor d s) 0 C D *
      Matrix.fromBlocks 1 T 0 1 := by
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, add_zero]
    ext i j
    rcases i with a | i <;> rcases j with b | j
    · exact congrArg (fun A => A a b) h.initial_minor
    · change eval d s (f (.inl a)) (.inr j) = (algebraicMinor d s * T) a j
      rw [h.initial, Matrix.mul_apply]
      exact sub_eq_zero.mp (E.initial a j)
    · rfl
    change eval d s (tailRows f i) (.inr j) = (C*T) i j + D i j
    rw [add_comm ((C*T) i j) (D i j)]
    exact (sub_add_cancel (eval d s (tailRows f i) (.inr j)) ((C*T) i j)).symm
  rw [he, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, Matrix.det_one, mul_one, mul_one]

theorem algebraic_valuation (d : ℕ) (s : ℚ) :
    padicValRat 2 (algebraicMinor d s).det = algebraicBound d := by
  have hab (x : ℚ) : padicValRat 2 |x| = padicValRat 2 x := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h, padicValRat.neg]
  have htwo : padicValRat 2 2 = 1 := by
    simpa using padicValRat.self (show 1 < 2 by decide)
  rw [← hab, abs_det_algebraicMinor, padicValRat.pow, htwo, mul_one,
    show d+12-1 = d+11 by omega]
  simp [algebraicBound]

theorem valuation (h : Retention.Certificate d s f) (E : Expansion d s) :
    algebraicBound d + jetBound d (side (tailRows f) false).card (side (tailRows f) true).card ≤
      padicValRat 2 (matrix d s f).det := by
  have hb := reduced_bound E (tailRows f) (ready h)
  have ha : OddDet.AtLeast 2 (algebraicBound d) (algebraicMinor d s).det :=
    fun _ => (algebraic_valuation d s).ge
  have he := OddDet.AtLeast.mul Nat.prime_two ha hb
  rw [← factor h E] at he
  exact he h.det_ne

theorem numerical (hd : 100000000 ≤ d) (h : Retention.Certificate d s f) (E : Expansion d s) :
    143.119 * (d:ℝ)^2 ≤ (padicValRat 2 (matrix d s f).det : ℝ) := by
  obtain ⟨h₁,h₂,hs⟩ := counts h
  have hz : 143119*(d:ℤ)^2 ≤ 1000 * padicValRat 2 (matrix d s f).det :=
    (leading hd h₁ h₂ hs).trans
      (mul_le_mul_of_nonneg_left (valuation h E) (by norm_num))
  have hr : 143119*(d:ℝ)^2 ≤ 1000 * (padicValRat 2 (matrix d s f).det:ℝ) := by
    exact_mod_cast hz
  linarith only [hr]

theorem eventual : ∀ᶠ d : ℕ in atTop, ∀ s f, Retention.Certificate d s f → Expansion d s →
    143.119 * (d:ℝ)^2 ≤ (padicValRat 2 (matrix d s f).det : ℝ) :=
  (eventually_ge_atTop 100000000).mono fun _ hd _ _ => numerical hd

#print axioms tailRows
#print axioms ready
#print axioms number_side
#print axioms counts
#print axioms factor
#print axioms algebraic_valuation
#print axioms valuation
#print axioms numerical
#print axioms eventual

end DyadicNine.DyadicDet
end
