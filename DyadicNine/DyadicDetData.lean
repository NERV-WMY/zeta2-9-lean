module

public import DyadicNine.Retention
public import DyadicNine.JetTail
public import DyadicNine.OddDet

/-!
A finite two-stage expansion of the two cusp families on the jet
columns. Both families use the same source vector at a given degree.
-/

@[expose] public noncomputable section
namespace DyadicNine.DyadicDet

open DoubleParameter

abbrev Jet (d : ℕ) := Fin 9 × Fin d

def residual (d : ℕ) (s : ℚ) (e : Jet d → Retention.Algebraic d → ℚ)
    (r : RowLabel) (j : Jet d) : ℚ :=
  RowLabel.eval d s r (.inr j) - ∑ a, RowLabel.eval d s r (.inl a) * e j a

structure Expansion (d : ℕ) (s : ℚ) where
  elim : Jet d → Retention.Algebraic d → ℚ
  initial : ∀ a j, residual d s elim (Retention.first d a) j = 0
  terms : Bool → ℕ → Finset ℤ
  mult : Bool → ℕ → ℤ → ℚ
  sources : Finset ℕ
  weight : Bool → ℤ → ℕ → ℚ
  coeff : ℕ → Jet d → ℚ
  rows : ∀ b t, t < OddGrade.width d b → (b = false → 3*(d+12) ≤ t) →
    ∀ j, residual d s elim (.inl (b,t)) j =
      ∑ k ∈ terms b t, mult b t k * ∑ l ∈ sources, weight b k l * coeff l j
  above : ∀ b t k, k ∈ terms b t → (if b then -(d+12:ℤ) else 2*(d+12:ℤ)) < k
  integral : ∀ b t k, k ∈ terms b t → OddDet.AtLeast 2 0 (mult b t k)
  support : ∀ b k l, l ≤ d+12 → weight b k l = 0
  gain : ∀ b k l, (if b then -(d+12:ℤ) else 2*(d+12:ℤ)) < k →
    d+12 < l → l ∈ sources →
      OddDet.AtLeast 2 (8*k - (if b then 4 else 1) + 8*(l:ℤ)) (weight b k l)
  loss : ∀ l ∈ sources, ∀ j, OddDet.AtLeast 2 (-12 - (JetTail.loss (20*(d+12)):ℤ)) (coeff l j)

#print axioms Jet
#print axioms residual
#print axioms Expansion

end DyadicNine.DyadicDet
end
