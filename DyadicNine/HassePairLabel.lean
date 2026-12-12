module

public import DyadicNine.WindowParityBounds

/-!
The coefficient rows of the eleven windows. A label in the left summand
uses the ordinary cusp for false and the odd cusp for true. A label in the
right summand uses one of the nine divided logarithms.
-/

@[expose] public noncomputable section
namespace DyadicNine.DoubleParameter

abbrev RowLabel := (Bool × ℕ) ⊕ (Fin 9 × ℕ)

namespace RowLabel

open Finset Submodule
attribute [local instance] LevelTwo.charL diffL
set_option synthInstance.maxHeartbeats 175000
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

def eval (d : ℕ) (s : ℚ) : RowLabel → Column d → ℚ
  | .inl (false, t), b => (row₀ s (column d b)).coeff (2 * (start d + t))
  | .inl (true, t), b => (row₁ s (column d b)).coeff (2 * (start d + t) - 1)
  | .inr (u, t), b => (logs (column d b) u).coeff (2 * (start d + t))

def Valid (d : ℕ) : RowLabel → Prop
  | .inl (side, t) => t < OddGrade.width d side
  | .inr (u, t) => t < OddRound.H d u.val

def scale : RowLabel → ℕ
  | .inl _ => 9
  | .inr (u, _) => u.val

def origin : RowLabel → Bool × ℕ
  | .inl b => b
  | .inr _ => (false, 0)

def matrix (d : ℕ) (s : ℚ) (f : Column d → RowLabel) : Matrix (Column d) (Column d) ℚ :=
  Matrix.of fun i => eval d s (f i)

def count (d : ℕ) (f : Column d → RowLabel) (n : ℕ) : ℕ :=
  (univ.filter (fun i => scale (f i) = n)).card

def Covered (d : ℕ) (s : ℚ) (f : Column d → RowLabel) : Prop :=
  ∀ (u : Fin 9) (t : ℕ), t < OddRound.H d u.val →
    eval d s (.inr (u, t)) ∈ span ℚ ((matrix d s f).row '' {j | scale (f j) < 9})

theorem windowZero_iff (d : ℕ) (s : ℚ) (w : Column d → ℚ) :
    WindowZero d s (combination d w) ↔
      ∀ r : RowLabel, Valid d r → eval d s r ⬝ᵥ w = 0 := by
  rw [windowZero_iff_sums]
  constructor
  · rintro ⟨a, b, c⟩ (⟨_|_, t⟩ | ⟨u, t⟩) h
    · exact a t h
    · exact b t h
    · exact c u t h
  · exact fun h => ⟨fun t => h (.inl (false,t)), fun t => h (.inl (true,t)),
      fun u t => h (.inr (u,t))⟩

theorem scale_le (r : RowLabel) : scale r ≤ 9 := by
  rcases r with b | ⟨u, t⟩
  · exact le_rfl
  exact u.isLt.le

theorem origin_inj {r q : RowLabel} (hr : scale r = 9) (hq : scale q = 9)
    (he : origin r = origin q) : r = q := by
  rcases r with b | ⟨u, t⟩
  · rcases q with a | ⟨v, j⟩
    · exact congrArg Sum.inl he
    exact (v.isLt.ne hq).elim
  exact (u.isLt.ne hr).elim

theorem entry {d : ℕ} {r : RowLabel} (hr : Valid d r) (s : ℚ) (b : Column d) :
    DeltaIntegral.Entry d s (column d b) (eval d s r b) := by
  rcases r with ⟨_|_,t⟩ | ⟨u,t⟩
  · exact Or.inl ⟨t, hr, rfl⟩
  · exact Or.inr (Or.inl ⟨t, hr, rfl⟩)
  exact Or.inr (Or.inr ⟨u,t,hr,rfl⟩)

theorem det_bound {d p : ℕ} (s : ℚ) (f : Column d → RowLabel)
    (hf : ∀ i, Valid d (f i)) (hp : p.Prime) (ho : p ≠ 2) :
    OddRanges.DetBound d p s (matrix d s f).det :=
  DeltaIntegral.det_of_columns hp ho (matrix d s f) (column d) (column_card d).le
    column_valid (fun i b => entry (hf i) s b)

#print axioms windowZero_iff
#print axioms scale_le
#print axioms origin_inj
#print axioms entry
#print axioms det_bound

end DyadicNine.DoubleParameter.RowLabel
end

