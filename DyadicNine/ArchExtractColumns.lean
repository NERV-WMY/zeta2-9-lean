module

public import DyadicNine.ArchExtract

/-!
The three types of row evaluations use eleven linear maps. A degree
zero representative at d = 1 exists for each of the twelve families.
The formal series at a general column is its fixed representative
times the indicated power of the doubled modular coordinate.
-/

@[expose] public noncomputable section
namespace DyadicNine.Arch

open DoubleParameter Retention LaurentSign LevelTwo
local notation "L" => LaurentSeries ℚ
attribute [local instance] LevelTwo.charL DoubleParameter.diffL
set_option synthInstance.maxHeartbeats 175000
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

def seedColumn : Family → Column 1
  | .inl a => .inl (a,0)
  | .inr a => .inr (a,0)

def evaluate (x : ℚ) : Block → V →ₗ[base] L
  | .inl false => row₀ x
  | .inl true => row₁ x
  | .inr u => logMap u

def rawRow (x : ℚ) (b : Block) (a : Family) : L :=
  evaluate x b (column 1 (seedColumn a))

def side : Block → Bool
  | .inl v => v
  | .inr _ => false

variable {d : ℕ}

theorem family_seed (a : Family) : family (seedColumn a) = a := by cases a <;> rfl

theorem degree_seed (a : Family) : degree (seedColumn a) = 0 := by cases a <;> rfl

theorem raw_left (x : ℚ) (b : Block) (a : Fin 3) :
    rawRow x b (.inl a) = evaluate x b
      ((AdjoinRoot.root (CubicCover.cover J))^a.val, 0) := by
  simp [rawRow, seedColumn, column]

theorem raw_right (x : ℚ) (b : Block) (a : Fin 9) :
    rawRow x b (.inr a) = evaluate x b (nabla^[a.val] Y) := by
  simp [rawRow, seedColumn, column]

theorem factor_column (x : ℚ) (b : Block) (j : Column d) :
    evaluate x b (column d j) = (dbl Ramanujan.j)^degree j * rawRow x b (family j) := by
  rcases j with ⟨a,k⟩ | ⟨a,k⟩ <;>
    simp only [column, map_smul, Algebra.smul_def, map_pow, map_J, degree, family, raw_left, raw_right]

theorem row_start (x : ℚ) (b : Block) (j : Column d) :
    AtLeast (exponent d (side b) 0) (evaluate x b (column d j)) := by
  rcases b with (_|_) | u
  · simpa only [side, exponent, Nat.cast_zero, add_zero, Bool.false_eq_true, ↓reduceIte] using!
      lower_row₀_column x j
  · simpa only [side, exponent, Nat.cast_zero, add_zero, ↓reduceIte] using! lower_row₁_column x j
  · simpa only [side, exponent, Nat.cast_zero, add_zero, Bool.false_eq_true, ↓reduceIte] using!
      lower_logs_column j u

theorem row_parity (x : ℚ) (b : Block) (j : Column d) (i : ℤ)
    (hi : i % 2 ≠ (if side b then 1 else 0)) : (evaluate x b (column d j)).coeff i = 0 := by
  rcases b with (_|_) | u
  · change i % 2 ≠ 0 at hi
    exact coeff_odd_of_fixed (sign_row₀_column x j) (Int.odd_iff.mpr (by omega))
  · change i % 2 ≠ 1 at hi
    exact coeff_even_of_neg (sign_row₁_column x j) (by rw [Int.even_iff]; omega)
  · change i % 2 ≠ 0 at hi
    exact coeff_odd_of_fixed (sign_logs_column j u) (Int.odd_iff.mpr (by omega))

theorem row_index (x : ℚ) (b : Block) (j : Column d) (n : ℕ) :
    RowLabel.eval d x (offset b n) j =
      (evaluate x b (column d j)).coeff (exponent d (side b) n) := by
  rcases b with (_|_) | u <;> rfl

theorem extract_column (x : ℚ) (b : Block) (j : Column d)
    {q r v : ℂ} (hr : r ≠ 0) (he : r^2 = q)
    (hs : HasSum (fun i : ℤ => ((evaluate x b (column d j)).coeff i : ℂ) * r^i) v) :
    HasSum (fun n : ℕ => (RowLabel.eval d x (offset b n) j : ℂ) * q^n)
      (q^(d+11) * (if side b then r else 1) * v) := by
  simp only [row_index]
  exact extract_at _ _ _ (row_start x b j) (row_parity x b j) hr he hs

#print axioms family_seed
#print axioms degree_seed
#print axioms raw_left
#print axioms raw_right
#print axioms factor_column
#print axioms row_start
#print axioms row_parity
#print axioms row_index
#print axioms extract_column

end DyadicNine.Arch
end

