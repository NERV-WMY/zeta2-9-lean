module

public import DyadicNine.ThirdMap
public import DyadicNine.CoordinateOrders
public import DyadicNine.DeltaIntegralRows
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Tactic.NormNum

/-!
Parity and initial orders on the concrete rational columns. The second
evaluation uses odd r-powers, while the first and logarithmic evaluations
use even powers, with q = r².
-/

@[expose] public noncomputable section
namespace DyadicNine.DoubleParameter

open LevelTwo LaurentSign Ramanujan
local notation "L" => LaurentSeries ℚ
attribute [local instance] LevelTwo.charL diffL
set_option synthInstance.maxHeartbeats 175000
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

abbrev Column (d : ℕ) := (Fin 3 × Fin (d+12)) ⊕ (Fin 9 × Fin d)

def column (d : ℕ) : Column d → V
  | .inl (a,k) => J^k.val • ((AdjoinRoot.root (CubicCover.cover J))^a.val, 0)
  | .inr (i,k) => J^k.val • nabla^[i.val] Y

def combination (d : ℕ) (w : Column d → ℚ) : V :=
  ∑ b, algebraMap ℚ base (w b) • column d b

def start (d : ℕ) : ℤ := -(d : ℤ) - 11

def logMap (u : Fin 9) : V →ₗ[base] L :=
  (LinearMap.proj u).comp logs

variable {d : ℕ} {f : L} {n : ℤ}

theorem column_card (d : ℕ) : Fintype.card (Column d) = 12 * d + 36 := by
  simp only [Column, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  omega

theorem column_valid (b : Column d) : DeltaIntegral.Column d (column d b) := by
  rcases b with ⟨a, k⟩ | ⟨i, k⟩
  · exact Or.inl ⟨a, by omega, k, k.isLt, rfl⟩
  exact Or.inr ⟨i, by omega, k, k.isLt, rfl⟩

theorem coeff_even_of_neg (hs : sign f = -f) (hn : Even n) : f.coeff n = 0 := by
  have h := coeff_sign f n
  rw [hs, HahnSeries.coeff_neg, hn.neg_one_zpow, one_mul] at h
  exact CharZero.eq_neg_self_iff.mp h.symm

theorem odd_lower (hs : sign f = -f) (hf : AtLeast (2*n-2) f) : AtLeast (2*n-1) f := by
  apply atLeast_iff.mpr
  intro m hm
  rcases Int.even_or_odd m with he | ho
  · exact coeff_even_of_neg hs he
  rw [Int.odd_iff] at ho
  exact hf.coeff (by omega)

theorem sign_row₁_orbit (s : ℚ) (i : ℕ) :
    sign (row₁ s (nabla^[i] Y)) = -row₁ s (nabla^[i] Y) := by
  induction i with
  | zero =>
    rw [Function.iterate_zero_apply, Y, DeltaIntegral.row₁_seed, b₄, oddShift,
      map_mul, map_pow, sign_dbl, map_div₀, map_ofNat, map_sub, sign_sign,
      ← neg_sub]
    simp only [div_eq_mul_inv, neg_mul, mul_neg]
  | succ i ih =>
    rw [Function.iterate_succ_apply', row₁_step, scaled, DeltaIntegral.H_eq, map_mul,
      sign_dbl, sign_half, ih, map_neg, mul_neg]

theorem sign_row₀_column (s : ℚ) (b : Column d) :
    sign (row₀ s (column d b)) = row₀ s (column d b) := by
  rcases b with ⟨a, k⟩ | ⟨i, k⟩
  · change sign (row₀ s (DeltaIntegral.algebraicColumn a.val k.val)) =
      row₀ s (DeltaIntegral.algebraicColumn a.val k.val)
    rw [DeltaIntegral.row₀_algebraic, sign_dbl]
  change sign (row₀ s (DeltaIntegral.jetColumn i.val k.val)) =
    row₀ s (DeltaIntegral.jetColumn i.val k.val)
  rw [DeltaIntegral.row₀_jet, sign_dbl]

theorem sign_row₁_column (s : ℚ) (b : Column d) :
    sign (row₁ s (column d b)) = -row₁ s (column d b) := by
  rcases b with ⟨a, k⟩ | ⟨i, k⟩
  · change sign (row₁ s (DeltaIntegral.algebraicColumn a.val k.val)) =
      -row₁ s (DeltaIntegral.algebraicColumn a.val k.val)
    rw [DeltaIntegral.row₁_algebraic, map_mul, map_pow, sign_dbl, map_sub,
      sign_sign, ← neg_sub, mul_neg]
  rw [column, map_smul, Algebra.smul_def, map_pow, map_J, map_mul, map_pow, sign_dbl,
    sign_row₁_orbit, mul_neg]

theorem sign_logs_column (b : Column d) (u : Fin 9) :
    sign (logs (column d b) u) = logs (column d b) u := by
  rcases b with ⟨a, k⟩ | ⟨i, k⟩
  · change sign (logs (DeltaIntegral.algebraicColumn a.val k.val) u) =
      logs (DeltaIntegral.algebraicColumn a.val k.val) u
    rw [DeltaIntegral.logs_algebraic, Pi.zero_apply, map_zero]
  change sign (logs (DeltaIntegral.jetColumn i.val k.val) u) =
    logs (DeltaIntegral.jetColumn i.val k.val) u
  obtain ⟨g, _, hg⟩ := DeltaIntegral.logs_jet i k u
  rw [← hg, sign_dbl]

theorem lower_row₀_orbit (s : ℚ) (i : ℕ) :
    AtLeast (-8 - 2 * (i : ℤ)) (row₀ s (nabla^[i] Y)) := by
  induction i with
  | zero =>
    rw [Function.iterate_zero_apply, Y, DeltaIntegral.row₀_seed, map_mul, map_pow]
    exact (ord_b₄.lower.mul (shift_order s).dbl_zero).mono (by omega)
  | succ i ih =>
    rw [Function.iterate_succ_apply', row₀_step, scaled]
    exact (ord_H.lower.mul ih.half).mono (by omega)

theorem lower_row₁_orbit (s : ℚ) (i : ℕ) :
    AtLeast (-8 - 2 * (i : ℤ)) (row₁ s (nabla^[i] Y)) := by
  induction i with
  | zero =>
    rw [Function.iterate_zero_apply, Y, DeltaIntegral.row₁_seed]
    have h : AtLeast 0 (oddShift s) :=
      ((shift_order s).sub (shift_order s).sign).div_nat (n := 2) (by decide)
    exact (ord_b₄.lower.mul h).mono (by omega)
  | succ i ih =>
    rw [Function.iterate_succ_apply', row₁_step, scaled]
    exact (ord_H.lower.mul ih.half).mono (by omega)

theorem lower_logs_orbit (i : ℕ) (u : Fin 9) :
    AtLeast (-8 - 2 * (i : ℤ)) (logs (nabla^[i] Y) u) := by
  induction i generalizing u with
  | zero =>
    change AtLeast (-8) (JetConnection.jet b₄ H z u.val (1 : Polynomial base))
    cases u.val with
    | zero =>
      rw [JetConnection.jet_zero, map_one, mul_one]
      exact ord_b₄.lower
    | succ m =>
      rw [DeltaIntegral.jet_one_zero]
      exact AtLeast.zero _
  | succ i ih =>
    rw [Function.iterate_succ_apply', logs_step, Pi.smul_apply, smul_eq_mul, JetSpan.step, Θ_half]
    have h : AtLeast (-8 - 2 * (i : ℤ)) (JetSpan.shift (logs (nabla^[i] Y)) u) := by
      unfold JetSpan.shift
      split
      · exact ih _
      exact AtLeast.zero _
    exact (ord_H.lower.mul ((ih u).half.add h)).mono (by omega)

theorem lower_row₀_column (s : ℚ) (b : Column d) :
    AtLeast (2 * start d) (row₀ s (column d b)) := by
  unfold start
  rcases b with ⟨a, k⟩ | ⟨i, k⟩
  · change AtLeast _ (row₀ s (DeltaIntegral.algebraicColumn a.val k.val))
    rw [DeltaIntegral.row₀_algebraic, map_mul, map_pow, map_pow, ← map_J]
    exact ((ord_J.pow k).mul (ord_x₀.pow a)).lower.mono (by omega)
  rw [column, map_smul, Algebra.smul_def, map_pow]
  exact ((ord_J.pow k).lower.mul (lower_row₀_orbit s i)).mono (by omega)

theorem lower_row₁_column (s : ℚ) (b : Column d) :
    AtLeast (2 * start d - 1) (row₁ s (column d b)) := by
  apply odd_lower (sign_row₁_column s b)
  unfold start
  rcases b with ⟨a, k⟩ | ⟨i, k⟩
  · change AtLeast _ (row₁ s (DeltaIntegral.algebraicColumn a.val k.val))
    rw [DeltaIntegral.row₁_algebraic, ← map_J]
    have h := (ord_x₁.pow a).lower
    exact ((ord_J.pow k).lower.mul (h.sign.sub h)).mono (by omega)
  rw [column, map_smul, Algebra.smul_def, map_pow]
  exact ((ord_J.pow k).lower.mul (lower_row₁_orbit s i)).mono (by omega)

theorem lower_logs_column (b : Column d) (u : Fin 9) :
    AtLeast (2 * start d) (logs (column d b) u) := by
  unfold start
  rcases b with ⟨a, k⟩ | ⟨i, k⟩
  · change AtLeast _ (logs (DeltaIntegral.algebraicColumn a.val k.val) u)
    rw [DeltaIntegral.logs_algebraic, Pi.zero_apply]
    exact AtLeast.zero _
  rw [column, map_smul, Pi.smul_apply, Algebra.smul_def, map_pow]
  exact ((ord_J.pow k).lower.mul (lower_logs_orbit i u)).mono (by omega)

theorem lower_extra_column (b : Column d) :
    AtLeast (2 * start d - 2) (extra (column d b)) := by
  unfold start
  rcases b with ⟨a, k⟩ | ⟨i, k⟩
  · rw [column, map_smul, Algebra.smul_def, map_pow]
    change AtLeast _ ((algebraMap base L J)^k.val *
      σ₁ ((AdjoinRoot.root (CubicCover.cover J))^a.val))
    rw [map_pow σ₁, root₁]
    exact ((ord_J.pow k).mul (ord_x₁.pow a)).lower.mono (by omega)
  rw [column, map_smul, Y_extra _ (by omega), smul_zero]
  exact AtLeast.zero _

#print axioms Column
#print axioms column
#print axioms combination
#print axioms start
#print axioms logMap
#print axioms column_card
#print axioms column_valid
#print axioms coeff_even_of_neg
#print axioms odd_lower
#print axioms sign_row₁_orbit
#print axioms sign_row₀_column
#print axioms sign_row₁_column
#print axioms sign_logs_column
#print axioms lower_row₀_orbit
#print axioms lower_row₁_orbit
#print axioms lower_logs_orbit
#print axioms lower_row₀_column
#print axioms lower_row₁_column
#print axioms lower_logs_column
#print axioms lower_extra_column

end DyadicNine.DoubleParameter
end
