module

public import DyadicNine.OddDet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Covered terms and fixed denominator rows

Independent pivot restrictions remove the algebraic pivots from a span
relation. Adding rational combinations of the remaining fixed rows
preserves the determinant. Only uncovered ordinary offsets may require
a further prime power to clear the fixed denominator.
-/

@[expose] public noncomputable section

namespace DyadicNine.OddDet

open Finset Matrix Submodule DyadicNine.OddRound

/-- The algebraic projection vanishes on the homogeneous rows. A vector
in their span plus the initial pivots that also projects to zero already
lies in the homogeneous span. -/
theorem remove_pivots {V W ι : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] (π : V →ₗ[ℚ] W) (U : Submodule ℚ V) (pivot : ι → V)
    (hU : U ≤ LinearMap.ker π) (hi : LinearIndependent ℚ (π ∘ pivot)) {x : V}
    (hx : x ∈ U ⊔ span ℚ (Set.range pivot)) (hz : π x = 0) : x ∈ U := by
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
  have hu' := LinearMap.mem_ker.mp (hU hu)
  rw [map_add, hu', zero_add] at hz
  have h0 := Submodule.range_ker_disjoint hi
  have hv' : v = 0 := by
    rw [← Submodule.mem_bot (R := ℚ), ← h0.eq_bot]
    exact ⟨hv, LinearMap.mem_ker.mpr hz⟩
  rwa [hv', add_zero]

section Span

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem det_zero_of_update_span (M : Matrix ι ι ℚ) {S : Set ι} {i : ι}
    (hi : i ∉ S) {v : ι → ℚ} (hv : v ∈ span ℚ (M.row '' S)) :
    (M.updateRow i v).det = 0 := by
  induction hv using Submodule.span_induction with
  | mem v h =>
    obtain ⟨k, hk, rfl⟩ := h
    exact Matrix.det_updateRow_eq_zero (M := M) (show k ≠ i from fun h => hi (h ▸ hk))
  | zero => exact Matrix.det_eq_zero_of_row_eq_zero i (fun j => by simp)
  | add _ _ _ _ hx hy => rw [Matrix.det_updateRow_add, hx, hy, add_zero]
  | smul _ _ _ hx => rw [Matrix.det_updateRow_smul, hx, mul_zero]

/-- The additions may have arbitrary rational coefficients. -/
theorem det_eq_of_span (A B : Matrix ι ι ℚ) (S : Set ι)
    (fixed : ∀ i ∈ S, B i = A i)
    (changed : ∀ i ∉ S, B i - A i ∈ span ℚ (A.row '' S)) : B.det = A.det := by
  let M (T : Finset ι) : Matrix ι ι ℚ := Matrix.of fun i => if i ∈ T then B i else A i
  have he (T : Finset ι) : (M T).det = A.det := by
    induction T using Finset.induction_on with
    | empty =>
      have h : M ∅ = A := by ext; simp [M]
      rw [h]
    | @insert i T hi ih =>
      have hrow : M T i = A i := by
        change (if i ∈ T then B i else A i) = A i
        exact ite_eq_right hi
      have hv : ((M T).updateRow i (B i - A i)).det = 0 := by
        by_cases h : i ∈ S
        · rw [fixed i h, sub_self]
          exact Matrix.det_eq_zero_of_row_eq_zero i (fun j => by simp)
        have hS : (M T).row '' S = A.row '' S := by
          apply Set.image_congr
          intro k hk
          change (if k ∈ T then B k else A k) = A k
          simp [fixed k hk]
        apply det_zero_of_update_span (M T) h
        rw [hS]
        exact changed i h
      have hm : M (insert i T) = (M T).updateRow i (M T i + (B i - A i)) := by
        ext j k
        by_cases hj : j = i
        · subst j
          rw [Matrix.updateRow_self, hrow, add_comm, sub_add_cancel]
          simp [M]
        rw [Matrix.updateRow_ne hj]
        simp [M, hj]
      rw [hm, Matrix.det_updateRow_add, Matrix.updateRow_eq_self, hv, add_zero, ih]
  have h : M univ = B := by ext; simp [M]
  rw [← h]
  exact he univ

end Span

namespace Rows

variable {J E : Type*} [Fintype J] [Fintype E] {d p : ℕ} {r : ℕ → ℕ}
  (R : Rows J E)

def homogeneous : Set (J ⊕ E) := {i | R.scale i < 9}

def carriers (d : ℕ) : Finset (J ⊕ E) :=
  univ.filter fun i => R.scale i = 9 ∧ (R.origin i).1 = false ∧
    H d 0 ≤ (R.origin i).2 ∧ (R.origin i).2 < l₀ d

theorem carriers_le (hv : R.Valid d p r) :
    (R.carriers d).card ≤ l₀ d - H d 0 := by
  rw [← Nat.card_Ico]
  apply card_le_card_of_injOn (fun i => (R.origin i).2)
  · intro i hi
    exact mem_Ico.mpr (mem_filter.mp hi).2.2.2
  intro i hi k hk he
  obtain ⟨si, ci, _⟩ := (mem_filter.mp hi).2
  obtain ⟨sk, ck, _⟩ := (mem_filter.mp hk).2
  exact hv.origins i k si sk (Prod.ext (ci.trans ck.symm) he)

theorem carriers_bound (hv : R.Valid d p r) :
    ((R.carriers d).card : ℝ) ≤ 17 / 5 * (d : ℝ) + 1 := by
  have hu := (window_bounds 90 d).2
  have hl := (H_bounds d 0).1
  norm_num [OddProfile.u] at hu hl
  rcases le_total (H d 0) (l₀ d) with h | h
  · have hc : ((R.carriers d).card : ℝ) + H d 0 ≤ l₀ d := by
      exact_mod_cast (show (R.carriers d).card + H d 0 ≤ l₀ d by
        have := R.carriers_le hv
        omega)
    unfold l₀ at hc
    linarith only [hu, hl, hc]
  have hz : (R.carriers d).card = 0 := by
    have := R.carriers_le hv
    omega
  rw [hz, Nat.cast_zero]
  exact add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg d)) (by norm_num)

variable [DecidableEq J] [DecidableEq E]

def expense (d p : ℕ) (c : ℚ) (i : J ⊕ E) : ℕ :=
  if i ∈ R.carriers d then c.den.factorization p else 0

theorem expense_bound (hv : R.Valid d p r) (c : ℚ) :
    ((∑ i, R.expense d p c i : ℕ) : ℝ) ≤ OddSum.denLoss c d p := by
  unfold expense OddSum.denLoss
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, smul_eq_mul,
    Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (R.carriers_bound hv) (Nat.cast_nonneg _)

theorem expense_zero {i : J ⊕ E} (hi : i ∈ R.homogeneous) (d p : ℕ) (c : ℚ) :
    R.expense d p c i = 0 := by
  have h : i ∉ R.carriers d :=
    fun he => (show R.scale i < 9 from hi).ne (mem_filter.mp he).2.1
  exact ite_eq_right h

/-- The rational correction on each original row is in the span of the
fixed homogeneous rows. Only the remaining ordinary offsets are scaled. -/
structure Prepared (A : Matrix (J ⊕ E) (J ⊕ E) ℚ) (d p : ℕ) (c : ℚ) : Prop where
  fixed : ∀ i ∈ R.homogeneous, R.matrix i = A i
  changed : ∀ i ∉ R.homogeneous,
    R.matrix i - (p : ℚ) ^ R.expense d p c i • A i ∈ span ℚ (A.row '' R.homogeneous)

variable {A : Matrix (J ⊕ E) (J ⊕ E) ℚ} {c : ℚ}

theorem det_prepared (he : R.Prepared A d p c) :
    R.matrix.det = (p : ℚ) ^ (∑ i, R.expense d p c i) * A.det := by
  let w := fun i => (p : ℚ) ^ R.expense d p c i
  let B := Matrix.of fun i j => w i * A i j
  have hb (i) (hi : i ∈ R.homogeneous) : B i = A i := by
    funext j
    simp [B, w, R.expense_zero hi]
  have hs : B.row '' R.homogeneous = A.row '' R.homogeneous :=
    Set.image_congr fun i hi => hb i hi
  have h : R.matrix.det = B.det := by
    apply det_eq_of_span B R.matrix R.homogeneous
    · exact fun i hi => (he.fixed i hi).trans (hb i hi).symm
    · intro i hi
      rw [hs]
      exact he.changed i hi
  rw [h, Matrix.det_mul_column w A]
  unfold w
  rw [prod_pow_eq_pow_sum]

theorem adjusted_le (hp : p.Prime) (hv : R.Valid d p r) (he : R.Prepared A d p c)
    (hA : A.det ≠ 0) (ho : AtLeast p (-F4 d p r) R.matrix.det) :
    -(padicValRat p A.det : ℝ) - OddSum.denLoss c d p ≤ F4 d p r := by
  refine (sub_le_sub le_rfl (R.expense_bound hv c)).trans ?_
  exact_mod_cast loss_of_cleared hp hA ho (Or.inl (R.det_prepared he))

theorem middle_of_rows (hp : p.Prime) (ho : Odd p) (hd : 0 < d) (hr : Retained d r)
    (hv : R.Valid d p r) (he : R.Prepared A d p c) (hA : A.det ≠ 0)
    (h : AtLeast p (-F4 d p r) R.matrix.det) :
    -(padicValRat p A.det : ℝ) - OddSum.denLoss c d p ≤
      d * OddProfile.Ψ ((p : ℝ) / d) + 783 :=
  middle_of_F4 hd ho hr (R.adjusted_le hp hv he hA h)

open Polynomial

variable {F : Type*} [Field F] [Algebra ℚ F] [Algebra ℚ[X] F]
  [IsFractionRing ℚ[X] F] [IsScalarTower ℚ ℚ[X] F]

theorem adjusted_le_of_jets (hp : p.Prime) (hv : R.Valid d p r)
    (he : R.Prepared A d p c) (hA : A.det ≠ 0)
    {f : ℕ → (J → ℚ) →ₗ[ℚ] F} (hf : R.Factors f) {g h : ℚ[X]}
    (hc : IsCoprime g h) (hh : h ≠ 0) (hg : g.natDegree ≤ h.natDegree + 1)
    (hdeg : h.natDegree = p / 12) (a : ℕ → F) (ha : ∀ i < 9, a i ≠ 0)
    (hrow : ∀ v, ∃ P : ℚ[X][X], Pole.Bounded P 8 (d + 8) ∧
      ∀ i < 9, f i v = a i * Pole.jet F g h P i) :
    -(padicValRat p A.det : ℝ) - OddSum.denLoss c d p ≤ F4 d p r :=
  R.adjusted_le hp hv he hA (R.order_of_jets hp hv hf hc hh hg hdeg a ha hrow)

end Rows

#print axioms remove_pivots
#print axioms det_zero_of_update_span
#print axioms det_eq_of_span
#print axioms Rows.carriers_le
#print axioms Rows.carriers_bound
#print axioms Rows.expense_bound
#print axioms Rows.expense_zero
#print axioms Rows.det_prepared
#print axioms Rows.adjusted_le
#print axioms Rows.middle_of_rows
#print axioms Rows.adjusted_le_of_jets

end DyadicNine.OddDet
