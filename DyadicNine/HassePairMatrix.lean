module

public import DyadicNine.HassePairRows
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Choose

/-!
Reindex the retained matrix with the jet block first. Apply the row
expansions, preserving the homogeneous rows and modifying every other row
by its prescribed denominator factor and an element of their span.
-/

@[expose] public noncomputable section
namespace DyadicNine.HassePair

open DoubleParameter Finset Submodule Polynomial
set_option synthInstance.maxHeartbeats 175000
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

abbrev Index (d : ℕ) := Jets d ⊕ Alg d
def exchange (d : ℕ) : Index d ≃ Column d := Equiv.sumComm _ _

def reindexed (d : ℕ) (x : ℚ) (f : Column d → RowLabel) : Matrix (Index d) (Index d) ℚ :=
  (RowLabel.matrix d x f).submatrix (exchange d) (exchange d)

def fixed (d : ℕ) (f : Column d → RowLabel) : Set (Index d) :=
  {i | RowLabel.scale (f (exchange d i)) < 9}

def includeJet (d : ℕ) : Vector d →ₗ[ℚ] (Index d → ℚ) where
  toFun v := Sum.elim v 0
  map_add' v w := by funext i; cases i <;> simp
  map_smul' z v := by funext i; cases i <;> simp

def rowSpace (d : ℕ) (x : ℚ) (f : Column d → RowLabel) : Submodule ℚ (Vector d) :=
  (span ℚ ((reindexed d x f).row '' fixed d f)).comap (includeJet d)

variable {d p : ℕ} {x : ℚ} {f : Column d → RowLabel} {h : ℚ[X]}

theorem reindexed_det (d : ℕ) (x : ℚ) (f : Column d → RowLabel) :
    (reindexed d x f).det = (RowLabel.matrix d x f).det :=
  Matrix.det_submatrix_equiv_self _ _

theorem reindexed_count (d : ℕ) (f : Column d → RowLabel) (n : ℕ) :
    RowLabel.count d f n = (univ.filter (fun i => RowLabel.scale (f (exchange d i)) = n)).card := by
  simpa only [RowLabel.count, sum_boole, Nat.cast_id] using
    (Equiv.sum_comp (exchange d)
      (fun i => if RowLabel.scale (f i) = n then (1 : ℕ) else 0)).symm

theorem reindexed_span {v : Column d → ℚ}
    (hv : v ∈ span ℚ ((RowLabel.matrix d x f).row '' {j | RowLabel.scale (f j) < 9})) :
    (v ∘ exchange d) ∈ span ℚ ((reindexed d x f).row '' fixed d f) := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨j,hj,rfl⟩ := hv
    apply Submodule.subset_span
    refine ⟨(exchange d).symm j, ?_, ?_⟩
    · change RowLabel.scale (f (exchange d ((exchange d).symm j))) < 9
      rwa [Equiv.apply_symm_apply]
    funext i
    change RowLabel.matrix d x f (exchange d ((exchange d).symm j)) (exchange d i) = _
    rw [Equiv.apply_symm_apply]
    rfl
  | zero => exact zero_mem _
  | add _ _ _ _ hu hv => exact add_mem hu hv
  | smul a _ _ hu => exact Submodule.smul_mem _ a hu

theorem space_of_covered (hc : RowLabel.Covered d x f) : Space d (rowSpace d x f) := by
  intro n i hi
  have he : includeJet d (logRow d n i) = RowLabel.eval d x (.inr (n,i)) ∘ exchange d := by
    funext b
    cases b with
    | inl b => rfl
    | inr a => exact (log_alg_zero d x n i a).symm
  rw [rowSpace, Submodule.mem_comap, he]
  exact reindexed_span (hc n i hi)

theorem label_injective (hd : (RowLabel.matrix d x f).det ≠ 0) : Function.Injective f := by
  intro i j hij
  by_contra hne
  exact hd (Matrix.det_zero_of_row_eq hne (congrArg (RowLabel.eval d x) hij))

variable (F : Type*) [Field F] [Algebra ℚ[X] F] [IsFractionRing ℚ[X] F]
  [Algebra ℚ F] [IsScalarTower ℚ ℚ[X] F]

structure Expansion (d p : ℕ) (x : ℚ) (f : Column d → RowLabel) (h : ℚ[X]) where
  len : Index d → ℕ
  term : (i : Index d) → Fin (len i) → Piece d
  allowed : ∀ i k, Allowed F p h (f (exchange d i)) (term i k)
  total : ∀ i, let r := f (exchange d i)
    (∑ k, (term i k).jet) - (p : ℚ)^charge d p x r • onJets d x r ∈
      (if RowLabel.scale r < 9 then ⊥ else rowSpace d x f)

variable {F}

theorem expansion [CharZero F] (hp : p.Prime) (hp' : 11 ≤ p) (ht : OddRound.threshold d < p^2)
    (hl : LocalRows F d p h) (hf : ∀ i, RowLabel.Valid d (f i)) (hc : RowLabel.Covered d x f) :
    Nonempty (Expansion F d p x f h) := by
  have he := fun i : Index d => Split.label hp hp' ht hl (space_of_covered hc)
    (hf (exchange d i)) x
  unfold Split at he
  choose l w hw using he
  exact ⟨⟨l, w, fun i => (hw i).1, fun i => (hw i).2⟩⟩

namespace Expansion

variable (D : Expansion F d p x f h)

def rows : OddDet.Rows (Jets d) (Alg d) where
  scale i := RowLabel.scale (f (exchange d i))
  origin i := RowLabel.origin (f (exchange d i))
  alg i a := (p : ℚ)^charge d p x (f (exchange d i)) *
    RowLabel.eval d x (f (exchange d i)) (.inl a)
  len := D.len
  grade i k := (D.term i k).grade
  pick i k := (D.term i k).pick
  jet i k := (D.term i k).jet

theorem valid (hp : p.Prime) (ho : p ≠ 2) (hd : (RowLabel.matrix d x f).det ≠ 0) :
    D.rows.Valid d p (RowLabel.count d f) := by
  refine ⟨by simp [Jets], fun i => RowLabel.scale_le _, fun n _ => reindexed_count d f n,
    ?_, ?_, ?_, fun i k => (D.allowed i k).grade_le, fun i k => (D.allowed i k).hom,
    fun i k => (D.allowed i k).origin, fun i k => (D.allowed i k).valid,
    fun i k => (D.allowed i k).integral, common F d p h,
    fun i k _ hg _ => (D.allowed i k).multiple hg⟩
  · intro i j hi hj he
    exact (exchange d).injective (label_injective hd
      (RowLabel.origin_inj (r := f (exchange d i)) (q := f (exchange d j)) hi hj he))
  · intro i hi
    change RowLabel.scale (f (exchange d i)) < 9 at hi
    funext a
    change (p : ℚ)^charge d p x (f (exchange d i)) *
      RowLabel.eval d x (f (exchange d i)) (.inl a) = 0
    rcases hr : f (exchange d i) with b | ⟨n,k⟩
    · rw [hr] at hi
      exact (lt_irrefl 9 hi).elim
    rw [log_alg_zero, mul_zero]
  · intro i a
    exact local_mul hp (local_pow hp _) (algebraic_local hp ho x _ a)

theorem factors : D.rows.Factors (Hasse.packed F p h d) :=
  fun i k => (D.allowed i k).factors

theorem expense (i : Index d) : D.rows.expense d p x i = charge d p x (f (exchange d i)) := by
  have he : i ∈ D.rows.carriers d ↔ RowLabel.scale (f (exchange d i)) = 9 ∧
      (RowLabel.origin (f (exchange d i))).1 = false ∧
      OddRound.H d 0 ≤ (RowLabel.origin (f (exchange d i))).2 ∧
      (RowLabel.origin (f (exchange d i))).2 < OddRound.l₀ d := by
    rw [OddDet.Rows.carriers, Finset.mem_filter, and_iff_right (mem_univ i)]
    rfl
  rw [OddDet.Rows.expense]
  rcases hr : f (exchange d i) with ⟨s,k⟩ | ⟨n,k⟩
  · rw [hr] at he
    rw [charge, cost]
    by_cases hc : s = false ∧ OddRound.H d 0 ≤ k ∧ k < OddRound.l₀ d
    · rw [ite_eq_left (he.mpr ⟨rfl,hc⟩), ite_eq_left hc]
    rw [ite_eq_right (fun h => hc (he.mp h).2), ite_eq_right hc]
  rw [hr] at he
  exact ite_eq_right (fun h => n.isLt.ne (he.mp h).1)

theorem difference (i : Index d) :
    D.rows.matrix i - (p : ℚ)^D.rows.expense d p x i • reindexed d x f i =
      includeJet d ((∑ k, (D.term i k).jet) -
        (p : ℚ)^charge d p x (f (exchange d i)) • onJets d x (f (exchange d i))) := by
  rw [D.expense]
  funext j
  cases j with
  | inl b => rfl
  | inr a =>
    change (p : ℚ)^charge d p x (f (exchange d i)) *
      RowLabel.eval d x (f (exchange d i)) (.inl a) -
      (p : ℚ)^charge d p x (f (exchange d i)) *
      RowLabel.eval d x (f (exchange d i)) (.inl a) = 0
    exact sub_self _

theorem prepared : D.rows.Prepared (reindexed d x f) d p x := by
  constructor
  · intro i hi
    have he := D.total i
    dsimp only at he
    rw [ite_eq_left (show RowLabel.scale (f (exchange d i)) < 9 from hi),
      Submodule.mem_bot] at he
    have hd := D.difference i
    rw [he, map_zero, D.rows.expense_zero hi, pow_zero, one_smul, sub_eq_zero] at hd
    exact hd
  intro i hi
  rw [D.difference]
  have he := D.total i
  dsimp only at he
  rw [ite_eq_right (show ¬ RowLabel.scale (f (exchange d i)) < 9 from hi)] at he
  exact he

#print axioms reindexed_det
#print axioms reindexed_count
#print axioms reindexed_span
#print axioms space_of_covered
#print axioms label_injective
#print axioms expansion
#print axioms valid
#print axioms factors
#print axioms expense
#print axioms difference
#print axioms prepared

end Expansion
end DyadicNine.HassePair
end

