module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.Data.Fintype.Sort
public import Mathlib.Data.Finset.Max

/-!
Selecting independent rows in a prescribed order and certifying the
span of every prefix. The labels need no order instance of their own.
-/

@[expose] public noncomputable section
namespace DyadicNine.Retention

open Submodule

variable {α β κ : Type*} [LinearOrder κ] (row : α → β → ℚ) (key : α → κ)

def pivots : Set α :=
  {a | row a ∉ span ℚ (row '' {b | key b < key a})}

theorem independent_subset (hk : Function.Injective key) (s : Finset α)
    (hs : (s : Set α) ⊆ pivots row key) : LinearIndepOn ℚ row (s : Set α) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h | h
    · rw [h, Finset.coe_empty]
      exact linearIndepOn_empty _ _
    obtain ⟨a, ha, hm⟩ := s.exists_max_image key h
    have hi := ih (s.erase a) (Finset.erase_ssubset ha)
      (fun _ b => hs (Finset.mem_of_mem_erase b))
    rw [← Finset.insert_erase ha, Finset.coe_insert]
    apply hi.insert
    intro hx
    apply hs ha
    refine span_mono ?_ hx
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨hn, hb⟩ := Finset.mem_erase.mp hb
    exact ⟨b, lt_of_le_of_ne (hm _ hb) (fun he => hn (hk he)), rfl⟩

variable [Fintype α]

theorem independent (hk : Function.Injective key) :
    LinearIndepOn ℚ row (pivots row key) := by
  classical
  let s := Finset.univ.filter (fun a => a ∈ pivots row key)
  have he : (s : Set α) = pivots row key := by ext; simp [s]
  exact he ▸ independent_subset row key hk s he.le

theorem prefix_span (a : α) :
    row a ∈ span ℚ (row '' {b | b ∈ pivots row key ∧ key b ≤ key a}) := by
  classical
  let U := span ℚ (row '' {b | b ∈ pivots row key ∧ key b ≤ key a})
  let bad := Finset.univ.filter (fun b => key b ≤ key a ∧ row b ∉ U)
  by_contra h
  obtain ⟨b, hb, hm⟩ := bad.exists_min_image key
    ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, h⟩⟩
  obtain ⟨hle, hbad⟩ := (Finset.mem_filter.mp hb).2
  by_cases hkeep : b ∈ pivots row key
  · exact hbad (subset_span ⟨b, ⟨hkeep, hle⟩, rfl⟩)
  have hin : row b ∈ span ℚ (row '' {j | key j < key b}) := not_not.mp hkeep
  apply hbad
  refine (span_le.mpr ?_ : span ℚ (row '' {j | key j < key b}) ≤ U) hin
  rintro _ ⟨j, (hj : key j < key b), rfl⟩
  by_contra hn
  exact hj.not_ge (hm j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.le.trans hle, hn⟩))

theorem span_pivots :
    span ℚ (Set.range fun a : pivots row key => row a.val) = span ℚ (Set.range row) := by
  apply le_antisymm
  · apply span_mono
    rintro _ ⟨a, rfl⟩
    exact ⟨a.val, rfl⟩
  apply span_le.mpr
  rintro _ ⟨a, rfl⟩
  refine span_mono ?_ (prefix_span row key a)
  rintro _ ⟨b, hb, rfl⟩
  exact ⟨⟨b, hb.1⟩, rfl⟩

variable [Fintype β]

omit [Fintype α] in
theorem matrix_injective {M : Matrix α β ℚ} (h : ∀ x, M.mulVec x = 0 → x = 0) :
    Function.Injective M.mulVec :=
  LinearMap.ker_eq_bot.mp (Matrix.ker_mulVecLin_eq_bot_iff.mpr h)

theorem pivot_count [Fintype (pivots row key)] (hk : Function.Injective key)
    (h : ∀ x : β → ℚ, (∀ a, row a ⬝ᵥ x = 0) → x = 0) :
    Fintype.card (pivots row key) = Fintype.card β := by
  let M : Matrix α β ℚ := Matrix.of row
  let N : Matrix (pivots row key) β ℚ := Matrix.of fun a => row a.val
  have hn : LinearIndependent ℚ N.row := independent row key hk
  have hm : LinearIndependent ℚ M.transpose.row := by
    rw [Matrix.row_transpose, ← Matrix.mulVec_injective_iff]
    exact matrix_injective fun x hx => h x (fun a => congrFun hx a)
  have hspan : span ℚ (Set.range N.row) = span ℚ (Set.range M.row) := span_pivots row key
  rw [← hn.rank_matrix, ← hm.rank_matrix, Matrix.rank_transpose,
    Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row, hspan]

theorem select_ordered {n : ℕ} (pos : β ≃ Fin n) (hk : Function.Injective key)
    (h : ∀ x : β → ℚ, (∀ a, row a ⬝ᵥ x = 0) → x = 0) :
    ∃ f : β → α, Function.Injective f ∧
      (∀ a, a ∈ Set.range f ↔ a ∈ pivots row key) ∧
      (∀ i j, pos i < pos j ↔ key (f i) < key (f j)) ∧
      LinearIndependent ℚ (fun i => row (f i)) ∧
      (∀ a, row a ∈ span ℚ ((fun i => row (f i)) '' {i | key (f i) ≤ key a})) := by
  classical
  let P := pivots row key
  let : LinearOrder P := LinearOrder.lift' (fun a : P => key a.val)
    (fun _ _ e => Subtype.ext (hk e))
  have hc : Fintype.card P = n :=
    (pivot_count row key hk h).trans ((Fintype.card_congr pos).trans (Fintype.card_fin n))
  let ord := monoEquivOfFin P hc
  let e : β ≃ P := pos.trans ord.toEquiv
  let f : β → α := fun i => (e i).val
  refine ⟨f, Subtype.val_injective.comp e.injective, ?_, ?_, ?_, ?_⟩
  · intro a
    constructor
    · rintro ⟨i, rfl⟩
      exact (e i).property
    intro ha
    obtain ⟨i, hi⟩ := e.surjective ⟨a, ha⟩
    exact ⟨i, congrArg Subtype.val hi⟩
  · intro i j
    exact (ord.lt_iff_lt (x := pos i) (y := pos j)).symm
  · exact (independent row key hk).linearIndependent.comp e e.injective
  intro a
  refine span_mono ?_ (prefix_span row key a)
  rintro _ ⟨b, hb, rfl⟩
  obtain ⟨i, hi⟩ := e.surjective ⟨b, hb.1⟩
  have he : f i = b := congrArg Subtype.val hi
  exact ⟨i, show key (f i) ≤ key a by rw [he]; exact hb.2, congrArg row he⟩

#print axioms pivots
#print axioms independent_subset
#print axioms independent
#print axioms prefix_span
#print axioms span_pivots
#print axioms matrix_injective
#print axioms pivot_count
#print axioms select_ordered

end DyadicNine.Retention
end
