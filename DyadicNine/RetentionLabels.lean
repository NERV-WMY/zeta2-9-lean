module

public import DyadicNine.HassePairLabel
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.SplitIfs

/-!
A finite enumeration of precisely the legal coefficient labels.
The column index also enumerates the retained rows, in block order.
-/

@[expose] public noncomputable section
namespace DyadicNine.Retention

open DoubleParameter
open DoubleParameter.RowLabel
open OddRound (l₀ l₁)
open Finset

variable {d : ℕ} {f : Column d → RowLabel} {r t : RowLabel}

abbrev Algebraic (d : ℕ) := Fin 3 × Fin (d+12)
abbrev Slot (d : ℕ) := Fin (l₀ d) ⊕ Fin (l₁ d) ⊕ (Σ u : Fin 9, Fin (OddRound.H d u.val))

def position (d : ℕ) : Column d ≃ Fin (3*(d+12)+9*d) :=
  (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv

def first (d : ℕ) (i : Algebraic d) : RowLabel :=
  .inl (false, (finProdFinEquiv i).val)

def label (d : ℕ) : Slot d → RowLabel
  | .inl t => .inl (false, t.val)
  | .inr (.inl t) => .inl (true, t.val)
  | .inr (.inr ⟨u,t⟩) => .inr (u, t.val)

def key (d : ℕ) : RowLabel → ℕ ×ₗ ℕ
  | .inl (false, t) => toLex (if t < 3*(d+12) then 0 else 10, t)
  | .inl (true, t) => toLex (11, t)
  | .inr (u, t) => toLex (u.val + 1, t)

theorem key_injective (d : ℕ) : Function.Injective (key d) := by
  rintro (⟨_|_, i⟩ | ⟨u, i⟩) (⟨_|_, j⟩ | ⟨v, j⟩) h <;>
    have h' := congrArg ofLex h <;>
    simp only [key, ofLex_toLex, Prod.mk.injEq] at h' <;>
    obtain ⟨h₁, rfl⟩ := h'
  · rfl
  · split at h₁ <;> omega
  · split at h₁ <;> omega
  · split at h₁ <;> omega
  · rfl
  · omega
  · split at h₁ <;> omega
  · omega
  · rw [show u = v from Fin.ext (by omega)]

theorem key_first (i : Algebraic d) :
    key d (first d i) = toLex (0, (finProdFinEquiv i).val) := by
  rw [first, key, ite_eq_left (finProdFinEquiv i).isLt]

theorem before_first {i : Algebraic d} (hr : key d r < key d (first d i)) :
    ∃ j : Algebraic d, r = first d j ∧ finProdFinEquiv j < finProdFinEquiv i := by
  rw [key_first] at hr
  rcases r with ⟨_|_, n⟩ | ⟨u, n⟩ <;>
    simp only [key, Prod.Lex.toLex_lt_toLex] at hr
  · let m : Fin (3*(d+12)) := ⟨n, by omega⟩
    refine ⟨finProdFinEquiv.symm m, ?_, ?_⟩
    · rw [first, Equiv.apply_symm_apply]
    rw [Equiv.apply_symm_apply]
    exact show n < (finProdFinEquiv i).val by omega
  · omega
  omega

theorem before_log {u : Fin 9} {n : ℕ} (hr : key d r ≤ key d (.inr (u,n))) :
    (∃ i : Algebraic d, r = first d i) ∨ scale r < 9 := by
  rcases r with ⟨_|_, j⟩ | ⟨v, j⟩
  · simp only [key, Prod.Lex.toLex_le_toLex] at hr
    let m : Fin (3*(d+12)) := ⟨j, by split at hr <;> omega⟩
    left
    refine ⟨finProdFinEquiv.symm m, ?_⟩
    rw [first, Equiv.apply_symm_apply]
  · simp only [key, Prod.Lex.toLex_le_toLex] at hr
    omega
  exact Or.inr v.isLt

theorem key_cusp_lt (d : ℕ) (side : Bool) {m n : ℕ} (h : m < n) :
    key d (.inl (side,m)) < key d (.inl (side,n)) := by
  cases side with
  | false =>
    simp only [key, Prod.Lex.toLex_lt_toLex]
    split_ifs <;> omega
  | true => exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, h⟩)

theorem key_log_lt (d : ℕ) (u : Fin 9) {m n : ℕ} (h : m < n) :
    key d (.inr (u,m)) < key d (.inr (u,n)) :=
  Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, h⟩)

theorem label_injective (d : ℕ) : Function.Injective (label d) := by
  rintro (i | i | ⟨u, i⟩) (j | j | ⟨v, j⟩) h <;>
    simp [label, Fin.ext_iff] at h ⊢
  · exact h
  · exact h
  obtain ⟨hu, h⟩ := h
  have huv : u = v := Fin.ext hu
  subst v
  rw [Fin.ext h]
  simp

theorem valid_label (a : Slot d) : Valid d (label d a) := by
  rcases a with t | t | ⟨u, t⟩ <;> exact t.isLt

theorem label_of_valid (hr : Valid d r) : ∃ a : Slot d, label d a = r := by
  rcases r with ⟨_|_, t⟩ | ⟨u, t⟩
  · exact ⟨.inl ⟨t,hr⟩, rfl⟩
  · exact ⟨.inr (.inl ⟨t,hr⟩), rfl⟩
  exact ⟨.inr (.inr ⟨u, ⟨t,hr⟩⟩), rfl⟩

theorem valid_first (hd : 16 ≤ d) (i : Algebraic d) : Valid d (first d i) := by
  change (finProdFinEquiv i).val < l₀ d
  have := (finProdFinEquiv i).isLt
  unfold OddRound.l₀ OddRound.window
  omega

def labels (d : ℕ) : Finset RowLabel := univ.image (label d)

theorem mem_labels : r ∈ labels d ↔ Valid d r := by
  simp only [labels, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨a, rfl⟩
    exact valid_label _
  exact label_of_valid

theorem labels_card (d : ℕ) :
    (labels d).card = l₀ d + l₁ d + ∑ u : Fin 9, OddRound.H d u.val := by
  rw [labels, card_image_of_injective _ (label_injective d), card_univ]
  simp only [Slot, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, add_assoc]

def chosen (f : Column d → RowLabel) : Finset RowLabel := univ.image f

def omitted (d : ℕ) (f : Column d → RowLabel) := labels d \ chosen f

theorem chosen_subset (hv : ∀ i, Valid d (f i)) : chosen f ⊆ labels d := by
  intro r hr
  obtain ⟨i, _, rfl⟩ := mem_image.mp hr
  exact mem_labels.mpr (hv i)

theorem omitted_bounds (hv : ∀ i, Valid d (f i)) (hi : Function.Injective f) :
    97 ≤ (omitted d f).card ∧ (omitted d f).card ≤ 107 := by
  have hu := window_total_bounds d
  rw [omitted, card_sdiff_of_subset (chosen_subset hv), labels_card, chosen,
    card_image_of_injective _ hi, card_univ, column_card]
  omega

theorem labels_of_scale (d n : ℕ) (hn : n < 9) :
    (labels d).filter (fun r => scale r = n) =
      (range (OddRound.H d n)).image (fun t => .inr (⟨n,hn⟩,t)) := by
  ext r
  rw [mem_filter, mem_labels]
  rcases r with b | ⟨u, t⟩
  · simp [scale, hn.ne']
  simp only [Valid, scale, mem_image, mem_range, Sum.inr.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨ht, rfl⟩
    exact ⟨t, ht, rfl, rfl⟩
  rintro ⟨j, hj, rfl, rfl⟩
  exact ⟨hj, rfl⟩

theorem labels_of_scale_card (d n : ℕ) (hn : n < 9) :
    ((labels d).filter (fun r => scale r = n)).card = OddRound.H d n := by
  rw [labels_of_scale d n hn, card_image_of_injective, card_range]
  intro i j h
  exact (Prod.mk.inj (Sum.inr.inj h)).2

theorem count_eq_card (hi : Function.Injective f) (n : ℕ) :
    RowLabel.count d f n = ((chosen f).filter (fun r => scale r = n)).card := by
  rw [chosen, filter_image, card_image_of_injective _ hi]
  rfl

theorem count_le (hv : ∀ i, Valid d (f i)) (hi : Function.Injective f)
    (n : ℕ) (hn : n < 9) : RowLabel.count d f n ≤ OddRound.H d n := by
  rw [count_eq_card hi, ← labels_of_scale_card d n hn]
  exact card_le_card (filter_subset_filter _ (chosen_subset hv))

theorem omitted_of_scale (hv : ∀ i, Valid d (f i)) (hi : Function.Injective f)
    (n : ℕ) (hn : n < 9) :
    ((omitted d f).filter (fun r => scale r = n)).card = OddRound.H d n - RowLabel.count d f n := by
  have he : (omitted d f).filter (fun r => scale r = n) =
      (labels d).filter (fun r => scale r = n) \ (chosen f).filter (fun r => scale r = n) := by
    ext
    simp only [omitted, mem_filter, mem_sdiff]
    tauto
  rw [he, card_sdiff_of_subset (filter_subset_filter _ (chosen_subset hv)),
    labels_of_scale_card d n hn, count_eq_card hi]

theorem retained (hv : ∀ i, Valid d (f i)) (hi : Function.Injective f) :
    OddRound.Retained d (RowLabel.count d f) := by
  refine ⟨count_le hv hi, ?_⟩
  have he : (∑ n ∈ range 9, (OddRound.H d n - RowLabel.count d f n)) =
      ∑ n ∈ range 9, ((omitted d f).filter (fun r => scale r = n)).card := by
    exact sum_congr rfl fun n hn => (omitted_of_scale hv hi n (mem_range.mp hn)).symm
  rw [he, sum_card_fiberwise_eq_card_filter]
  exact (card_filter_le _ _).trans (omitted_bounds hv hi).2

#print axioms Algebraic
#print axioms Slot
#print axioms position
#print axioms first
#print axioms label
#print axioms key
#print axioms key_injective
#print axioms key_first
#print axioms before_first
#print axioms before_log
#print axioms key_cusp_lt
#print axioms key_log_lt
#print axioms label_injective
#print axioms valid_label
#print axioms label_of_valid
#print axioms valid_first
#print axioms labels
#print axioms mem_labels
#print axioms labels_card
#print axioms chosen
#print axioms omitted
#print axioms chosen_subset
#print axioms omitted_bounds
#print axioms labels_of_scale
#print axioms labels_of_scale_card
#print axioms count_eq_card
#print axioms count_le
#print axioms omitted_of_scale
#print axioms retained

end DyadicNine.Retention
end
