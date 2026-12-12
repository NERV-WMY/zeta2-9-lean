module

public import DyadicNine.RetentionGreedy
public import DyadicNine.RetentionLabels
public import DyadicNine.AlgebraicMinor

/-!
Greedy selection on all eleven windows, with the first algebraic
minor fixed. The proof records the support of each skipped row,
including the purely homogeneous support for logarithmic rows.
-/

@[expose] public noncomputable section
namespace DyadicNine.Retention

open DoubleParameter DoubleParameter.RowLabel Submodule
set_option synthInstance.maxHeartbeats 175000
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {d : ℕ} {s : ℚ} {f : Column d → RowLabel} {r : RowLabel}

def earlier (d : ℕ) (r : RowLabel) : Set RowLabel :=
  {q | Valid d q ∧ key d q < key d r}

def firstRow (d : ℕ) (s : ℚ) (i : Algebraic d) := eval d s (first d i)

def restrictAlg (d : ℕ) : (Column d → ℚ) →ₗ[ℚ] (Algebraic d → ℚ) where
  toFun v i := v (.inl i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

structure Greedy (d : ℕ) (s : ℚ) (f : Column d → RowLabel) : Prop where
  valid : ∀ i, Valid d (f i)
  injective : Function.Injective f
  ordered : ∀ i j, position d i < position d j ↔ key d (f i) < key d (f j)
  rule : ∀ r, Valid d r → (r ∈ Set.range f ↔ eval d s r ∉ span ℚ (eval d s '' earlier d r))
  det_ne : (matrix d s f).det ≠ 0
  «prefix» : ∀ r, Valid d r →
    eval d s r ∈ span ℚ ((matrix d s f).row '' {j | key d (f j) ≤ key d r})

theorem exists_greedy (d : ℕ) (s : ℚ)
    (hfull : ∀ w, WindowZero d s (combination d w) → w = 0) :
    ∃ f : Column d → RowLabel, Greedy d s f := by
  let R := fun a : Slot d => eval d s (label d a)
  let K := fun a : Slot d => key d (label d a)
  have hk : Function.Injective K := (key_injective d).comp (label_injective d)
  have h : ∀ w : Column d → ℚ, (∀ a, R a ⬝ᵥ w = 0) → w = 0 := by
    intro w hw
    apply hfull
    apply (windowZero_iff d s w).mpr
    intro r hr
    obtain ⟨a, rfl⟩ := label_of_valid hr
    exact hw a
  obtain ⟨g, hg, hp, ho, hi, hs⟩ := select_ordered R K (position d) hk h
  let f := label d ∘ g
  refine ⟨f, fun i => valid_label (g i), (label_injective d).comp hg, ho, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨a, rfl⟩ := label_of_valid hr
    have he : R '' {b | K b < K a} = eval d s '' earlier d (label d a) := by
      ext x
      constructor
      · rintro ⟨b, hb, rfl⟩
        exact ⟨label d b, ⟨valid_label b, hb⟩, rfl⟩
      rintro ⟨q, ⟨hq, hq'⟩, rfl⟩
      obtain ⟨b, rfl⟩ := label_of_valid hq
      exact ⟨b, hq', rfl⟩
    have hr : label d a ∈ Set.range f ↔ a ∈ Set.range g :=
      ⟨fun ⟨j, hj⟩ => ⟨j, label_injective d hj⟩, fun ⟨j, hj⟩ => ⟨j, congrArg (label d) hj⟩⟩
    rw [hr, hp, ← he]
    rfl
  · exact ((Matrix.isUnit_iff_isUnit_det (matrix d s f)).mp
      (Matrix.linearIndependent_row_iff_isUnit.mp hi)).ne_zero
  intro r hr
  obtain ⟨a, rfl⟩ := label_of_valid hr
  exact hs a

theorem Greedy.preceding (h : Greedy d s f) (hr : Valid d r) {i : Column d}
    (hlt : key d r < key d (f i)) :
    eval d s r ∈ span ℚ ((matrix d s f).row '' {j | position d j < position d i}) := by
  refine span_mono ?_ (h.prefix r hr)
  exact Set.image_mono fun j hj => (h.ordered j i).mpr (lt_of_le_of_lt hj hlt)

theorem Greedy.skipped (h : Greedy d s f) (hr : Valid d r) (hn : r ∉ Set.range f) :
    eval d s r ∈ span ℚ ((matrix d s f).row '' {j | key d (f j) < key d r}) := by
  refine span_mono ?_ (h.prefix r hr)
  apply Set.image_mono
  intro j hj
  exact lt_of_le_of_ne hj (fun he => hn ⟨j, key_injective d he⟩)

theorem first_injective (d : ℕ) : Function.Injective (first d) := by
  intro i j h
  exact finProdFinEquiv.injective (Fin.ext (Prod.mk.inj (Sum.inl.inj h)).2)

theorem Greedy.first_mem (g : Greedy d s f) (hd : 16 ≤ d)
    (ha : LinearIndependent ℚ (algebraicMinor d s).row) (i : Algebraic d) :
    first d i ∈ Set.range f := by
  have he : LinearIndependent ℚ (firstRow d s) := LinearIndependent.of_comp (restrictAlg d) ha
  apply (g.rule _ (valid_first hd i)).mpr
  intro h
  apply linearIndependent_iff_notMem_span.mp he i
  refine span_mono ?_ h
  rintro _ ⟨r, hr, rfl⟩
  obtain ⟨j, rfl, hj⟩ := before_first hr.2
  exact ⟨j, ⟨Set.mem_univ _, fun e => hj.ne (congrArg finProdFinEquiv e)⟩, rfl⟩

theorem Greedy.initial_rows (g : Greedy d s f) (hd : 16 ≤ d)
    (ha : LinearIndependent ℚ (algebraicMinor d s).row) :
    ∀ i : Algebraic d, f (.inl i) = first d i := by
  classical
  intro j
  by_contra h
  let bad := Finset.univ.filter (fun i : Algebraic d => f (.inl i) ≠ first d i)
  obtain ⟨i, hi, hm⟩ := bad.exists_min_image finProdFinEquiv
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  have hp (k : Algebraic d) (hk : finProdFinEquiv k < finProdFinEquiv i) :
      f (.inl k) = first d k := by
    by_contra he
    exact hk.not_ge (hm k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩))
  rcases lt_trichotomy (key d (f (.inl i))) (key d (first d i)) with hl | he | hr
  · obtain ⟨k, hk, hlt⟩ := before_first hl
    have hki : k = i := Sum.inl.inj (g.injective ((hp k hlt).trans hk.symm))
    exact hlt.ne (congrArg finProdFinEquiv hki)
  · exact (Finset.mem_filter.mp hi).2 (key_injective d he)
  obtain ⟨b, hb⟩ := g.first_mem hd ha i
  have hpos : position d b < position d (.inl i) := (g.ordered _ _).mpr (by rw [hb]; exact hr)
  rcases b with k | k
  · have hlt : finProdFinEquiv k < finProdFinEquiv i := hpos
    have hki := first_injective d ((hp k hlt).symm.trans hb)
    exact hlt.ne (congrArg finProdFinEquiv hki)
  change 3 * (d+12) + (finProdFinEquiv k).val < (finProdFinEquiv i).val at hpos
  omega

theorem restrict_log (d : ℕ) (s : ℚ) (u : Fin 9) (n : ℕ) :
    restrictAlg d (eval d s (.inr (u,n))) = 0 := by
  funext i
  change (logs (DeltaIntegral.algebraicColumn i.1.val i.2.val) u).coeff
    (2 * (start d + n)) = 0
  rw [DeltaIntegral.logs_algebraic, Pi.zero_apply, HahnSeries.coeff_zero]

theorem first_span_kernel (ha : LinearIndependent ℚ (algebraicMinor d s).row)
    {v : Column d → ℚ} (hv : v ∈ span ℚ (Set.range (firstRow d s)))
    (hz : restrictAlg d v = 0) : v = 0 := by
  obtain ⟨w, rfl⟩ := (mem_span_range_iff_exists_fun ℚ).mp hv
  rw [map_sum] at hz
  simp only [map_smul] at hz
  have hw := Fintype.linearIndependent_iff.mp ha w hz
  simp [hw]

theorem Greedy.logs_prefix (g : Greedy d s f)
    (ha : LinearIndependent ℚ (algebraicMinor d s).row)
    (u : Fin 9) (n : ℕ) (hn : n < OddRound.H d u.val) :
    eval d s (.inr (u,n)) ∈ span ℚ ((matrix d s f).row ''
      {i | scale (f i) < 9 ∧ key d (f i) ≤ key d (.inr (u,n))}) := by
  let S := {i | scale (f i) < 9 ∧ key d (f i) ≤ key d (.inr (u,n))}
  let P := span ℚ (Set.range (firstRow d s))
  let Q := span ℚ ((matrix d s f).row '' S)
  have hq : Q ≤ LinearMap.ker (restrictAlg d) := by
    apply span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    apply LinearMap.mem_ker.mpr
    change restrictAlg d (eval d s (f i)) = 0
    have hlo : scale (f i) < 9 := hi.1
    rcases e : f i with b | ⟨v, m⟩
    · rw [e, scale] at hlo
      exact (lt_irrefl _ hlo).elim
    exact restrict_log _ _ _ _
  have hv : eval d s (.inr (u,n)) ∈ P ⊔ Q := by
    have hu : span ℚ ((matrix d s f).row '' {i | key d (f i) ≤ key d (.inr (u,n))}) ≤
        P ⊔ Q := by
      apply span_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      rcases before_log hi with ⟨j, hj⟩ | h
      · apply mem_sup_left
        change eval d s (f i) ∈ P
        rw [hj]
        exact subset_span (Set.mem_range_self (f := firstRow d s) j)
      apply mem_sup_right
      exact subset_span ⟨i, ⟨h, hi⟩, rfl⟩
    exact hu (g.prefix (.inr (u,n)) hn)
  obtain ⟨p, hp, q, hq', he⟩ := mem_sup.mp hv
  have hp0 : restrictAlg d p = 0 := by
    have h := congrArg (restrictAlg d) he
    rwa [map_add, LinearMap.mem_ker.mp (hq hq'), add_zero, restrict_log] at h
  rw [← he, first_span_kernel ha hp hp0, zero_add]
  exact hq'

theorem Greedy.covers (g : Greedy d s f) (ha : LinearIndependent ℚ (algebraicMinor d s).row) :
    Covered d s f := by
  intro u n hn
  refine span_mono ?_ (g.logs_prefix ha u n hn)
  apply Set.image_mono
  exact fun _ h => h.1

structure Certificate (d : ℕ) (s : ℚ) (f : Column d → RowLabel)
    : Prop extends Greedy d s f where
  initial : ∀ i : Algebraic d, f (.inl i) = first d i
  covered : Covered d s f
  retained : OddRound.Retained d (RowLabel.count d f)
  bounds : 97 ≤ (omitted d f).card ∧ (omitted d f).card ≤ 107

theorem exists_certificate (hd : 16 ≤ d) (s : ℚ)
    (hfull : ∀ w, WindowZero d s (combination d w) → w = 0)
    (hfirst : ∀ w, (algebraicMinor d s).mulVec w = 0 → w = 0) :
    ∃ f : Column d → RowLabel, Certificate d s f := by
  obtain ⟨f, hf⟩ := exists_greedy d s hfull
  have ha : LinearIndependent ℚ (algebraicMinor d s).row :=
    Matrix.linearIndependent_row_iff_isUnit.mpr
      (Matrix.mulVec_injective_iff_isUnit.mp (matrix_injective hfirst))
  exact ⟨f, hf, hf.initial_rows hd ha, hf.covers ha,
    retained hf.valid hf.injective, omitted_bounds hf.valid hf.injective⟩

theorem Certificate.preceding (h : Certificate d s f)
    (hr : Valid d r) {i : Column d} (hlt : key d r < key d (f i)) :
    eval d s r ∈ span ℚ ((matrix d s f).row '' {j | position d j < position d i}) :=
  h.toGreedy.preceding hr hlt

theorem Certificate.initial_minor (h : Certificate d s f) :
    (matrix d s f).submatrix Sum.inl Sum.inl = algebraicMinor d s := by
  ext i j
  change eval d s (f (.inl i)) (.inl j) = _
  rw [h.initial]
  rfl

theorem Certificate.original (h : Certificate d s f) (i : Column d) (side : Bool) {m n : ℕ}
    (hi : f i = .inl (side,n)) (hm : m < n) :
    eval d s (.inl (side,m)) ∈ span ℚ ((matrix d s f).row '' {j | position d j < position d i}) := by
  have hv := h.valid i
  rw [hi, Valid] at hv
  exact h.preceding (r := .inl (side,m)) (hm.trans hv) (by rw [hi]; exact key_cusp_lt d side hm)

theorem Certificate.log (h : Certificate d s f) (i : Column d) (u : Fin 9) {m n : ℕ}
    (hi : f i = .inr (u,n)) (hm : m < n) :
    eval d s (.inr (u,m)) ∈ span ℚ ((matrix d s f).row '' {j | position d j < position d i}) := by
  have hv := h.valid i
  rw [hi, Valid] at hv
  exact h.preceding (r := .inr (u,m)) (hm.trans hv) (by rw [hi]; exact key_log_lt d u hm)

abbrev Block := Bool ⊕ Fin 9

def block : RowLabel → Block
  | .inl (b,_) => .inl b
  | .inr (u,_) => .inr u

def offset : Block → ℕ → RowLabel
  | .inl b, i => .inl (b,i)
  | .inr u, i => .inr (u,i)

def width (d : ℕ) : Block → ℕ
  | .inl b => OddGrade.width d b
  | .inr u => OddRound.H d u.val

def number (d : ℕ) (f : Column d → RowLabel) (b : Block) : ℕ :=
  (Finset.univ.filter (fun i => block (f i) = b)).card

theorem width_eq (d : ℕ) (b : Block) :
    ((labels d).filter (fun r => block r = b)).card = width d b := by
  have he : (labels d).filter (fun r => block r = b) =
      (Finset.range (width d b)).image (offset b) := by
    ext r
    rw [Finset.mem_filter, mem_labels]
    rcases b with a | u <;> rcases r with ⟨c, j⟩ | ⟨v, j⟩ <;>
      simp [block, width, offset, Valid, eq_comm, and_comm] <;>
      rintro rfl <;> exact Iff.rfl
  rw [he, Finset.card_image_of_injective, Finset.card_range]
  intro i j h
  cases b <;> simpa [offset] using h

theorem Certificate.number_bounds (h : Certificate d s f) (b : Block) :
    number d f b ≤ width d b ∧ width d b ≤ number d f b + 107 := by
  let p := fun r => block r = b
  have he : number d f b = ((chosen f).filter p).card := by
    rw [chosen, Finset.filter_image, Finset.card_image_of_injective _ h.injective]
    rfl
  have hs := Finset.filter_subset_filter p (chosen_subset h.valid)
  have ht : (labels d).filter p \ (chosen f).filter p ⊆ omitted d f := by
    intro r hr
    obtain ⟨hr, hr'⟩ := Finset.mem_sdiff.mp hr
    obtain ⟨hr, hp⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_sdiff.mpr ⟨hr, fun a => hr' (Finset.mem_filter.mpr ⟨a, hp⟩)⟩
  have hh := (Finset.card_le_card ht).trans h.bounds.2
  rw [Finset.card_sdiff_of_subset hs] at hh
  rw [he, ← width_eq d b]
  exact ⟨Finset.card_le_card hs, by change ((labels d).filter p).card ≤ _; omega⟩

#print axioms Block
#print axioms block
#print axioms offset
#print axioms width
#print axioms number
#print axioms width_eq
#print axioms Certificate.number_bounds
#print axioms earlier
#print axioms firstRow
#print axioms restrictAlg
#print axioms Greedy
#print axioms exists_greedy
#print axioms Greedy.preceding
#print axioms Greedy.skipped
#print axioms first_injective
#print axioms Greedy.first_mem
#print axioms Greedy.initial_rows
#print axioms restrict_log
#print axioms first_span_kernel
#print axioms Greedy.logs_prefix
#print axioms Greedy.covers
#print axioms Certificate
#print axioms exists_certificate
#print axioms Certificate.preceding
#print axioms Certificate.initial_minor
#print axioms Certificate.original
#print axioms Certificate.log

end DyadicNine.Retention
end
