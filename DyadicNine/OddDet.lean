module

public import DyadicNine.OddGrade

/-!
# The valuation of the expanded determinant at an odd prime

Each row is a sum of an algebraic part and a finite family of graded
jet parts. Multilinearity selects one part in every row. In a surviving
summand a nonzero permutation product identifies the complementary
minor. Every homogeneous row must occur there.
-/

@[expose] public noncomputable section

namespace DyadicNine.OddDet

open Finset Matrix DyadicNine.OddGrade DyadicNine.OddRound

variable {d p : ℕ} {r : ℕ → ℕ} {a b : ℤ} {x y : ℚ}

/-- Zero is allowed at every lower bound on the valuation. -/
def AtLeast (p : ℕ) (a : ℤ) (x : ℚ) : Prop := x ≠ 0 → a ≤ padicValRat p x

namespace AtLeast

theorem mono (h : AtLeast p a x) (hba : b ≤ a) : AtLeast p b x :=
  fun hx => hba.trans (h hx)

theorem integral (h : 0 ≤ padicValRat p x) : AtLeast p 0 x := fun _ => h

theorem intCast (p : ℕ) (z : ℤ) : AtLeast p 0 (z : ℚ) := by
  apply integral
  rw [padicValRat.of_int]
  exact Int.natCast_nonneg _

theorem zero (p : ℕ) (a : ℤ) : AtLeast p a 0 := fun hn => (hn rfl).elim

theorem add (hp : p.Prime) (hx : AtLeast p a x) (hy : AtLeast p a y) :
    AtLeast p a (x + y) := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases h : x = 0
  · simpa only [h, zero_add] using hy
  by_cases k : y = 0
  · simpa only [k, add_zero] using hx
  exact fun hn => (le_min (hx h) (hy k)).trans (padicValRat.min_le_padicValRat_add hn)

theorem mul (hp : p.Prime) (hx : AtLeast p a x) (hy : AtLeast p b y) :
    AtLeast p (a + b) (x * y) := by
  let : Fact p.Prime := ⟨hp⟩
  intro hn
  have h := left_ne_zero_of_mul hn
  have k := right_ne_zero_of_mul hn
  rw [padicValRat.mul h k]
  exact add_le_add (hx h) (hy k)

theorem of_scaled (hp : p.Prime) {s g : ℕ}
    (he : (p : ℚ) ^ s * x = (p : ℚ) ^ g * y) (hi : 0 ≤ padicValRat p y) :
    AtLeast p ((g : ℤ) - s) x := by
  let : Fact p.Prime := ⟨hp⟩
  intro hx
  have hp' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hy : y ≠ 0 := by
    intro h
    exact mul_ne_zero (pow_ne_zero s hp') hx (he.trans (by rw [h, mul_zero]))
  have hv := congrArg (padicValRat p) he
  rw [padicValRat.mul (pow_ne_zero s hp') hx, padicValRat.mul (pow_ne_zero g hp') hy,
    padicValRat.pow, padicValRat.pow, padicValRat.self hp.one_lt, mul_one, mul_one] at hv
  omega

variable {ι : Type*}

theorem sum (hp : p.Prime) {S : Finset ι} {f : ι → ℚ} (hf : ∀ i ∈ S, AtLeast p a (f i)) :
    AtLeast p a (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero _ _
  | @insert i S hi ih =>
    rw [sum_insert hi]
    exact add hp (hf i (mem_insert_self ..)) (ih fun j hj => hf j (mem_insert_of_mem hj))

theorem prod (hp : p.Prime) {S : Finset ι} {f : ι → ℚ} {w : ι → ℤ}
    (hf : ∀ i ∈ S, AtLeast p (w i) (f i)) :
    AtLeast p (∑ i ∈ S, w i) (∏ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [sum_empty, prod_empty]
    exact integral (by simp)
  | @insert i S hi ih =>
    rw [sum_insert hi, prod_insert hi]
    exact mul hp (hf i (mem_insert_self ..)) (ih fun j hj => hf j (mem_insert_of_mem hj))

theorem det [Fintype ι] [DecidableEq ι] (hp : p.Prime) (M : Matrix ι ι ℚ)
    (w : ι → ℤ) (hM : ∀ i j, AtLeast p (w i) (M i j)) :
    AtLeast p (∑ i, w i) M.det := by
  rw [Matrix.det_apply']
  apply sum hp
  intro σ _
  have he := prod (S := univ) (w := fun i => w (σ i)) (f := fun i => M (σ i) i)
    hp (fun i _ => hM _ _)
  rw [Equiv.sum_comp σ w] at he
  simpa only [zero_add] using mul hp (intCast p (Equiv.Perm.sign σ : ℤ)) he

end AtLeast

theorem exists_perm {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℚ}
    (hd : M.det ≠ 0) : ∃ σ : Equiv.Perm ι, ∀ i, M (σ i) i ≠ 0 := by
  by_contra! h
  apply hd
  rw [Matrix.det_apply']
  refine sum_eq_zero fun σ _ => ?_
  obtain ⟨i, hi⟩ := h σ
  rw [prod_eq_zero (f := fun j => M (σ j) j) (mem_univ i) hi, mul_zero]

/-- Jet and algebraic columns are indexed by J and E respectively. A
row i has one algebraic part and len i jet parts before row scaling. -/
structure Rows (J E : Type*) where
  scale : J ⊕ E → ℕ
  origin : J ⊕ E → Bool × ℕ
  alg : J ⊕ E → E → ℚ
  len : J ⊕ E → ℕ
  grade : (i : J ⊕ E) → Fin (len i) → ℕ
  pick : (i : J ⊕ E) → Fin (len i) → Pick
  jet : (i : J ⊕ E) → Fin (len i) → J → ℚ

namespace Rows

variable {J E : Type*} (R : Rows J E)

abbrev Choice := ∀ i, Option (Fin (R.len i))

def piece (i : J ⊕ E) : Option (Fin (R.len i)) → J ⊕ E → ℚ
  | none => Sum.elim 0 (R.alg i)
  | some k => Sum.elim (R.jet i k) 0

def order (i : J ⊕ E) : Option (Fin (R.len i)) → ℤ
  | none => 0
  | some k => (R.grade i k : ℤ) - R.scale i

def matrix : Matrix (J ⊕ E) (J ⊕ E) ℚ :=
  Matrix.of fun i => Sum.elim (∑ k, R.jet i k) (R.alg i)

def selected (q : R.Choice) : Matrix (J ⊕ E) (J ⊕ E) ℚ :=
  Matrix.of fun i => R.piece i (q i)

theorem matrix_row (i : J ⊕ E) : R.matrix i = ∑ k, R.piece i k := by
  rw [Fintype.sum_option]
  funext j
  cases j <;> simp [matrix, piece, Finset.sum_apply]

variable [Fintype J] [Fintype E]

structure Valid (d p : ℕ) (r : ℕ → ℕ) : Prop where
  size : Fintype.card J = 9 * d
  scale_le : ∀ i, R.scale i ≤ 9
  count : ∀ n < 9, r n = (univ.filter (fun i => R.scale i = n)).card
  origins : ∀ i l, R.scale i = 9 → R.scale l = 9 → R.origin i = R.origin l → i = l
  hom_zero : ∀ i, R.scale i < 9 → R.alg i = 0
  alg_integral : ∀ i a, 0 ≤ padicValRat p (R.alg i a)
  grade_le : ∀ i k, R.grade i k ≤ 9
  hom : ∀ i k, R.scale i < 9 → R.scale i ≤ R.grade i k
  pick_origin : ∀ i k, R.scale i = 9 → (R.pick i k).origin = R.origin i
  valid : ∀ i k, R.scale i = 9 → R.grade i k < 9 →
    Admissible d p (R.grade i k) (R.pick i k)
  integral : ∀ i k j, ∃ y : ℚ, (p : ℚ) ^ R.scale i * R.jet i k j =
    (p : ℚ) ^ R.grade i k * y ∧ 0 ≤ padicValRat p y
  shared : ∃ P : ℕ × ℕ × ℕ → J → ℚ, ∀ i k, R.scale i = 9 → R.grade i k < 9 →
    (R.pick i k).m = 1 → ∃ b : ℚ, R.jet i k = b • P ((R.pick i k).key (R.grade i k))

theorem piece_order (hp : p.Prime) (hv : R.Valid d p r) (i : J ⊕ E)
    (q : Option (Fin (R.len i))) (j : J ⊕ E) :
    AtLeast p (R.order i q) (R.piece i q j) := by
  cases q with
  | none =>
    cases j with
    | inl => exact AtLeast.zero _ _
    | inr a => exact AtLeast.integral (hv.alg_integral i a)
  | some k =>
    cases j with
    | inl j =>
      obtain ⟨y, he, hi⟩ := hv.integral i k j
      exact AtLeast.of_scaled hp he hi
    | inr => exact AtLeast.zero _ _

/-- A layout records which rows a nonzero permutation product sends
to each of the two column blocks. -/
structure Layout (q : R.Choice) where
  σ : Equiv.Perm (J ⊕ E)
  k : ∀ j : J, Fin (R.len (σ (.inl j)))
  toJet : ∀ j : J, q (σ (.inl j)) = some (k j)
  toAlg : ∀ a : E, q (σ (.inr a)) = none
  original : ∀ a : E, R.scale (σ (.inr a)) = 9

section Expansion

variable [DecidableEq J] [DecidableEq E]

theorem det_expand : R.matrix.det = ∑ q : R.Choice, (R.selected q).det := by
  have he : R.matrix = Matrix.of (fun i => ∑ k, R.piece i k) := by
    ext i j
    exact congrFun (R.matrix_row i) j
  rw [he]
  exact (Matrix.detRowAlternating (R := ℚ) (n := J ⊕ E)).toMultilinearMap.map_sum R.piece

theorem exists_layout (hv : R.Valid d p r) {q : R.Choice}
    (hd : (R.selected q).det ≠ 0) : Nonempty (R.Layout q) := by
  obtain ⟨σ, hσ⟩ := exists_perm hd
  have hJ : ∀ j : J, ∃ k, q (σ (.inl j)) = some k := by
    intro j
    cases h : q (σ (.inl j)) with
    | none => exact (hσ (.inl j) (by simp [selected, h, piece])).elim
    | some k => exact ⟨k, rfl⟩
  choose k hk using hJ
  have hE : ∀ a : E, q (σ (.inr a)) = none := by
    intro a
    cases h : q (σ (.inr a)) with
    | none => rfl
    | some k => exact (hσ (.inr a) (by simp [selected, h, piece])).elim
  refine ⟨σ, k, hk, hE, ?_⟩
  intro a
  suffices ¬R.scale (σ (.inr a)) < 9 by
    have hh := hv.scale_le (σ (.inr a))
    omega
  intro h
  exact hσ (.inr a) (by simp [selected, hE, piece, hv.hom_zero _ h])

end Expansion

open Module Polynomial

variable {F : Type*} [Field F] [Algebra ℚ F]

/-- A property of a single jet part, prior to choosing a determinant term. -/
def Factors (f : ℕ → (J → ℚ) →ₗ[ℚ] F) : Prop :=
  ∀ i k, R.grade i k < 9 → ∀ v, f (R.grade i k) v = 0 → R.jet i k ⬝ᵥ v = 0

namespace Layout

variable {R : Rows J E} {q : R.Choice} (L : R.Layout q)

theorem sum_jet {M : Type*} [AddCommMonoid M] (w : J ⊕ E → M)
    (h : ∀ a : E, w (L.σ (.inr a)) = 0) :
    ∑ i, w i = ∑ j : J, w (L.σ (.inl j)) := by
  rw [← Equiv.sum_comp L.σ w, Fintype.sum_sum_type, sum_eq_zero (s := univ)
    (f := fun a : E => w (L.σ (.inr a))) (fun a _ => h a), add_zero]

theorem count (hv : R.Valid d p r) {n : ℕ} (hn : n < 9) :
    r n = (univ.filter (fun j : J => R.scale (L.σ (.inl j)) = n)).card := by
  have he := L.sum_jet (fun i => if R.scale i = n then (1 : ℕ) else 0) (by
    intro a
    rw [L.original, ite_eq_right (by omega)])
  rw [hv.count n hn]
  simpa only [sum_boole, Nat.cast_id] using he

/-- The complementary minor has exactly the prescribed homogeneous counts. -/
def term (hv : R.Valid d p r) : Term d p r J where
  scale := fun j => R.scale (L.σ (.inl j))
  grade := fun j => R.grade (L.σ (.inl j)) (L.k j)
  pick := fun j => R.pick (L.σ (.inl j)) (L.k j)
  size := hv.size
  scale_le := fun _ => hv.scale_le _
  grade_le := fun _ => hv.grade_le _ _
  hom := fun _ => hv.hom _ _
  count := fun _ hn => L.count hv hn
  origins := by
    intro i j hi hj he
    rw [hv.pick_origin _ _ hi, hv.pick_origin _ _ hj] at he
    exact Sum.inl.inj (L.σ.injective (hv.origins _ _ hi hj he))
  valid := fun _ => hv.valid _ _

def jetBlock : Matrix J J ℚ :=
  Matrix.of fun j => R.jet (L.σ (.inl j)) (L.k j)

def algBlock : Matrix E E ℚ :=
  Matrix.of fun a => R.alg (L.σ (.inr a))

omit [Fintype J] [Fintype E] in
theorem blocks :
    (R.selected q).submatrix L.σ (Equiv.refl (J ⊕ E)) =
      Matrix.fromBlocks L.jetBlock 0 0 L.algBlock := by
  ext i j
  cases i <;> cases j <;> simp [selected, L.toJet, L.toAlg, piece, jetBlock, algBlock]

theorem jetBlock_ne [DecidableEq J] [DecidableEq E] (hd : (R.selected q).det ≠ 0) :
    L.jetBlock.det ≠ 0 := by
  have he := Matrix.abs_det_submatrix_equiv_equiv L.σ (Equiv.refl (J ⊕ E)) (R.selected q)
  rw [L.blocks, Matrix.det_fromBlocks_zero₂₁] at he
  intro h
  rw [h, zero_mul, abs_zero] at he
  exact hd (abs_eq_zero.mp he.symm)

theorem shared (hv : R.Valid d p r) : (L.term hv).Shared L.jetBlock := by
  obtain ⟨P, hP⟩ := hv.shared
  refine ⟨P, ?_⟩
  intro i hi hm
  obtain ⟨hg, hs⟩ := ((L.term hv).mem_originals).mp hi
  exact hP (L.σ (.inl i)) (L.k i) hs hg hm

theorem factors (hv : R.Valid d p r) {f : ℕ → (J → ℚ) →ₗ[ℚ] F} (hf : R.Factors f) :
    (L.term hv).Factors L.jetBlock f :=
  fun i => hf (L.σ (.inl i)) (L.k i)

theorem order_sum (hv : R.Valid d p r) :
    ∑ i, R.order i (q i) = -(L.term hv).loss := by
  rw [L.sum_jet (fun i => R.order i (q i)) (by
    intro a
    rw [L.toAlg]
    rfl), Term.loss, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [L.toJet, neg_sub]
  rfl

end Layout

variable [DecidableEq J] [DecidableEq E]

theorem order_of_terms (hp : p.Prime) (hv : R.Valid d p r)
    (ht : ∀ q : R.Choice, ∀ L : R.Layout q, L.jetBlock.det ≠ 0 →
      (L.term hv).loss ≤ F4 d p r) :
    AtLeast p (-F4 d p r) R.matrix.det := by
  rw [R.det_expand]
  apply AtLeast.sum hp
  intro q _ hd
  obtain ⟨L⟩ := R.exists_layout hv hd
  have hs := ht q L (L.jetBlock_ne hd)
  have he := AtLeast.det hp (R.selected q) (fun i => R.order i (q i))
    (fun i j => R.piece_order hp hv i (q i) j)
  rw [L.order_sum hv] at he
  exact (he.mono (neg_le_neg hs)) hd

theorem order_of_joint (hp : p.Prime) (hv : R.Valid d p r)
    {f : ℕ → (J → ℚ) →ₗ[ℚ] F} (hf : R.Factors f)
    (hr : ∀ j ∈ Icc 1 9, (finrank ℚ (LinearMap.range (Pole.joint f j)) : ℤ) ≤ Sfin d p j) :
    AtLeast p (-F4 d p r) R.matrix.det :=
  R.order_of_terms hp hv fun _ L hd =>
    (L.term hv).loss_le_of_joint hd (L.shared hv) (L.factors hv hf) hr

theorem loss_le_of_joint (hp : p.Prime) (hv : R.Valid d p r)
    {f : ℕ → (J → ℚ) →ₗ[ℚ] F} (hf : R.Factors f)
    (hr : ∀ j ∈ Icc 1 9, (finrank ℚ (LinearMap.range (Pole.joint f j)) : ℤ) ≤ Sfin d p j)
    (hd : R.matrix.det ≠ 0) : -padicValRat p R.matrix.det ≤ F4 d p r := by
  have he := R.order_of_joint hp hv hf hr hd
  omega

variable [Algebra ℚ[X] F] [IsFractionRing ℚ[X] F] [IsScalarTower ℚ ℚ[X] F]

theorem order_of_jets (hp : p.Prime) (hv : R.Valid d p r)
    {f : ℕ → (J → ℚ) →ₗ[ℚ] F} (hf : R.Factors f) {g h : ℚ[X]}
    (hc : IsCoprime g h) (hh : h ≠ 0) (hg : g.natDegree ≤ h.natDegree + 1)
    (hdeg : h.natDegree = p / 12) (a : ℕ → F) (ha : ∀ i < 9, a i ≠ 0)
    (hrow : ∀ v, ∃ P : ℚ[X][X], Pole.Bounded P 8 (d + 8) ∧
      ∀ i < 9, f i v = a i * Pole.jet F g h P i) :
    AtLeast p (-F4 d p r) R.matrix.det :=
  R.order_of_terms hp hv fun _ L hd =>
    (L.term hv).loss_le_of_jets hd (L.shared hv) (L.factors hv hf)
      hc hh hg hdeg a ha hrow

theorem loss_le_of_jets (hp : p.Prime) (hv : R.Valid d p r)
    {f : ℕ → (J → ℚ) →ₗ[ℚ] F} (hf : R.Factors f) {g h : ℚ[X]}
    (hc : IsCoprime g h) (hh : h ≠ 0) (hg : g.natDegree ≤ h.natDegree + 1)
    (hdeg : h.natDegree = p / 12) (a : ℕ → F) (ha : ∀ i < 9, a i ≠ 0)
    (hrow : ∀ v, ∃ P : ℚ[X][X], Pole.Bounded P 8 (d + 8) ∧
      ∀ i < 9, f i v = a i * Pole.jet F g h P i)
    (hd : R.matrix.det ≠ 0) : -padicValRat p R.matrix.det ≤ F4 d p r := by
  have he := R.order_of_jets hp hv hf hc hh hg hdeg a ha hrow hd
  omega

end Rows

/-- Undo an optional row clearing by a prime power, allowing a sign
from reordering. -/
theorem loss_of_cleared (hp : p.Prime) {D : ℚ} (hD : D ≠ 0) {e : ℕ}
    (h : AtLeast p (-b) x) (he : x = (p : ℚ) ^ e * D ∨ x = -((p : ℚ) ^ e * D)) :
    -padicValRat p D - (e : ℤ) ≤ b := by
  let : Fact p.Prime := ⟨hp⟩
  have hn : (p : ℚ) ^ e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hm := mul_ne_zero hn hD
  have hv : -b ≤ padicValRat p ((p : ℚ) ^ e * D) := by
    rcases he with he | he
    · rw [he] at h
      exact h hm
    · rw [he] at h
      simpa only [padicValRat.neg] using h (neg_ne_zero.mpr hm)
  rw [padicValRat.mul hn hD, padicValRat.pow, padicValRat.self hp.one_lt, mul_one] at hv
  omega

theorem middle_of_cleared {D c : ℚ} {e : ℕ} (hp : p.Prime) (ho : Odd p) (hd : 0 < d)
    (hr : Retained d r) (hD : D ≠ 0) (h : AtLeast p (-F4 d p r) x)
    (he : x = (p : ℚ) ^ e * D ∨ x = -((p : ℚ) ^ e * D))
    (hc : (e : ℝ) ≤ OddSum.denLoss c d p) :
    -(padicValRat p D : ℝ) - OddSum.denLoss c d p ≤
      d * OddProfile.Ψ ((p : ℝ) / d) + 783 := by
  apply middle_of_F4 hd ho hr
  refine (sub_le_sub le_rfl hc).trans ?_
  exact_mod_cast loss_of_cleared hp hD h he

#print axioms AtLeast.mono
#print axioms AtLeast.integral
#print axioms AtLeast.intCast
#print axioms AtLeast.zero
#print axioms AtLeast.add
#print axioms AtLeast.mul
#print axioms AtLeast.of_scaled
#print axioms AtLeast.sum
#print axioms AtLeast.prod
#print axioms AtLeast.det
#print axioms exists_perm
#print axioms Rows.matrix_row
#print axioms Rows.piece_order
#print axioms Rows.det_expand
#print axioms Rows.exists_layout
#print axioms Rows.Layout.sum_jet
#print axioms Rows.Layout.count
#print axioms Rows.Layout.blocks
#print axioms Rows.Layout.jetBlock_ne
#print axioms Rows.Layout.shared
#print axioms Rows.Layout.factors
#print axioms Rows.Layout.order_sum
#print axioms Rows.order_of_terms
#print axioms Rows.order_of_joint
#print axioms Rows.loss_le_of_joint
#print axioms Rows.order_of_jets
#print axioms Rows.loss_le_of_jets
#print axioms loss_of_cleared
#print axioms middle_of_cleared

end DyadicNine.OddDet
