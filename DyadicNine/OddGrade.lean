module

public import DyadicNine.OddRound
public import DyadicNine.PoleRank
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Signed loss of one surviving graded term

The two cusps use different shifts of the same source. After all covered
indices have been removed, the paired positions at any threshold can
only use one common source and grade. A nonzero determinant rules out
using two scalar multiples of its row. The interval argument adapts
the finite counting proof in the project's JetPairs.lean.
-/

@[expose] public noncomputable section

namespace DyadicNine.OddGrade

open Finset DyadicNine.OddRound

/-- The odd cusp has side true. Source offsets are nonnegative. -/
structure Pick where
  side : Bool
  k : ℕ
  n : ℕ
  i : ℕ
  m : ℕ

def Pick.origin (x : Pick) := (x.side, x.k)
def Pick.key (x : Pick) (g : ℕ) := (x.n, x.i, g)

def width (d : ℕ) (s : Bool) := if s then l₁ d else l₀ d
def start (p : ℕ) (s : Bool) := if s then (p + 1) / 2 else p
def shift (p : ℕ) (s : Bool) (m : ℕ) := if s then (p * m + 1) / 2 else p * m

structure Admissible (d p g : ℕ) (x : Pick) : Prop where
  inside : x.k < width d x.side
  index : x.k = x.i + shift p x.side x.m
  positive : 1 ≤ x.m
  odd : x.side = true → x.m % 2 = 1
  lift : x.n ≤ g
  uncovered : H d x.n ≤ x.i

variable {d p g t : ℕ} {x : Pick}

theorem ordinary_match (p m : ℕ) (a i k : ℤ) :
    a + i + ↑(p * m) = a + k ↔ k = i + ↑(shift p false m) := by
  simp only [shift, Bool.false_eq_true, ite_false]
  omega

theorem odd_match {m : ℕ} (hp : Odd p) (hm : m % 2 = 1) (a i k : ℤ) :
    2 * (a + i) + ↑(p * m) = 2 * (a + k) - 1 ↔ k = i + ↑(shift p true m) := by
  have ho : p % 2 = 1 := by obtain ⟨w, hw⟩ := hp; omega
  have parity : p * m % 2 = 1 := by rw [Nat.mul_mod, ho, hm]
  simp only [shift, ite_true]
  omega

theorem first_shift (p : ℕ) (s : Bool) : shift p s 1 = start p s := by
  simp [shift, start]

theorem Admissible.later_shift (hx : Admissible d p g x) (hm : 1 < x.m) :
    start p x.side + p ≤ shift p x.side x.m := by
  cases hs : x.side with
  | false =>
    have hb := Nat.mul_le_mul_left p (show 2 ≤ x.m by omega)
    simp only [start, shift, Bool.false_eq_true, ite_false]
    omega
  | true =>
    have ho := hx.odd hs
    have hb := Nat.mul_le_mul_left p (show 3 ≤ x.m by omega)
    simp only [start, shift, ite_true]
    omega

theorem Admissible.shift_le (hx : Admissible d p g x) :
    start p x.side ≤ shift p x.side x.m := by
  rcases hx.positive.eq_or_lt with hm | hm
  · rw [← hm, first_shift]
  · exact (Nat.le_add_right _ _).trans (hx.later_shift hm)

theorem Admissible.source_bound (hx : Admissible d p g x) (hp : Odd p) :
    p * x.m ≤ threshold d := by
  have hk := hx.inside
  have hi := hx.index
  unfold threshold
  cases hs : x.side with
  | false =>
    rw [hs] at hk hi
    simp only [width, shift, Bool.false_eq_true, ite_false] at hk hi
    omega
  | true =>
    have ho : p % 2 = 1 := by obtain ⟨w, hw⟩ := hp; omega
    have parity : p * x.m % 2 = 1 := by rw [Nat.mul_mod, ho, hx.odd hs]
    rw [hs] at hk hi
    simp only [width, shift, ite_true] at hk hi
    omega

theorem Admissible.below_prime (hx : Admissible d p g x) (hp : Odd p)
    (hs : threshold d < p ^ 2) : x.m < p := by
  by_contra! h
  rw [pow_two] at hs
  exact hs.not_ge ((Nat.mul_le_mul_left p h).trans (hx.source_bound hp))

theorem decreasing_weight :
    ∀ n t : Fin 9, n.val ≤ t.val → weight t.val ≤ weight n.val := by decide +kernel

theorem H_antitone {n : ℕ} (d : ℕ) (hn : n ≤ t) (ht : t ≤ 8) : H d t ≤ H d n :=
  Nat.add_le_add_right (Nat.div_le_div_right (Nat.mul_le_mul_right d
    (decreasing_weight ⟨n, by omega⟩ ⟨t, by omega⟩ hn))) 13

/-- Threshold t+1. Only interval lengths use natural differences here. -/
def cap (d p t : ℕ) (s : Bool) := width d s - (H d t + start p s)

def overlap (d p t : ℕ) :=
  min (min (cap d p t false) (cap d p t true)) (min p (H d (t - 1) - H d t))

def pos (d p t : ℕ) (x : Pick) := x.k - (H d t + start p x.side)

theorem Bfin_eq (d p t : ℕ) :
    Bfin d p (t + 1) = ((cap d p t false : ℤ) + cap d p t true) := by
  simp only [Bfin, v, v₂, base, Nat.add_sub_cancel, cap, width, start,
    Bool.false_eq_true, ite_false, ite_true]
  omega

theorem Dfin_eq (d p t : ℕ) : Dfin d p (t + 1) = (overlap d p t : ℤ) := by
  by_cases ht : t = 0
  · simp [Dfin, overlap, ht]
  have hj : t + 1 ≠ 1 := by omega
  have hs : t + 1 - 2 = t - 1 := by omega
  simp only [Dfin, ite_eq_right hj, hs, v, v₂, base, Nat.add_sub_cancel,
    overlap, cap, width, start, Bool.false_eq_true, ite_false, ite_true]
  omega

theorem overlap_le (d p t : ℕ) :
    overlap d p t ≤ cap d p t false ∧ overlap d p t ≤ cap d p t true := by
  unfold overlap
  omega

theorem pair_interval (d p t a : ℕ) :
    a < overlap d p t ↔
      H d t + a < H d (t - 1) ∧ H d t + a < H d t + p ∧
      H d t + a + p < l₀ d ∧ H d t + a + (p + 1) / 2 < l₁ d := by
  simp only [overlap, cap, width, start, Bool.false_eq_true, ite_false, ite_true]
  omega

theorem Admissible.eligible (hx : Admissible d p g x) (ht : t ≤ 8) (hg : g ≤ t) :
    pos d p t x < cap d p t x.side ∧ x.k = H d t + pos d p t x + start p x.side := by
  have hw := H_antitone d (hx.lift.trans hg) ht
  have hs := hx.shift_le
  have hi := hx.index
  have ho := hx.uncovered
  have hk := hx.inside
  unfold pos cap
  omega

theorem Admissible.unique_source (hx : Admissible d p g x) (ht : t ≤ 8)
    (hg : g ≤ t) (hpair : pos d p t x < overlap d p t) :
    x.m = 1 ∧ x.key g = (t, H d t + pos d p t x, t) := by
  obtain ⟨hprev, hshort, _, _⟩ := (pair_interval _ _ _ _).mp hpair
  have hk := (hx.eligible ht hg).2
  have hi := hx.index
  have ho := hx.uncovered
  have hn := hx.lift
  have hnext := H_antitone d (hn.trans hg) ht
  have hm : x.m = 1 := by
    have hp := hx.positive
    by_contra h
    have hs := hx.later_shift (by omega)
    omega
  rw [hm, first_shift] at hi
  have he : x.n = t := by
    by_contra h
    have hw := H_antitone (n := x.n) (t := t - 1) d (by omega) (by omega)
    omega
  simp only [Pick.key, Prod.mk.injEq]
  omega

/-- Both intervals share positions 0 through c-1. The rest of the odd
interval follows the full ordinary interval of length a. -/
def slot (a c : ℕ) (s : Bool) (i : ℕ) :=
  if s then (if i < c then i else a + (i - c)) else i

theorem slot_bound {a b c i : ℕ} {s : Bool} (ha : c ≤ a) (hb : c ≤ b)
    (hi : i < if s then b else a) : slot a c s i < a + b - c := by
  cases s with
  | false =>
    simp only [slot, Bool.false_eq_true, ite_false] at hi ⊢
    omega
  | true =>
    simp only [slot, ite_true] at hi ⊢
    split <;> omega

theorem slot_collision {a b c i j : ℕ} {s z : Bool} (ha : c ≤ a)
    (hi : i < if s then b else a) (hj : j < if z then b else a)
    (he : slot a c s i = slot a c z j) : i = j ∧ (s = z ∨ i < c) := by
  cases s <;> cases z <;> simp [slot] at hi hj he ⊢
  all_goals try split at he
  all_goals try split at he
  all_goals omega

theorem Admissible.pos_bound (hx : Admissible d p g x) (ht : t ≤ 8) (hg : g ≤ t) :
    pos d p t x < if x.side then cap d p t true else cap d p t false := by
  have hp := (hx.eligible ht hg).1
  cases h : x.side <;> rw [h] at hp <;> exact hp

variable {ι : Type*} [Fintype ι] {r : ℕ → ℕ}

/-- One summand after expansion along the algebraic columns and then
by grade. Scale 9 records original rows, lower scales their homogeneous
types. A pick is used for a shifted source only below grade 9. -/
structure Term (d p : ℕ) (r : ℕ → ℕ) (ι : Type*) [Fintype ι] where
  scale : ι → ℕ
  grade : ι → ℕ
  pick : ι → Pick
  size : Fintype.card ι = 9 * d
  scale_le : ∀ i, scale i ≤ 9
  grade_le : ∀ i, grade i ≤ 9
  hom : ∀ i, scale i < 9 → scale i ≤ grade i
  count : ∀ n < 9, r n = (univ.filter (fun i => scale i = n)).card
  origins : ∀ i k, scale i = 9 → scale k = 9 → (pick i).origin = (pick k).origin → i = k
  valid : ∀ i, scale i = 9 → grade i < 9 → Admissible d p (grade i) (pick i)

def low (f : ι → ℕ) (j : ℕ) := univ.filter (fun i => f i < j)

theorem mem_low {f : ι → ℕ} {i : ι} {j : ℕ} : i ∈ low f j ↔ f i < j := by
  simp [low]

namespace Term

variable (T : Term d p r ι)

def originals (j : ℕ) := (low T.grade j).filter (fun i => T.scale i = 9)

theorem mem_originals {i : ι} {j : ℕ} :
    i ∈ T.originals j ↔ T.grade i < j ∧ T.scale i = 9 := by
  rw [originals, mem_filter, mem_low]

/-- Distinct original rows cannot both supply the same first-shift
source at the same grade in a surviving determinant term. -/
def NoCopy : Prop := ∀ i ∈ T.originals 9, ∀ k ∈ T.originals 9,
  (T.pick i).m = 1 → (T.pick k).m = 1 →
  (T.pick i).key (T.grade i) = (T.pick k).key (T.grade k) → i = k

def RankBound : Prop :=
  ∀ j ∈ Icc 1 9, ((low T.grade j).card : ℤ) ≤ Sfin d p j

def label (t : ℕ) (i : ι) : ℕ :=
  slot (cap d p t false) (overlap d p t) (T.pick i).side (pos d p t (T.pick i))

theorem label_inj (ht : t ≤ 8) (hn : T.NoCopy) :
    Set.InjOn (T.label t) (T.originals (t + 1) : Set ι) := by
  intro i hi k hk he
  obtain ⟨gi, si⟩ := (T.mem_originals).mp hi
  obtain ⟨gk, sk⟩ := (T.mem_originals).mp hk
  have gi' : T.grade i ≤ t := by omega
  have gk' : T.grade k ≤ t := by omega
  have vi := T.valid i si (by omega)
  have vk := T.valid k sk (by omega)
  obtain ⟨hpos, hs⟩ := slot_collision (overlap_le d p t).1
    (vi.pos_bound ht gi') (vk.pos_bound ht gk') he
  rcases hs with hs | hpair
  · apply T.origins i k si sk
    simp only [Pick.origin, Prod.mk.injEq]
    exact ⟨hs, by rw [(vi.eligible ht gi').2, (vk.eligible ht gk').2, hs, hpos]⟩
  obtain ⟨mi, ei⟩ := vi.unique_source ht gi' hpair
  obtain ⟨mk, ek⟩ := vk.unique_source ht gk' (hpos ▸ hpair)
  exact hn i ((T.mem_originals).mpr ⟨by omega, si⟩) k
    ((T.mem_originals).mpr ⟨by omega, sk⟩) mi mk (by rw [ei, ek, hpos])

theorem original_count (ht : t ≤ 8) (hn : T.NoCopy) :
    ((T.originals (t + 1)).card : ℤ) ≤ Bfin d p (t + 1) - Dfin d p (t + 1) := by
  obtain ⟨ha, hb⟩ := overlap_le d p t
  have hcard : (T.originals (t + 1)).card ≤
      (range (cap d p t false + cap d p t true - overlap d p t)).card := by
    apply card_le_card_of_injOn (T.label t) _ (T.label_inj ht hn)
    intro i hi
    obtain ⟨gi, si⟩ := (T.mem_originals).mp hi
    exact mem_range.mpr (slot_bound ha hb
      ((T.valid i si (by omega)).pos_bound ht (by omega)))
  rw [card_range] at hcard
  rw [Bfin_eq, Dfin_eq]
  omega

theorem scale_count {j : ℕ} (hj : j ≤ 9) : (low T.scale j).card = kept r j := by
  classical
  induction j with
  | zero => simp [low, kept]
  | succ j ih =>
    have he : low T.scale (j + 1) =
        low T.scale j ∪ univ.filter (fun i => T.scale i = j) := by
      ext i
      simp only [mem_union, mem_low, mem_filter, mem_univ, true_and]
      omega
    have hdis : Disjoint (low T.scale j) (univ.filter (fun i => T.scale i = j)) := by
      apply disjoint_left.mpr
      intro i hi hi'
      exact (mem_low.mp hi).ne (mem_filter.mp hi').2
    rw [he, card_union_of_disjoint hdis, ih (by omega), ← T.count j (by omega)]
    exact (sum_range_succ r j).symm

theorem cap_count (j : ℕ) : ((T.originals j).card : ℤ) ≤ Rfin d r := by
  have he := card_filter_add_card_filter_not (s := (univ : Finset ι))
    (fun i => T.scale i < 9)
  have hs : T.originals j ⊆ univ.filter (fun i => ¬ T.scale i < 9) := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, by rw [((T.mem_originals).mp hi).2]; omega⟩
  have hl := card_le_card hs
  rw [card_univ, T.size] at he
  change (low T.scale 9).card + _ = _ at he
  rw [T.scale_count le_rfl] at he
  unfold Rfin
  omega

theorem grade_count {j : ℕ} (hj : j ≤ 9) :
    ((low T.grade j).card : ℤ) - kept r j ≤ (T.originals j).card := by
  have he := card_filter_add_card_filter_not (s := low T.grade j) (fun i => T.scale i = 9)
  have hs : ((low T.grade j).filter (fun i => ¬ T.scale i = 9)) ⊆ low T.scale j := by
    intro i hi
    obtain ⟨hg, hn⟩ := mem_filter.mp hi
    exact mem_low.mpr ((T.hom i ((T.scale_le i).lt_of_ne hn)).trans_lt (mem_low.mp hg))
  have hl := card_le_card hs
  rw [T.scale_count hj] at hl
  unfold originals
  omega

theorem layer_bound (hn : T.NoCopy) (hr : T.RankBound) {j : ℕ} (hj : j ∈ Icc 1 9) :
    ((low T.grade j).card : ℤ) - kept r j ≤ Afin d p r j := by
  obtain ⟨h₁, h₉⟩ := mem_Icc.mp hj
  have hc := T.grade_count h₉
  refine le_min (hc.trans (T.cap_count j)) (le_min (sub_le_sub (hr j hj) le_rfl) ?_)
  apply hc.trans
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  exact T.original_count (by omega) hn

end Term

theorem levels {k : ℕ} (hk : k ≤ 9) :
    (∑ j ∈ (Icc 1 9 : Finset ℕ), if k < j then (1 : ℤ) else 0) = 9 - (k : ℤ) := by
  have he : (Icc 1 9).filter (fun j => k < j) = Ioc k 9 := by
    ext j
    simp only [mem_filter, mem_Icc, mem_Ioc]
    omega
  rw [← sum_filter, he, sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
  omega

theorem tally (f : ι → ℕ) (hf : ∀ i, f i ≤ 9) :
    (∑ i, (9 - (f i : ℤ))) = ∑ j ∈ Icc 1 9, ((low f j).card : ℤ) := by
  calc
    _ = ∑ i, ∑ j ∈ Icc 1 9, if f i < j then (1 : ℤ) else 0 :=
      sum_congr rfl (fun i _ => (levels (hf i)).symm)
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      rfl

namespace Term

variable (T : Term d p r ι)

def loss : ℤ := ∑ i, ((T.scale i : ℤ) - T.grade i)

theorem signed_identity :
    T.loss = ∑ j ∈ Icc 1 9, (((low T.grade j).card : ℤ) - kept r j) := by
  calc
    _ = (∑ i, (9 - (T.grade i : ℤ))) - ∑ i, (9 - (T.scale i : ℤ)) := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl (fun _ _ => by omega)
    _ = _ := by
      rw [tally T.grade T.grade_le, tally T.scale T.scale_le, ← sum_sub_distrib]
      exact sum_congr rfl (fun _ hj => by rw [T.scale_count (mem_Icc.mp hj).2])

theorem loss_le_F4 (hn : T.NoCopy) (hr : T.RankBound) : T.loss ≤ F4 d p r := by
  rw [T.signed_identity]
  exact sum_le_sum fun _ hj => T.layer_bound hn hr hj

open Module Polynomial

variable {K F : Type*} [Field K] [Field F] {A : Matrix ι ι K}

/-- Scalar factors on the first shift may differ between the two cusps.
Only the vector indexed by (type, source offset, grade) is shared. -/
def Shared (A : Matrix ι ι K) : Prop :=
  ∃ P : ℕ × ℕ × ℕ → ι → K, ∀ i ∈ T.originals 9, (T.pick i).m = 1 →
    ∃ b : K, A.row i = b • P ((T.pick i).key (T.grade i))

variable [Algebra K F]

/-- Each low row vanishes on the kernel of its own grade map. -/
def Factors (A : Matrix ι ι K) (f : ℕ → (ι → K) →ₗ[K] F) : Prop :=
  ∀ i, T.grade i < 9 → ∀ v, f (T.grade i) v = 0 → A.mulVec v i = 0

variable [DecidableEq ι]

theorem noCopy_of_det (hd : A.det ≠ 0) (hs : T.Shared A) : T.NoCopy := by
  obtain ⟨P, hP⟩ := hs
  intro i hi k hk mi mk he
  obtain ⟨a, ha⟩ := hP i hi mi
  obtain ⟨b, hb⟩ := hP k hk mk
  have hl := Matrix.linearIndependent_rows_of_det_ne_zero hd
  have hn : b ≠ 0 := by
    intro h
    exact hl.ne_zero k (by rw [hb, h, zero_smul])
  apply hl.eq_of_smul_apply_eq_smul_apply b a i k hn
  rw [ha, hb, he, smul_comm]

theorem loss_le_of_det (hd : A.det ≠ 0) (hs : T.Shared A) (hr : T.RankBound) :
    T.loss ≤ F4 d p r :=
  T.loss_le_F4 (T.noCopy_of_det hd hs) hr

theorem low_le_joint (hd : A.det ≠ 0) {f : ℕ → (ι → K) →ₗ[K] F}
    (hf : T.Factors A f) {j : ℕ} (hj : j ≤ 9) :
    (low T.grade j).card ≤ finrank K (LinearMap.range (Pole.joint f j)) := by
  let M := A.submatrix (fun i : ↥(low T.grade j) => i.val) id
  have li : LinearIndependent K M.row :=
    (Matrix.linearIndependent_rows_of_det_ne_zero hd).comp
      (fun i : ↥(low T.grade j) => i.val) Subtype.val_injective
  have he : finrank K (LinearMap.range M.mulVecLin) = (low T.grade j).card := by
    rw [← Matrix.rank, li.rank_matrix, Fintype.card_coe]
  have hk : LinearMap.ker (Pole.joint f j) ≤ LinearMap.ker M.mulVecLin := by
    intro v hv
    apply LinearMap.mem_ker.mpr
    funext i
    have hg := mem_low.mp i.property
    exact hf i.val (hg.trans_le hj) v ((Pole.mem_ker_joint f).mp hv _ hg)
  have h₁ := Submodule.finrank_mono hk
  have h₂ := M.mulVecLin.finrank_range_add_finrank_ker
  have h₃ := (Pole.joint f j).finrank_range_add_finrank_ker
  omega

theorem loss_le_of_joint (hd : A.det ≠ 0) (hs : T.Shared A)
    {f : ℕ → (ι → K) →ₗ[K] F} (hf : T.Factors A f)
    (hr : ∀ j ∈ Icc 1 9, (finrank K (LinearMap.range (Pole.joint f j)) : ℤ) ≤ Sfin d p j) :
    T.loss ≤ F4 d p r := by
  apply T.loss_le_of_det hd hs
  intro j hj
  exact (Int.ofNat_le.mpr (T.low_le_joint hd hf (mem_Icc.mp hj).2)).trans (hr j hj)

variable [Algebra K[X] F] [IsFractionRing K[X] F] [IsScalarTower K K[X] F]

/-- The polynomial representation and the degree of the denominator give
the precise integer bound for the low rows via the joint jet maps. -/
theorem loss_le_of_jets (hd : A.det ≠ 0) (hs : T.Shared A)
    {f : ℕ → (ι → K) →ₗ[K] F} (hf : T.Factors A f) {g h : K[X]}
    (hc : IsCoprime g h) (hh : h ≠ 0) (hg : g.natDegree ≤ h.natDegree + 1)
    (hdeg : h.natDegree = p / 12) (a : ℕ → F) (ha : ∀ i < 9, a i ≠ 0)
    (hrow : ∀ v, ∃ P : K[X][X], Pole.Bounded P 8 (d + 8) ∧
      ∀ i < 9, f i v = a i * Pole.jet F g h P i) :
    T.loss ≤ F4 d p r := by
  apply T.loss_le_of_joint hd hs hf
  intro j hj
  have hj' := (mem_Icc.mp hj).2
  have hr := Pole.joint_rank (m := 8) (D := d + 8) (j := j) f hc hh hg hj' a
    (fun i hi => ha i (hi.trans_le hj')) (by
      intro v
      obtain ⟨P, hP, he⟩ := hrow v
      exact ⟨P, hP, fun i hi => he i (hi.trans_le hj')⟩)
  rw [hdeg] at hr
  exact (Int.ofNat_le.mpr hr).trans_eq (Pole.sum_width_eight d p j)

end Term

#print axioms ordinary_match
#print axioms odd_match
#print axioms first_shift
#print axioms Admissible.later_shift
#print axioms Admissible.shift_le
#print axioms Admissible.source_bound
#print axioms Admissible.below_prime
#print axioms decreasing_weight
#print axioms H_antitone
#print axioms Bfin_eq
#print axioms Dfin_eq
#print axioms overlap_le
#print axioms pair_interval
#print axioms Admissible.eligible
#print axioms Admissible.unique_source
#print axioms slot_bound
#print axioms slot_collision
#print axioms Admissible.pos_bound
#print axioms mem_low
#print axioms Term.mem_originals
#print axioms Term.label_inj
#print axioms Term.original_count
#print axioms Term.scale_count
#print axioms Term.cap_count
#print axioms Term.grade_count
#print axioms Term.layer_bound
#print axioms levels
#print axioms tally
#print axioms Term.signed_identity
#print axioms Term.loss_le_F4
#print axioms Term.noCopy_of_det
#print axioms Term.loss_le_of_det
#print axioms Term.low_le_joint
#print axioms Term.loss_le_of_joint
#print axioms Term.loss_le_of_jets

end DyadicNine.OddGrade
