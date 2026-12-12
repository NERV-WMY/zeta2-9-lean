module

public import DyadicNine.DyadicDetData
public import DyadicNine.DyadicDetBound

/-!
A determinant expansion with a common lower bound on its surviving
terms. The first set of indices is separate for each cusp and the
second set is common to both.
-/

@[expose] public noncomputable section
namespace DyadicNine.DyadicDet

open Finset DoubleParameter RowLabel OddDet

set_option maxHeartbeats 750000
set_option maxRecDepth 4096

variable {ι α : Type*} [Fintype ι]

theorem det_step [DecidableEq ι] (M : Matrix ι ι ℚ) (T : ι → Finset α)
    (p : ι → α → ℚ) (u : ι → α → ι → ℚ) (w : ι → α → ℤ) (B : ℤ)
    (he : ∀ i j, M i j = ∑ k ∈ T i, p i k * u i k j)
    (hp : ∀ i k, k ∈ T i → OddDet.AtLeast 2 (w i k) (p i k))
    (hb : ∀ q : ι → α, (∀ i, q i ∈ T i) →
      (Matrix.of (fun i => u i (q i))).det ≠ 0 →
      OddDet.AtLeast 2 (B - ∑ i, w i (q i)) (Matrix.of (fun i => u i (q i))).det) :
    OddDet.AtLeast 2 B M.det := by
  let piece (i : ι) (k : ↥(T i)) (j : ι) : ℚ := p i k.val * u i k.val j
  have hex : M.det = ∑ z : ∀ i, ↥(T i), (Matrix.of fun i => piece i (z i)).det := by
    have hM : M = Matrix.of (fun i => ∑ k : ↥(T i), piece i k) := by
      ext i j
      rw [he, Matrix.of_apply]
      simp only [Finset.sum_apply]
      exact (sum_attach (T i) fun k => p i k * u i k j).symm
    rw [hM]
    exact (Matrix.detRowAlternating (R := ℚ) (n := ι)).toMultilinearMap.map_sum piece
  rw [hex]
  apply OddDet.AtLeast.sum Nat.prime_two
  intro z _
  let q := fun i => (z i).val
  let A := Matrix.of fun i => u i (q i)
  have hq : ∀ i, q i ∈ T i := fun i => (z i).property
  change OddDet.AtLeast 2 B (Matrix.of fun i j => p i (q i) * A i j).det
  rw [Matrix.det_mul_column (fun i => p i (q i)) A]
  by_cases h : A.det = 0
  · rw [h, mul_zero]
    exact OddDet.AtLeast.zero _ _
  have hw := OddDet.AtLeast.prod (S := univ) (w := fun i => w i (q i))
    (f := fun i => p i (q i)) Nat.prime_two (fun i _ => hp i _ (hq i))
  exact (OddDet.AtLeast.mul Nat.prime_two hw (hb q hq h)).mono (by omega)

def side (r : ι → RowLabel) (b : Bool) : Finset ι :=
  univ.filter fun i => Retention.block (r i) = .inl b

theorem mem_side {r : ι → RowLabel} {b : Bool} {i : ι} :
    i ∈ side r b ↔ ∃ t, r i = .inl (b,t) := by
  simp only [side, mem_filter, mem_univ, true_and]
  rcases r i with ⟨a,t⟩ | v <;> simp [Retention.block]

variable [DecidableEq ι]

def cusps (r : ι → RowLabel) : Finset ι := side r false ∪ side r true

theorem mem_cusps {r : ι → RowLabel} {i : ι} :
    i ∈ cusps r ↔ ∃ b t, r i = .inl (b,t) := by
  rw [cusps, mem_union, mem_side, mem_side]
  constructor
  · rintro (⟨t,h⟩ | ⟨t,h⟩)
    · exact ⟨false,t,h⟩
    exact ⟨true,t,h⟩
  rintro ⟨_|_,t,h⟩
  · exact Or.inl ⟨t,h⟩
  exact Or.inr ⟨t,h⟩

omit [DecidableEq ι] in
theorem disjoint_side (r : ι → RowLabel) : Disjoint (side r false) (side r true) := by
  rw [disjoint_left]
  intro i hi hj
  obtain ⟨t,h⟩ := mem_side.mp hi
  obtain ⟨u,g⟩ := mem_side.mp hj
  rw [h] at g
  exact Bool.false_ne_true (Prod.mk.inj (Sum.inl.inj g)).1

theorem card_cusps (r : ι → RowLabel) :
    (cusps r).card = (side r false).card + (side r true).card :=
  card_union_of_disjoint (disjoint_side r)

theorem sum_cusps (r : ι → RowLabel) (w : ι → ℤ)
    (h : ∀ i v, r i = .inr v → w i = 0) :
    ∑ i, w i = ∑ i ∈ cusps r, w i := by
  symm
  refine sum_subset (subset_univ _) ?_
  intro i _ hi
  rcases e : r i with ⟨b,t⟩ | v
  · exact (hi (mem_cusps.mpr ⟨b,t,e⟩)).elim
  exact h i v e

def firstGain : RowLabel → ℤ → ℤ
  | .inl (b,_), k => 8*k - charge b
  | .inr _, _ => 0

def nextGain : RowLabel → ℕ → ℤ
  | .inl _, l => 8*(l:ℤ)
  | .inr _, _ => 0

def lastGain (d : ℕ) : RowLabel → ℤ
  | .inl _ => budget d
  | .inr _ => 0

theorem total_cost (d : ℕ) (r : ι → RowLabel) (k : ι → ℤ) (l : ι → ℕ)
    (hi : ∀ b, Set.InjOn k (side r b))
    (hk : ∀ b i, i ∈ side r b → floorKey d b < k i)
    (hj : Set.InjOn l (cusps r)) (hl : ∀ i ∈ cusps r, d+12 < l i) :
    jetBound d (side r false).card (side r true).card ≤
      (∑ i, (firstGain (r i) (k i) + nextGain (r i) (l i))) +
      ∑ i, lastGain d (r i) := by
  have hside (b : Bool) :
      cost (floorKey d b) (charge b) (side r b).card ≤
        ∑ i ∈ side r b, firstGain (r i) (k i) := by
    refine (distinct_cost _ _ _ _ (hi b) (hk b)).trans_eq ?_
    refine sum_congr rfl ?_
    intro i h
    obtain ⟨t,e⟩ := mem_side.mp h
    rw [e, firstGain]
  have hc : cost (d+12) 0 (cusps r).card ≤ ∑ i ∈ cusps r, nextGain (r i) (l i) := by
    have hu : Set.InjOn (fun i => (l i : ℤ)) (cusps r) :=
      fun _ hp _ hq he => hj hp hq (Int.ofNat_inj.mp he)
    have hv : ∀ i ∈ cusps r, (d:ℤ)+12 < (l i:ℤ) := fun i h => by
      have := hl i h
      omega
    refine (distinct_cost _ _ _ _ hu hv).trans_eq ?_
    refine sum_congr rfl ?_
    intro i h
    obtain ⟨b,t,e⟩ := mem_cusps.mp h
    rw [e, nextGain, sub_zero]
  have hlast : ∑ i ∈ cusps r, lastGain d (r i) = ((cusps r).card:ℤ) * budget d := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl ?_
    intro i h
    obtain ⟨b,t,e⟩ := mem_cusps.mp h
    rw [e, lastGain]
  rw [sum_add_distrib,
    sum_cusps r (fun i => firstGain (r i) (k i)) (by intro i v e; rw [e,firstGain]),
    sum_cusps r (fun i => nextGain (r i) (l i)) (by intro i v e; rw [e,nextGain]),
    sum_cusps r (fun i => lastGain d (r i)) (by intro i v e; rw [e,lastGain]), hlast]
  rw [card_cusps, Nat.cast_add, jetBound]
  rw [card_cusps] at hc
  refine add_le_add (add_le_add ?_ hc) le_rfl
  simpa only [cusps, sum_union (disjoint_side r)] using add_le_add (hside false) (hside true)

#print axioms det_step
#print axioms side
#print axioms mem_side
#print axioms cusps
#print axioms mem_cusps
#print axioms disjoint_side
#print axioms card_cusps
#print axioms sum_cusps
#print axioms firstGain
#print axioms nextGain
#print axioms lastGain
#print axioms total_cost

end DyadicNine.DyadicDet
end
