module

public import DyadicNine.DyadicDetRows

/-!
Expansion of the actual jet block after the algebraic subtraction.
Logarithmic rows are kept fixed in both multilinear expansions.
-/

@[expose] public noncomputable section
namespace DyadicNine.DyadicDet

open Finset DoubleParameter RowLabel

set_option maxHeartbeats 850000
set_option maxRecDepth 4096

variable {d : ℕ} {s : ℚ}

def Ready (d : ℕ) (r : Jet d → RowLabel) : Prop :=
  ∀ i b t, r i = .inl (b,t) → t < OddGrade.width d b ∧ (b = false → 3*(d+12) ≤ t)

theorem fixed (e : Jet d → Retention.Algebraic d → ℚ) (v : Fin 9 × ℕ) (j : Jet d) :
    residual d s e (.inr v) j = eval d s (.inr v) (.inr j) := by
  have h (i : Retention.Algebraic d) : eval d s (.inr v) (.inl i) = 0 :=
    congrFun (Retention.restrict_log d s v.1 v.2) i
  simp only [residual, h, zero_mul, sum_const_zero, sub_zero]

theorem integral_log (d : ℕ) (s : ℚ) (v : Fin 9 × ℕ) (j : Jet d) :
    OddDet.AtLeast 2 0 (eval d s (.inr v) (.inr j)) := by
  have h := (column_valid (d := d) (.inr j)).logs_mem v.1
  obtain ⟨z,hz⟩ := DeltaIntegral.mem_laurent.mp h (2*(start d + v.2))
  change OddDet.AtLeast 2 0 ((logs (column d (.inr j)) v.1).coeff (2*(start d + v.2)))
  rw [← hz]
  exact OddDet.AtLeast.intCast 2 z

def outerKeys (E : Expansion d s) : RowLabel → Finset ℤ
  | .inl (b,t) => E.terms b t
  | .inr _ => {0}

def outerScalar (E : Expansion d s) : RowLabel → ℤ → ℚ
  | .inl (b,t), k => E.mult b t k
  | .inr _, _ => 1

def middle (E : Expansion d s) : RowLabel → ℤ → Jet d → ℚ
  | .inl (b,_), k, j => ∑ l ∈ E.sources, E.weight b k l * E.coeff l j
  | .inr v, _, j => eval d s (.inr v) (.inr j)

def innerKeys (E : Expansion d s) : RowLabel → Finset ℕ
  | .inl _ => E.sources.filter (fun l => d+12 < l)
  | .inr _ => {0}

def innerScalar (E : Expansion d s) : RowLabel → ℤ → ℕ → ℚ
  | .inl (b,_), k, l => E.weight b k l
  | .inr _, _, _ => 1

def finalRow (E : Expansion d s) : RowLabel → ℕ → Jet d → ℚ
  | .inl _, l, j => E.coeff l j
  | .inr v, _, j => eval d s (.inr v) (.inr j)

def reduced (E : Expansion d s) (r : Jet d → RowLabel) : Matrix (Jet d) (Jet d) ℚ :=
  Matrix.of fun i => residual d s E.elim (r i)

variable (E : Expansion d s) (r : Jet d → RowLabel)

theorem outer_eq (hr : Ready d r) (i j : Jet d) :
    reduced E r i j = ∑ k ∈ outerKeys E (r i), outerScalar E (r i) k * middle E (r i) k j := by
  rw [reduced, Matrix.of_apply]
  rcases e : r i with ⟨b,t⟩ | v
  · obtain ⟨ht,hf⟩ := hr i b t e
    exact E.rows b t ht hf j
  simp [fixed, outerKeys, outerScalar, middle]

theorem inner_eq (a : RowLabel) (k : ℤ) (j : Jet d) :
    middle E a k j = ∑ l ∈ innerKeys E a, innerScalar E a k l * finalRow E a l j := by
  rcases a with ⟨b,t⟩ | v
  · simp only [middle, innerKeys, innerScalar, finalRow]
    symm
    apply sum_subset (filter_subset _ _)
    intro i hi hn
    have hs : i ≤ d+12 := le_of_not_gt fun h => hn (mem_filter.mpr ⟨hi,h⟩)
    rw [E.support b k i hs, zero_mul]
  simp [middle, innerKeys, innerScalar, finalRow]

theorem unit_bound : OddDet.AtLeast 2 0 1 := OddDet.AtLeast.integral (by simp)

theorem outer_bound (a : RowLabel) (k : ℤ) (hk : k ∈ outerKeys E a) :
    OddDet.AtLeast 2 0 (outerScalar E a k) := by
  rcases a with ⟨b,t⟩ | v
  · exact E.integral b t k hk
  exact unit_bound

theorem inner_bound (a : RowLabel) (k : ℤ) (hk : k ∈ outerKeys E a)
    (l : ℕ) (hl : l ∈ innerKeys E a) :
    OddDet.AtLeast 2 (firstGain a k + nextGain a l) (innerScalar E a k l) := by
  rcases a with ⟨b,t⟩ | v
  · obtain ⟨hl,he⟩ := mem_filter.mp hl
    exact E.gain b k l (E.above b t k hk) he hl
  simpa only [firstGain, nextGain, zero_add, innerScalar] using unit_bound

theorem last_bound (a : RowLabel) (l : ℕ) (hl : l ∈ innerKeys E a) (j : Jet d) :
    OddDet.AtLeast 2 (lastGain d a) (finalRow E a l j) := by
  rcases a with ⟨b,t⟩ | v
  · exact E.loss l (mem_filter.mp hl).1 j
  exact integral_log d s v j

theorem first_distinct (k : Jet d → ℤ)
    (hn : (Matrix.of fun i => middle E (r i) (k i)).det ≠ 0) (b : Bool) :
    Set.InjOn k (side r b) := by
  intro i hi j hj h
  obtain ⟨t,ht⟩ := mem_side.mp hi
  obtain ⟨u,hu⟩ := mem_side.mp hj
  by_contra he
  apply hn
  apply Matrix.det_zero_of_row_eq he
  change middle E (r i) (k i) = middle E (r j) (k j)
  rw [ht,hu,h]
  rfl

theorem joint_distinct (l : Jet d → ℕ)
    (hn : (Matrix.of fun i => finalRow E (r i) (l i)).det ≠ 0) :
    Set.InjOn l (cusps r) := by
  intro i hi j hj h
  obtain ⟨b,t,ht⟩ := mem_cusps.mp hi
  obtain ⟨c,u,hu⟩ := mem_cusps.mp hj
  by_contra he
  apply hn
  apply Matrix.det_zero_of_row_eq he
  change finalRow E (r i) (l i) = finalRow E (r j) (l j)
  rw [ht,hu,h]
  rfl

theorem reduced_bound (hr : Ready d r) :
    OddDet.AtLeast 2 (jetBound d (side r false).card (side r true).card) (reduced E r).det := by
  refine det_step _ (fun i => outerKeys E (r i)) (fun i => outerScalar E (r i))
    (fun i => middle E (r i)) (fun _ _ => 0) _ (outer_eq E r hr)
    (fun i => outer_bound E (r i)) ?_
  intro k hk hd
  rw [sum_const_zero, sub_zero]
  refine det_step _ (fun i => innerKeys E (r i))
    (fun i => innerScalar E (r i) (k i)) (fun i => finalRow E (r i))
    (fun i l => firstGain (r i) (k i) + nextGain (r i) l) _
    (fun i => inner_eq E (r i) (k i)) (fun i => inner_bound E (r i) (k i) (hk i)) ?_
  intro l hl hn
  have hk' (b : Bool) (i : Jet d) (hi : i ∈ side r b) : floorKey d b < k i := by
    obtain ⟨t,h⟩ := mem_side.mp hi
    have he := hk i
    rw [h] at he
    exact E.above b t _ he
  have hl' (i : Jet d) (hi : i ∈ cusps r) : d+12 < l i := by
    obtain ⟨b,t,h⟩ := mem_cusps.mp hi
    have he := hl i
    rw [h, innerKeys] at he
    exact (mem_filter.mp he).2
  have h := total_cost d r k l (first_distinct E r k hd) hk' (joint_distinct E r l hn) hl'
  have hb := OddDet.AtLeast.det Nat.prime_two
    (Matrix.of fun i => finalRow E (r i) (l i)) (fun i => lastGain d (r i))
    (fun i => last_bound E (r i) (l i) (hl i))
  exact hb.mono (sub_le_iff_le_add'.mpr h)

#print axioms Ready
#print axioms fixed
#print axioms integral_log
#print axioms outerKeys
#print axioms outerScalar
#print axioms middle
#print axioms innerKeys
#print axioms innerScalar
#print axioms finalRow
#print axioms reduced
#print axioms outer_eq
#print axioms inner_eq
#print axioms unit_bound
#print axioms outer_bound
#print axioms inner_bound
#print axioms last_bound
#print axioms first_distinct
#print axioms joint_distinct
#print axioms reduced_bound

end DyadicNine.DyadicDet
end
