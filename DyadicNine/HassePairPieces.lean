module

public import DyadicNine.HassePair
public import DyadicNine.HassePairLabel
public import DyadicNine.HassePairWeights
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
A finite expansion of a jet row modulo a prescribed space of covered
rows. Each grade below nine records its exact common row before the
scalar is applied. Grade nine stores an arbitrary integral contribution.
-/

@[expose] public noncomputable section
namespace DyadicNine.HassePair

open Polynomial DoubleParameter OddGrade Finset
set_option synthInstance.maxHeartbeats 175000
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

abbrev Vector (d : ℕ) := Jets d → ℚ

def logRow (d : ℕ) (n : Fin 9) (i : ℕ) : Vector d :=
  fun b => (logs (column d (.inr b)) n).coeff (2 * (DoubleParameter.start d + i))

structure Piece (d : ℕ) where
  grade : ℕ
  pick : Pick
  jet : Vector d

variable (F : Type*) [Field F] [Algebra ℚ[X] F] [IsFractionRing ℚ[X] F]
  [Algebra ℚ F] [IsScalarTower ℚ ℚ[X] F]

def common (d p : ℕ) (h : ℚ[X]) (key : ℕ × ℕ × ℕ) : Vector d :=
  Hasse.gradeRow F p h d key.1 key.2.2 (DoubleParameter.start d + key.2.1)

def LocalRows (d p : ℕ) (h : ℚ[X]) : Prop :=
  ∀ n g : ℕ, g ≤ 8 → ∀ k b, 0 ≤ padicValRat p (Hasse.gradeRow F p h d n g k b)

structure Allowed {d : ℕ} (p : ℕ) (h : ℚ[X]) (r : RowLabel) (w : Piece d) : Prop where
  grade_le : w.grade ≤ 9
  hom : RowLabel.scale r < 9 → RowLabel.scale r ≤ w.grade
  origin : RowLabel.scale r = 9 → w.pick.origin = RowLabel.origin r
  valid : RowLabel.scale r = 9 → w.grade < 9 → Admissible d p w.grade w.pick
  integral : ∀ b, ∃ y : ℚ, (p : ℚ)^RowLabel.scale r * w.jet b = (p : ℚ)^w.grade * y ∧
    0 ≤ padicValRat p y
  multiple : w.grade < 9 → ∃ x : ℚ, w.jet = x • common F d p h (w.pick.key w.grade)

def Split {d : ℕ} (p : ℕ) (h : ℚ[X]) (r : RowLabel) (U : Submodule ℚ (Vector d))
    (v : Vector d) : Prop :=
  ∃ (l : ℕ) (w : Fin l → Piece d), (∀ i, Allowed F p h r (w i)) ∧
    (∑ i, (w i).jet) - v ∈ U

variable {F} {d p : ℕ} {h : ℚ[X]} {r : RowLabel} {U : Submodule ℚ (Vector d)} {v v' : Vector d}

theorem Split.covered (hv : v ∈ U) : Split F p h r U v := by
  refine ⟨0, Fin.elim0, fun i => Fin.elim0 i, ?_⟩
  simpa using U.neg_mem hv

theorem Split.one {g : ℕ} {a : Pick} (hw : Allowed F p h r (⟨g,a,v⟩ : Piece d)) :
    Split F p h r U v := by
  refine ⟨1, fun _ => ⟨g,a,v⟩, fun _ => hw, ?_⟩
  simp

theorem Split.add (hv : Split F p h r U v) (hv' : Split F p h r U v') :
    Split F p h r U (v + v') := by
  obtain ⟨l, w, hw, he⟩ := hv
  obtain ⟨l', w', hw', he'⟩ := hv'
  refine ⟨l+l', Fin.append w w', ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun j => ?_) (fun k => ?_) i
    · rw [Fin.append_left]
      exact hw _
    rw [Fin.append_right]
    exact hw' _
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rw [add_sub_add_comm]
    exact U.add_mem he he'

theorem Split.sum {ι : Type*} {s : Finset ι} {f : ι → Vector d}
    (hf : ∀ i ∈ s, Split F p h r U (f i)) : Split F p h r U (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact .covered (U.zero_mem)
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (hf i (mem_insert_self i s)).add (ih fun j hj => hf j (mem_insert_of_mem hj))

theorem Split.remainder {s : Bool} {k : ℕ} (hv : ∀ b, 0 ≤ padicValRat p (v b)) :
    Split F p h (.inl (s,k)) U v := by
  refine Split.one (g := 9) (a := ⟨s,k,0,0,0⟩) ⟨le_rfl, fun _ => le_rfl, fun _ => rfl,
    fun _ hlt => (lt_irrefl 9 hlt).elim, fun b => ⟨v b, rfl, hv b⟩, ?_⟩
  exact fun hlt => (lt_irrefl 9 hlt).elim

theorem log_local [Fact p.Prime] (n : Fin 9) (i : ℕ) (b : Jets d) :
    0 ≤ padicValRat p (logRow d n i b) := by
  apply Hasse.valuation_nonneg
  exact bot_le (a := Hasse.integers p) (DeltaIntegral.mem_coeffs.mp
    ((column_valid (.inr b)).logs_mem n) _)

variable (F) [CharZero F]

theorem log_grades (hp : 11 ≤ p) (d : ℕ) (h : ℚ[X]) (n : Fin 9) (i : ℕ) :
    (p : ℚ)^n.val • logRow d n i =
      ∑ g ∈ Icc n.val 8, (p : ℚ)^g • common F d p h (n.val,i,g) := by
  funext b
  rw [Pi.smul_apply, smul_eq_mul, logRow, Finset.sum_apply]
  change (p : ℚ)^n.val *
    (logs (DeltaIntegral.jetColumn b.1.val b.2.val) n).coeff _ = _
  rw [← jet_column F, LevelTwo.dbl, LaurentEuler.coeff_expand]
  exact Hasse.homogeneous_entry F hp h (by omega : n.val ≤ 8) _ b

variable {F}

theorem Split.graded (hp : p.Prime) (hp' : 11 ≤ p) (hl : LocalRows F d p h)
    (n : Fin 9) (a : Pick) (han : a.n = n.val)
    (hh : RowLabel.scale r < 9 → RowLabel.scale r ≤ n.val)
    (ho : RowLabel.scale r = 9 → a.origin = RowLabel.origin r)
    (ha : RowLabel.scale r = 9 → ∀ g, n.val ≤ g → Admissible d p g a)
    {x : ℚ} (hx : 0 ≤ padicValRat p x)
    (he : (p : ℚ)^RowLabel.scale r • v = x • (p : ℚ)^n.val • logRow d n a.i) :
    Split F p h r U v := by
  let b := fun g : ℕ => x * (p : ℚ)^g / (p : ℚ)^RowLabel.scale r
  have h0 : (p : ℚ)^RowLabel.scale r ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hb (g : ℕ) : (p : ℚ)^RowLabel.scale r * b g = x * (p : ℚ)^g :=
    mul_div_cancel₀ _ h0
  have hv : v = ∑ g ∈ Icc n.val 8, b g • common F d p h (a.key g) := by
    apply smul_right_injective (Vector d) h0
    dsimp only
    rw [he, log_grades F hp' d h, smul_sum, smul_sum]
    refine sum_congr rfl fun g _ => ?_
    rw [smul_smul, smul_smul, hb, Pick.key, han]
  rw [hv]
  apply Split.sum
  intro g hg
  obtain ⟨hng, hg8⟩ := mem_Icc.mp hg
  refine Split.one (g := g) (a := a) ⟨hg8.trans (by decide), fun hlt => (hh hlt).trans hng,
    ho, fun hr _ => ha hr g hng, ?_, fun _ => ⟨b g, rfl⟩⟩
  intro j
  refine ⟨x * common F d p h (a.key g) j, ?_, local_mul hp hx (hl _ g hg8 _ j)⟩
  change (p : ℚ)^RowLabel.scale r * (b g * common F d p h (a.key g) j) = _
  rw [← mul_assoc, hb]
  ring

theorem Split.homogeneous (hp : p.Prime) (hp' : 11 ≤ p) (hl : LocalRows F d p h)
    (n : Fin 9) (i : ℕ) :
    Split F p h (.inr (n,i)) (⊥ : Submodule ℚ (Vector d)) (logRow d n i) := by
  apply Split.graded (r := .inr (n,i)) hp hp' hl n ⟨false,0,n.val,i,0⟩ rfl (fun _ => le_rfl)
    (fun he => (n.isLt.ne he).elim) (fun he => (n.isLt.ne he).elim)
    (x := 1) (by simp)
  rw [one_smul]
  rfl

#print axioms Split.covered
#print axioms Split.one
#print axioms Split.add
#print axioms Split.sum
#print axioms Split.remainder
#print axioms log_local
#print axioms log_grades
#print axioms Split.graded
#print axioms Split.homogeneous

end DyadicNine.HassePair
end

