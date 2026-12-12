module

public import DyadicNine.HassePairPieces
import Mathlib.Tactic.Ring

/-!
Covered source offsets go into the retained homogeneous span. An uncovered
offset either has a local scalar, giving grade nine, or comes from a
positive multiple of p and is expanded in grades n through eight.
-/

@[expose] public noncomputable section
namespace DyadicNine.HassePair

open Polynomial DoubleParameter OddGrade Finset
set_option synthInstance.maxHeartbeats 175000
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

def onJets (d : ℕ) (x : ℚ) (r : RowLabel) : Vector d :=
  fun b => RowLabel.eval d x r (.inr b)

def charge (d p : ℕ) (x : ℚ) : RowLabel → ℕ
  | .inl (s,k) => cost d p x s k
  | .inr _ => 0

def Space (d : ℕ) (U : Submodule ℚ (Vector d)) : Prop :=
  ∀ (n : Fin 9) (i : ℕ), i < OddRound.H d n.val → logRow d n i ∈ U

variable {d k p i : ℕ} {x : ℚ} {s : Bool} {r : RowLabel} {U : Submodule ℚ (Vector d)}

theorem original_sum (d p : ℕ) (x : ℚ) (s : Bool) (k : ℕ) :
    (p : ℚ)^cost d p x s k • onJets d x (.inl (s,k)) =
      ∑ n : Fin 9, ∑ i ∈ range (cutoff s k),
        scalar d p x s k n.val (source s k i) • logRow d n i := by
  funext b
  have h : onJets d x (.inl (s,k)) b =
      (original x s (column d (.inr b))).coeff (target d s k) := by cases s <;> rfl
  rw [Pi.smul_apply, smul_eq_mul, h, original_column, mul_sum, Finset.sum_apply]
  refine sum_congr rfl fun n _ => ?_
  rw [mul_sum, Finset.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, scalar, logRow]
  ring

variable {F : Type*} [Field F] [Algebra ℚ[X] F] [IsFractionRing ℚ[X] F]
  [Algebra ℚ F] [IsScalarTower ℚ ℚ[X] F] [CharZero F] {h : ℚ[X]}

theorem Split.offset (hp : p.Prime) (hp' : 11 ≤ p) (ht : OddRound.threshold d < p^2)
    (hl : LocalRows F d p h) (hs : Space d U) (hk : k < width d s)
    (hi : i < cutoff s k) (x : ℚ) (n : Fin 9) :
    Split F p h (.inl (s,k)) U (scalar d p x s k n.val (source s k i) • logRow d n i) := by
  let : Fact p.Prime := ⟨hp⟩
  rcases lt_or_ge i (OddRound.H d n.val) with hc | hu
  · exact .covered (U.smul_mem _ (hs n i hc))
  have ho : p ≠ 2 := by omega
  have hr (hi' : 0 ≤ padicValRat p (scalar d p x s k n.val (source s k i))) :
      Split F p h (.inl (s,k)) U (scalar d p x s k n.val (source s k i) • logRow d n i) :=
    .remainder fun b => local_mul hp hi' (log_local n i b)
  by_cases hm0 : source s k i = 0
  · exact hr (scalar_zero hp hk hi hm0 hu x)
  by_cases hpm : p ∣ source s k i
  · obtain ⟨m,hm⟩ := hpm
    have hm' : 0 < p*m := by omega
    have he : p*m ≤ OddRound.threshold d := hm ▸ source_bound hi hk
    rw [hm]
    apply Split.graded (r := .inl (s,k)) hp hp' hl n ⟨s,k,n.val,i,m⟩ rfl
      (fun hlt => (lt_irrefl 9 hlt).elim) (fun _ => rfl)
      (fun _ _ hg => admissible (hp.odd_of_ne_two ho) hk hi hm hm' hu hg)
      (peeled_local hp ho ht he hm' x s k n.val)
    rw [RowLabel.scale, smul_smul, smul_smul, peel]
  exact hr (scalar_unit hp ho hpm _ _ _ _ _)

theorem Split.label (hp : p.Prime) (hp' : 11 ≤ p) (ht : OddRound.threshold d < p^2)
    (hl : LocalRows F d p h) (hs : Space d U) (hv : RowLabel.Valid d r) (x : ℚ) :
    Split F p h r (if RowLabel.scale r < 9 then ⊥ else U)
      ((p : ℚ)^charge d p x r • onJets d x r) := by
  rcases r with ⟨s,k⟩ | ⟨n,i⟩
  · rw [RowLabel.scale, ite_eq_right (lt_irrefl _), charge, original_sum]
    exact .sum fun n _ => .sum fun _ hi => .offset hp hp' ht hl hs hv (mem_range.mp hi) x n
  rw [RowLabel.scale, ite_eq_left n.isLt, charge, pow_zero, one_smul]
  exact .homogeneous hp hp' hl n i

omit [CharZero F] in
theorem Allowed.factors {w : Piece d} (hw : Allowed F p h r w)
    (hg : w.grade < 9) (v : Vector d) (hv : Hasse.packed F p h d w.grade v = 0) :
    w.jet ⬝ᵥ v = 0 := by
  obtain ⟨y,hy⟩ := hw.multiple hg
  rw [hy, smul_dotProduct, common, Pick.key, Hasse.grade_factors F p h _ _ _ hv, smul_zero]

theorem log_alg_zero (d : ℕ) (x : ℚ) (n : Fin 9) (i : ℕ) (a : Alg d) :
    RowLabel.eval d x (.inr (n,i)) (.inl a) = 0 := by
  change (logs (DeltaIntegral.algebraicColumn a.1.val a.2.val) n).coeff _ = _
  rw [DeltaIntegral.logs_algebraic, Pi.zero_apply, HahnSeries.coeff_zero]

theorem algebraic_local (hp : p.Prime) (ho : p ≠ 2) (x : ℚ) (r : RowLabel) (a : Alg d) :
    0 ≤ padicValRat p (RowLabel.eval d x r (.inl a)) := by
  let : Fact p.Prime := ⟨hp⟩
  rcases r with ⟨_|_,k⟩ | ⟨n,i⟩
  · change 0 ≤ padicValRat p
      ((row₀ x (DeltaIntegral.algebraicColumn a.1.val a.2.val)).coeff _)
    rw [DeltaIntegral.row₀_algebraic]
    apply Hasse.valuation_nonneg
    exact DeltaIntegral.mem_coeffs.mp (DeltaIntegral.laurent_le _
      (DeltaIntegral.dbl_mem (DeltaIntegral.laurent.mul_mem
        (DeltaIntegral.laurent.pow_mem DeltaIntegral.j_mem _)
        (DeltaIntegral.laurent.pow_mem (DeltaIntegral.power_le DeltaIntegral.x_mem) _)))) _
  · exact nonnegative (OddRanges.dyadic_integral hp ho
      ⟨_, DeltaIntegral.row₁_algebraic_den x a.1.val a.2.val _⟩)
  rw [log_alg_zero]
  simp

#print axioms original_sum
#print axioms Split.offset
#print axioms Split.label
#print axioms Allowed.factors
#print axioms log_alg_zero
#print axioms algebraic_local

end DyadicNine.HassePair
end

