module

public import DyadicNine.InverseElim
public import DyadicNine.DyadicDetData
public import DyadicNine.SourceRows

/-!
The two cusp families of the retained determinant use the same finite
source vector, down to the choice of the union of polynomial supports.
-/

@[expose] public noncomputable section
namespace DyadicNine.LocalExpansion

open DoubleParameter FiniteTrace Polynomial SourceRows DyadicDet
local notation "L" => LaurentSeries ℚ
set_option synthInstance.maxHeartbeats 175000
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

variable {d : ℕ} {b : ℕ → ℚ} {c : ℚ}

def poly (b : ℕ → ℚ) (d : ℕ) (j : Jet d) :=
  jetSource b (cutoff d) j.1.val j.2.val

theorem prec (s : Bool) (t : ℕ) (ht : t < OddGrade.width d s) :
    exponent d s t < 18*(d:ℤ)+218 := by
  cases s <;> simp only [exponent, OddGrade.width, OddRound.l₀, OddRound.l₁,
    OddRound.window, start, Bool.false_eq_true, ite_true, ite_false] at * <;> omega

theorem residual_eq (w : AlgebraicIndex d → ℚ) (a z : L)
    (f : AlgebraicIndex d → L) {n : ℤ} (hn : n < 18*(d:ℤ)+218)
    (h : AtLeast (18*(d:ℤ)+218) (a - ∑ i, w i • f i - z)) :
    a.coeff n - ∑ i, (f i).coeff n * w i = z.coeff n := by
  have e := h.coeff hn
  rw [HahnSeries.coeff_sub, sub_eq_zero, HahnSeries.coeff_sub, HahnSeries.coeff_sum] at e
  rw [← e]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [HahnSeries.coeff_smul, smul_eq_mul, mul_comm]

theorem residual_exists (h : TraceExpansion.Expansion c b) (d : ℕ) :
    ∃ e : Jet d → Retention.Algebraic d → ℚ,
      ∀ s t, t < OddGrade.width d s → ∀ j,
      residual d c e (.inl (s,t)) j =
        (sourcePart d s (poly b d j)).coeff (exponent d s t) := by
  let e : Jet d → Retention.Algebraic d → ℚ :=
    fun j => (eliminate h d j.1 j.2).choose
  refine ⟨e, ?_⟩
  intro s t ht j
  have h₀ := (eliminate h d j.1 j.2).choose_spec
  cases s
  · exact residual_eq (e j) _ _ (fun i => row₀ c (column d (.inl i))) (prec false t ht) h₀.1
  · exact residual_eq (e j) _ _ (fun i => row₁ c (column d (.inl i))) (prec true t ht) h₀.2

theorem source_vanish (p : ℚ[X]) (t : ℕ) (ht : t < 3*(d+12)) :
    (sourcePart d false p).coeff (exponent d false t) = 0 := by
  rw [source_first]
  apply (lower_half (lower_highPart d p)).coeff
  simp only [exponent, start, Bool.false_eq_true, ite_false]
  omega

theorem source_coeff (d : ℕ) (p : ℚ[X]) (s : Bool) (t : ℕ) {S : Finset ℕ}
    (h : p.support ⊆ S) :
    (sourcePart d s p).coeff (exponent d s t) =
      ∑ k ∈ terms d s t, mult d s t k * ∑ l ∈ S, SourceRows.weight d s k l * p.coeff l := by
  rw [sourcePart, HahnSeries.coeff_sum]
  calc
    _ = ∑ l ∈ S, (row d s l).coeff (exponent d s t) * p.coeff l := by
      refine Eq.trans (b := ∑ l ∈ p.support, (row d s l).coeff (exponent d s t) *
        p.coeff l) ?_ ?_
      · refine Finset.sum_congr rfl fun l _ => ?_
        rw [HahnSeries.coeff_smul, smul_eq_mul, mul_comm]
      · exact Finset.sum_subset h fun l _ hl => by
          rw [notMem_support_iff.mp hl, mul_zero]
    _ = _ := by
      simp only [exponent, coeff_row, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm

theorem exists_data (c : ℚ) (hc : (c : ℚ_[2]) = zetaTwoNine / 2) (d : ℕ) (hd : 16 ≤ d) :
    Nonempty (DyadicDet.Expansion d c) := by
  obtain ⟨b,hb,hl⟩ := exists_bounded_source c hc
  obtain ⟨e,he⟩ := residual_exists hb d
  refine ⟨{
    elim := e
    initial := ?_
    terms := terms d
    mult := mult d
    sources := Finset.univ.biUnion (fun j => (poly b d j).support)
    weight := SourceRows.weight d
    coeff := fun l j => (poly b d j).coeff l
    rows := ?_
    above := above d
    integral := integral d
    support := SourceRows.support d
    gain := fun s k l _ _ _ => gain d s k l
    loss := fun l _ j => hl (cutoff d) j.1.val j.2.val l
  }⟩
  · intro a j
    have ht := (finProdFinEquiv a).isLt
    have hw : (finProdFinEquiv a).val < OddGrade.width d false := by
      simp only [OddGrade.width, OddRound.l₀, OddRound.window, Bool.false_eq_true, ite_false]
      omega
    exact (he _ _ hw j).trans (source_vanish _ _ ht)
  · intro s t ht _ j
    rw [he s t ht j]
    exact source_coeff d (poly b d j) s t (S := Finset.univ.biUnion (fun j => (poly b d j).support)) fun l hl =>
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hl⟩

#print axioms prec
#print axioms residual_eq
#print axioms residual_exists
#print axioms source_vanish
#print axioms source_coeff
#print axioms exists_data

end DyadicNine.LocalExpansion
end
