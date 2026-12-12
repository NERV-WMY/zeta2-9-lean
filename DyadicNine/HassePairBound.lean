module

public import DyadicNine.HassePairMatrix

/-!
Signed finite odd-prime bound and its application to the concrete
retained determinants. Only the actual row selection hypotheses remain.
-/

@[expose] public noncomputable section
namespace DyadicNine.HassePair

open DoubleParameter Polynomial Filter
set_option synthInstance.maxHeartbeats 175000
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

variable {d p : ℕ} {x : ℚ} {f : Column d → RowLabel}

theorem adjusted_field (F : Type*) [Field F] [Algebra ℚ[X] F] [IsFractionRing ℚ[X] F]
    [Algebra ℚ F] [IsScalarTower ℚ ℚ[X] F] [CharZero F]
    (hp : p.Prime) (hp' : 11 ≤ p) (ht : OddRound.threshold d < p^2)
    (hf : ∀ i, RowLabel.Valid d (f i)) (hc : RowLabel.Covered d x f)
    (hd : (RowLabel.matrix d x f).det ≠ 0) :
    -(padicValRat p (RowLabel.matrix d x f).det : ℝ) - OddSum.denLoss x d p ≤
      OddRound.F4 d p (RowLabel.count d f) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨B, _, N, _, _, _, _, _, _, hl, hr⟩ := Hasse.ranked_rows F hp'
  obtain ⟨D⟩ := expansion (F := F) (h := Pole.shift B p N) hp hp' ht (hl d) hf hc
  have hv := D.valid hp (by omega) hd
  have he := D.rows.order_of_joint hp hv D.factors (fun j hj => hr d j (Finset.mem_Icc.mp hj).2)
  have hn : (reindexed d x f).det ≠ 0 := by rwa [reindexed_det]
  have hb := D.rows.adjusted_le hp hv D.prepared hn he
  rwa [reindexed_det] at hb

theorem adjusted (hp : p.Prime) (hp' : 11 ≤ p) (ht : OddRound.threshold d < p^2)
    (hf : ∀ i, RowLabel.Valid d (f i)) (hc : RowLabel.Covered d x f)
    (hd : (RowLabel.matrix d x f).det ≠ 0) :
    -(padicValRat p (RowLabel.matrix d x f).det : ℝ) - OddSum.denLoss x d p ≤
      OddRound.F4 d p (RowLabel.count d f) :=
  adjusted_field (FractionRing ℚ[X]) hp hp' ht hf hc hd

theorem signed (hp : p.Prime) (hp' : 11 ≤ p) (ht : OddRound.threshold d < p^2)
    (hx : ¬ p ∣ x.den) (hf : ∀ i, RowLabel.Valid d (f i)) (hc : RowLabel.Covered d x f)
    (hd : (RowLabel.matrix d x f).det ≠ 0) :
    -padicValRat p (RowLabel.matrix d x f).det ≤ OddRound.F4 d p (RowLabel.count d f) := by
  have hb := adjusted hp hp' ht hf hc hd
  rw [OddSum.denLoss, Nat.factorization_eq_zero_of_not_dvd hx, Nat.cast_zero, mul_zero,
    sub_zero] at hb
  exact_mod_cast hb

theorem regular (hp : p.Prime) (h39 : 39 ≤ d) (hf : ∀ i, RowLabel.Valid d (f i))
    (hc : RowLabel.Covered d x f) (hd : (RowLabel.matrix d x f).det ≠ 0) :
    OddRanges.Regular d p x (RowLabel.matrix d x f).det (RowLabel.count d f) := by
  intro _ hs _
  have hp' : 11 ≤ p := by
    by_contra! h
    have := Nat.pow_le_pow_left (show p ≤ 10 by omega) 2
    omega
  exact adjusted hp hp' ((OddRound.threshold_le h39).trans_lt hs) hf hc hd

theorem determinant (hp : p.Prime) (ho : p ≠ 2) (h39 : 39 ≤ d)
    (hf : ∀ i, RowLabel.Valid d (f i)) (hc : RowLabel.Covered d x f)
    (hd : (RowLabel.matrix d x f).det ≠ 0) :
    OddRanges.DetBound d p x (RowLabel.matrix d x f).det ∧
    OddRanges.Regular d p x (RowLabel.matrix d x f).det (RowLabel.count d f) :=
  ⟨RowLabel.det_bound x f hf hp ho, regular hp h39 hf hc hd⟩

theorem frequently (x : ℚ) (f : (d : ℕ) → Column d → RowLabel)
    (h : ∀ᶠ d in atTop, (∀ i, RowLabel.Valid d (f d i)) ∧ RowLabel.Covered d x (f d) ∧
      (RowLabel.matrix d x (f d)).det ≠ 0 ∧ OddRound.Retained d (RowLabel.count d (f d))) :
    ∃ᶠ d in atTop, oddCost (RowLabel.matrix d x (f d)).det ≤ 60.38 * (d : ℝ)^2 := by
  apply OddRanges.frequently_oddCost_le (fun d => (RowLabel.matrix d x (f d)).det) x
    (fun d => RowLabel.count d (f d))
  filter_upwards [h, eventually_ge_atTop 39] with d he h39
  obtain ⟨hf,hc,hd,hr⟩ := he
  refine ⟨hr, ?_⟩
  intro p hp
  obtain ⟨hp,ho⟩ := odd_prime hp
  exact determinant hp ho h39 hf hc hd

theorem frequently_selection (x : ℚ) (P : (d : ℕ) → (Column d → RowLabel) → Prop)
    (h : ∀ᶠ d in atTop, ∃ f : Column d → RowLabel, P d f ∧ (∀ i, RowLabel.Valid d (f i)) ∧
      RowLabel.Covered d x f ∧ (RowLabel.matrix d x f).det ≠ 0 ∧
      OddRound.Retained d (RowLabel.count d f)) :
    ∃ᶠ d in atTop, ∃ f : Column d → RowLabel, P d f ∧ (∀ i, RowLabel.Valid d (f i)) ∧
      RowLabel.Covered d x f ∧ (RowLabel.matrix d x f).det ≠ 0 ∧
      OddRound.Retained d (RowLabel.count d f) ∧
      oddCost (RowLabel.matrix d x f).det ≤ 60.38 * (d : ℝ)^2 := by
  classical
  let S := fun d (f : Column d → RowLabel) => P d f ∧ (∀ i, RowLabel.Valid d (f i)) ∧
    RowLabel.Covered d x f ∧ (RowLabel.matrix d x f).det ≠ 0 ∧
    OddRound.Retained d (RowLabel.count d f)
  let f := fun d => if he : ∃ g, S d g then he.choose else fun _ => Sum.inl (false,0)
  have hs : ∀ᶠ d in atTop, S d (f d) := by
    filter_upwards [h] with d hd
    change ∃ g, S d g at hd
    dsimp only [f]
    rw [dite_eq_left hd]
    exact hd.choose_spec
  have hcost := frequently x f (hs.mono fun _ hd => hd.2)
  refine (hcost.and_eventually hs).mono ?_
  rintro d ⟨hbound,hP,hf,hc,hd,hr⟩
  exact ⟨f d,hP,hf,hc,hd,hr,hbound⟩

#print axioms adjusted_field
#print axioms adjusted
#print axioms signed
#print axioms regular
#print axioms determinant
#print axioms frequently
#print axioms frequently_selection

end DyadicNine.HassePair
end

