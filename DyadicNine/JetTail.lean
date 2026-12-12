module

public import Std

/-!
# The dyadic tail minimum

The value of a zero coefficient is `none`, meaning positive infinity.
Every other value is `some w` for an integer `w`. No order on options is used.
All inequalities in the proof are integral.
-/

@[expose] public section
namespace DyadicNine.JetTail

abbrev Orders := Nat → Option Int

def AtLeast (x : Option Int) (t : Int) : Prop :=
  ∀ w, x = some w → t ≤ w

def TendsToZero (V : Orders) : Prop :=
  ∀ t : Int, ∃ N : Nat, ∀ k, N ≤ k → AtLeast (V k) t

/-- The coefficient at the far endpoint is a unit. -/
def gain (n j : Nat) : Int :=
  if j = 2*n then 0 else 8*(n : Int) - 4*(j : Int) - 1

/-- The ultrametric bound at any threshold, with the support restrictions. -/
def Recurrence (V : Orders) : Prop :=
  ∀ (n : Nat) (t : Int),
    (∀ j, j ≤ 2*n → n ≤ 2*j + 2 → ∀ w, V j = some w → t ≤ w + gain n j) →
    AtLeast (V n) t

section Terms

variable {A : Type} [Add A]

/-- The nonempty sum over the inclusive range [0,m]. -/
def sumThrough (f : Nat → A) : Nat → A
  | 0 => f 0
  | m+1 => sumThrough f m + f (m+1)

theorem sum_bound (v : A → Option Int)
    (add : ∀ x y t, AtLeast (v x) t → AtLeast (v y) t → AtLeast (v (x+y)) t)
    (f : Nat → A) (m : Nat) (t : Int)
    (terms : ∀ j, j ≤ m → AtLeast (v (f j)) t) :
    AtLeast (v (sumThrough f m)) t := by
  induction m with
  | zero => exact terms 0 (Nat.le_refl 0)
  | succ m ih =>
    rw [sumThrough]
    exact add _ _ t (ih fun j hj => terms j (by omega)) (terms _ (Nat.le_refl _))

/-- A finite recurrence with support and a valuation bound on each nonzero term
gives the threshold formulation. Cancellations are unrestricted. -/
theorem of_terms (v : A → Option Int)
    (add : ∀ x y t, AtLeast (v x) t → AtLeast (v y) t → AtLeast (v (x+y)) t)
    (b : Nat → A) (term : Nat → Nat → A)
    (eqn : ∀ n, b n = sumThrough (term n) (2*n))
    (terms : ∀ n j, j ≤ 2*n → ∀ z, v (term n j) = some z →
      n ≤ 2*j + 2 ∧ ∃ w, v (b j) = some w ∧ w + gain n j ≤ z) :
    Recurrence (fun i => v (b i)) := by
  intro n t h
  change AtLeast (v (b n)) t
  rw [eqn n]
  apply sum_bound v add
  intro j hj z hz
  obtain ⟨hs, w, hw, hgain⟩ := terms n j hj z hz
  exact Int.le_trans (h j hj hs w hw) hgain

end Terms

/-- A nonzero output has at least one supported nonzero input at or below
the output order after adding the guaranteed gain. -/
theorem source {V : Orders} (rec : Recurrence V)
    {n : Nat} {m : Int} (hn : V n = some m) :
    ∃ j w, j ≤ 2*n ∧ n ≤ 2*j + 2 ∧ V j = some w ∧ w + gain n j ≤ m := by
  apply Classical.byContradiction
  intro h
  have hb : AtLeast (V n) (m+1) := by
    apply rec
    intro j hj hs w hw
    have : ¬ w + gain n j ≤ m := fun e => h ⟨j, w, hj, hs, hw, e⟩
    omega
  have := hb m hn
  omega

/-- A witness anywhere in the tail suffices. Extend a finite window through
the cutoff supplied by convergence, preferring the latest index on ties. -/
theorem last_minimum {V : Orders} (conv : TendsToZero V)
    {i k : Nat} {a : Int} (hik : i ≤ k) (hk : V k = some a) :
    ∃ n m, i ≤ n ∧ V n = some m ∧
      ∀ j w, i ≤ j → V j = some w → m ≤ w ∧ (n < j → m < w) := by
  have finite : ∀ B : Nat, ∃ n m, i ≤ n ∧ V n = some m ∧ m ≤ a ∧
      ∀ j w, i ≤ j → j < B → V j = some w → m ≤ w ∧ (n < j → m < w) := by
    intro B
    induction B with
    | zero =>
      refine ⟨k, a, hik, hk, Int.le_refl _, ?_⟩
      intro j w _ hj _
      omega
    | succ B ih =>
      obtain ⟨n, m, hin, hn, hma, hmin⟩ := ih
      by_cases h : ∃ z, i ≤ B ∧ V B = some z ∧ z ≤ m
      · obtain ⟨z, hiB, hz, hzm⟩ := h
        refine ⟨B, z, hiB, hz, by omega, ?_⟩
        intro j w hij hj hw
        by_cases e : j = B
        · subst j
          have := Option.some.inj (hz.symm.trans hw)
          omega
        · have := hmin j w hij (by omega) hw
          omega
      · refine ⟨n, m, hin, hn, hma, ?_⟩
        intro j w hij hj hw
        by_cases e : j = B
        · subst j
          have : ¬ w ≤ m := fun le => h ⟨w, hij, hw, le⟩
          omega
        · exact hmin j w hij (by omega) hw
  obtain ⟨N, hN⟩ := conv (a+1)
  obtain ⟨n, m, hin, hn, hma, hmin⟩ := finite N
  refine ⟨n, m, hin, hn, ?_⟩
  intro j w hij hw
  by_cases h : j < N
  · exact hmin j w hij h hw
  · have := hN j (by omega) w hw
    omega

/-- Only the predecessor is carried forward. It lies strictly before the
start of the tail, even when the tail has ties or zero entries. -/
theorem descent {V : Orders} (conv : TendsToZero V) (rec : Recurrence V)
    {i : Nat} (hi : 0 < i) {a : Int} (h : V i = some a) :
    ∃ j w, j < i ∧ i ≤ 2*j + 2 ∧ V j = some w ∧
      w + 8*(i : Int) - 4*(j : Int) - 1 ≤ a := by
  obtain ⟨n, m, hin, hn, hmin⟩ := last_minimum conv (Nat.le_refl i) h
  obtain ⟨j, w, hj, hs, hw, hgain⟩ := source rec hn
  have hma := (hmin i a (Nat.le_refl i) h).1
  unfold gain at hgain
  have hji : j < i := by
    by_cases e : j < i
    · exact e
    · obtain ⟨hmw, hlate⟩ := hmin j w (by omega) hw
      split at hgain <;> omega
  refine ⟨j, w, hji, by omega, hw, ?_⟩
  rw [ite_eq_right (by omega : j ≠ 2*n)] at hgain
  omega

/-- The exact floor of nine times the base-two logarithm of i+2. -/
def loss (i : Nat) : Nat := Nat.log2 ((i+2)^9)

theorem loss_growth {i j a b d : Nat} (hb : 0 < b)
    (hr : a*(j+2) ≤ b*(i+2)) (hp : b^9 * 2^d ≤ a^9) :
    loss j + d ≤ loss i := by
  have hi : (i+2)^9 ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by omega))
  have hj : (j+2)^9 ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by omega))
  unfold loss
  apply (Nat.le_log2 hi).2
  rw [Nat.pow_add]
  refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.log2_self_le hj)) ?_
  rw [Nat.mul_comm ((j+2)^9)]
  have hh := Nat.pow_le_pow_left hr 9
  rw [Nat.mul_pow, Nat.mul_pow] at hh
  apply Nat.le_of_mul_le_mul_left (c := b^9) _ (Nat.pow_pos hb)
  rw [← Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_right _ hp) hh

/-- Only four ranges occur. The respective required increases in the
floor are 9, 5, 1 and at most 0. The odd case includes i=1, j=0. -/
theorem loss_step {i j : Nat} (hj : j < i) (hs : i ≤ 2*j + 2) :
    loss j + 4*i + 1 ≤ loss i + 8*j := by
  by_cases h₂ : i = 2*j + 2
  · have : loss j + 9 ≤ loss i :=
      loss_growth (a := 2) (b := 1) (by decide) (by omega) (by decide)
    omega
  by_cases h₁ : i = 2*j + 1
  · have : loss j + 5 ≤ loss i :=
      loss_growth (a := 3) (b := 2) (by decide) (by omega) (by decide)
    omega
  by_cases h₀ : i = 2*j
  · have : loss j + 1 ≤ loss i :=
      loss_growth (a := 4) (b := 3) (by decide) (by omega) (by decide)
    omega
  · have : loss j + 0 ≤ loss i :=
      loss_growth (a := 1) (b := 1) (by decide) (by omega) (by decide)
    omega

/-- Arbitrary lower bound c at the origin. The offset 9 is loss 0. -/
theorem dyadic_bound {V : Orders} (conv : TendsToZero V) (rec : Recurrence V)
    {c : Int} (h0 : AtLeast (V 0) c) (i : Nat) :
    AtLeast (V i) (12*(i : Int) + c + 9 - (loss i : Int)) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro a ha
    by_cases h : i = 0
    · subst i
      have hbase : loss 0 = 9 := by decide
      have := h0 a ha
      omega
    · obtain ⟨j, w, hj, hs, hw, hgain⟩ := descent conv rec (by omega) ha
      have hstep := loss_step hj hs
      have hprev := ih j hj w hw
      omega

/-- If the initial coefficient vanishes, the entire sequence vanishes. -/
theorem zero_at_origin {V : Orders} (conv : TendsToZero V) (rec : Recurrence V)
    (h0 : V 0 = none) (i : Nat) : V i = none := by
  cases h : V i with
  | none => rfl
  | some a =>
    have hb : AtLeast (V 0) (a + (loss i : Int)) := by
      intro w hw
      rw [h0] at hw
      contradiction
    have := dyadic_bound conv rec hb i a h
    omega

/-- Orders of b_i = 256^i g_i, with G the orders of the g_i. -/
def scaled (G : Orders) : Orders :=
  fun i => (G i).map fun w => w + 8*(i : Int)

theorem scaled_bound {G : Orders} (conv : TendsToZero (scaled G))
    (rec : Recurrence (scaled G)) {c : Int} (h0 : AtLeast (G 0) c) (i : Nat) :
    AtLeast (G i) (4*(i : Int) + c + 9 - (loss i : Int)) := by
  have hs : AtLeast (scaled G 0) c := by simpa [scaled] using h0
  intro w hw
  have h : scaled G i = some (w + 8*(i : Int)) := by simp [scaled, hw]
  have := dyadic_bound conv rec hs i _ h
  omega

/-- At the physical initial order -5 there are four bits of slack in (D3). -/
theorem d3 {G : Orders} (conv : TendsToZero (scaled G))
    (rec : Recurrence (scaled G)) (h0 : AtLeast (G 0) (-5)) (i : Nat) :
    AtLeast (G i) (4*(i : Int) + 4 - (loss i : Int)) ∧
    AtLeast (G i) (4*(i : Int) - (loss i : Int)) := by
  constructor <;> intro w hw <;> have := scaled_bound conv rec h0 i w hw <;> omega

/-- Combined implication from the unscaled finite recurrence. The scale hypothesis
states only the relation between the orders of b and g. -/
theorem d3_of_terms {A : Type} [Add A] (v : A → Option Int)
    (add : ∀ x y t, AtLeast (v x) t → AtLeast (v y) t → AtLeast (v (x+y)) t)
    (b : Nat → A) (term : Nat → Nat → A)
    (eqn : ∀ n, b n = sumThrough (term n) (2*n))
    (terms : ∀ n j, j ≤ 2*n → ∀ z, v (term n j) = some z →
      n ≤ 2*j + 2 ∧ ∃ w, v (b j) = some w ∧ w + gain n j ≤ z)
    (conv : TendsToZero (fun i => v (b i)))
    (G : Orders) (scale : ∀ i, v (b i) = scaled G i)
    (h0 : AtLeast (G 0) (-5)) (i : Nat) :
    AtLeast (G i) (4*(i : Int) + 4 - (loss i : Int)) ∧
    AtLeast (G i) (4*(i : Int) - (loss i : Int)) := by
  have hrec := of_terms v add b term eqn terms
  have hscale : (fun k => v (b k)) = scaled G := funext scale
  rw [hscale] at conv hrec
  exact d3 conv hrec h0 i

#print axioms sum_bound
#print axioms of_terms
#print axioms source
#print axioms last_minimum
#print axioms descent
#print axioms loss_growth
#print axioms loss_step
#print axioms dyadic_bound
#print axioms zero_at_origin
#print axioms scaled_bound
#print axioms d3
#print axioms d3_of_terms

end DyadicNine.JetTail
end
