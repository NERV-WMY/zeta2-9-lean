module

public import DyadicNine.JetTail
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Distinct indices have least total cost at consecutive integers.
The finite source loss is dominated explicitly for d ≥ 10^8.
-/

@[expose] public noncomputable section
namespace DyadicNine.DyadicDet

open Finset

def cost (m c : ℤ) (n : ℕ) : ℤ := 4*(n:ℤ)^2 + (8*m+4-c)*n

theorem cost_lower (S : Finset ℤ) (m c : ℤ) (h : ∀ k ∈ S, m < k) :
    cost m c S.card ≤ ∑ k ∈ S, (8*k-c) := by
  induction S using Finset.strongInductionOn generalizing m with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he | he
    · simp [he, cost]
    let k := S.min' he
    have hk : k ∈ S := S.min'_mem he
    have hrest : ∀ i ∈ S.erase k, k < i := by
      intro i hi
      obtain ⟨hn, hi⟩ := mem_erase.mp hi
      exact lt_of_le_of_ne (S.min'_le _ hi) (Ne.symm hn)
    have hr := ih _ (erase_ssubset hk) k hrest
    have hm : m + 1 ≤ k := h _ hk
    rw [← add_sum_erase S _ hk, ← card_erase_add_one hk]
    refine le_trans ?_ (add_le_add le_rfl hr)
    simp only [cost, Nat.cast_add, Nat.cast_one]
    nlinarith only [hm, mul_le_mul_of_nonneg_right hm (Int.natCast_nonneg (S.erase k).card)]

theorem distinct_cost {ι : Type*} (S : Finset ι) (p : ι → ℤ) (m c : ℤ)
    (hi : Set.InjOn p S) (h : ∀ i ∈ S, m < p i) :
    cost m c S.card ≤ ∑ i ∈ S, (8*p i-c) := by
  have h' : ∀ k ∈ S.image p, m < k := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
    exact h i hi
  simpa only [sum_image hi, card_image_of_injOn hi] using cost_lower (S.image p) m c h'

def budget (d : ℕ) : ℤ := -12 - (JetTail.loss (20*(d+12)):ℤ)

def floorKey (d : ℕ) (side : Bool) : ℤ :=
  if side then -(d+12:ℤ) else 2*(d+12:ℤ)

def charge (side : Bool) : ℤ := if side then 4 else 1

def jetBound (d a o : ℕ) : ℤ :=
  cost (floorKey d false) (charge false) a + cost (floorKey d true) (charge true) o +
    cost (d+12) 0 (a+o) + (a+o:ℤ) * budget d

def algebraicBound (d : ℕ) : ℤ := 24*(d+12:ℤ)*(d+11)

theorem exact_bound (d a o : ℕ) :
    algebraicBound d + jetBound d a o =
      24*(d+12:ℤ)*(d+11) + 4*((a:ℤ)^2 + (o:ℤ)^2 + (a+o:ℤ)^2) +
      (24*(d+12:ℤ)+3)*a - (8+(JetTail.loss (20*(d+12)):ℤ))*(a+o) := by
  simp [algebraicBound, jetBound, cost, floorKey, charge, budget]
  ring

theorem loss_log_bound {d : ℕ} (hd : 100000000 ≤ d) :
    JetTail.loss (20*(d+12)) ≤ 54 + 9*Nat.log 2 d := by
  let n := Nat.log 2 d
  have h : 20*(d+12)+2 < 2^(5+(n+1)) := by
    rw [pow_add]
    have hn : d < 2^(n+1) := Nat.lt_pow_succ_log_self Nat.one_lt_two _
    omega
  have hh := Nat.pow_lt_pow_left h (by decide : 9 ≠ 0)
  rw [← pow_mul] at hh
  rw [JetTail.loss, Nat.log2_eq_log_two]
  have hl := Nat.log_lt_of_lt_pow' (by omega : (5+(n+1))*9 ≠ 0) hh
  change Nat.log 2 _ ≤ 54 + 9*n
  omega

theorem log_absorb {n : ℕ} (hn : 26 ≤ n) :
    1000 * (20000 + 9*(8 + (54 + 9*n))) ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ]
    omega

theorem absorb {d : ℕ} (hd : 100000000 ≤ d) :
    1000 * (20000 + 9*(8 + JetTail.loss (20*(d+12)))) ≤ d := by
  have hl := loss_log_bound hd
  by_cases h : 26 ≤ Nat.log 2 d
  · have hh := (log_absorb h).trans (Nat.pow_log_le_self 2 (by omega : d ≠ 0))
    omega
  omega

theorem quadratic {d a o L : ℤ} (hd : 0 ≤ d) (ha : 0 ≤ a) (hl : 0 ≤ L)
    (h₁ : 3*d ≤ 2*a+262) (h₂ : 11*d ≤ 5*o+475)
    (hs : a+o ≤ 9*d) (hb : 1000*(20000 + 9*(8+L)) ≤ d) :
    143119*d^2 ≤ 1000*(24*(d+12)*(d+11) + 4*(a^2+o^2+(a+o)^2) +
      (24*(d+12)+3)*a - (8+L)*(a+o)) := by
  have he := mul_le_mul_of_nonneg_right hb hd
  have hL := mul_le_mul_of_nonneg_left hs (show 0 ≤ 8+L by omega)
  have hA := mul_le_mul_of_nonneg_right h₁ hd
  have hO := mul_le_mul_of_nonneg_right h₂ hd
  nlinarith only [hd, ha, he, hL, hA, hO, sq_nonneg (2*a-3*d),
    sq_nonneg (5*o-11*d), sq_nonneg (10*(a+o)-37*d)]

theorem leading {d a o : ℕ} (hd : 100000000 ≤ d)
    (h₁ : 3*d ≤ 2*a+262) (h₂ : 11*d ≤ 5*o+475) (hs : a+o ≤ 9*d) :
    143119*(d:ℤ)^2 ≤ 1000*(algebraicBound d + jetBound d a o) := by
  rw [exact_bound]
  have hb := absorb hd
  apply quadratic <;> omega

#print axioms cost
#print axioms cost_lower
#print axioms distinct_cost
#print axioms budget
#print axioms floorKey
#print axioms charge
#print axioms jetBound
#print axioms algebraicBound
#print axioms exact_bound
#print axioms loss_log_bound
#print axioms log_absorb
#print axioms absorb
#print axioms quadratic
#print axioms leading

end DyadicNine.DyadicDet
end
