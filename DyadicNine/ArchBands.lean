module

public import DyadicNine.ArchMixture
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
A common set of four bands for the eleven coefficient windows. Only
the limiting widths matter, so the three cuts use the same floor and
offset as the windows.
-/

@[expose] public noncomputable section
namespace DyadicNine.Arch

open DoubleParameter Retention Finset
set_option maxHeartbeats 700000

def height : Block → ℕ
  | .inl b => if b then 44 else 90
  | .inr u => OddRound.weight u.val

theorem width_window (d : ℕ) (b : Block) :
    width d b = OddRound.window (height b) d := by
  rcases b with (_|_) | u <;> rfl

theorem window_mono (d : ℕ) : Monotone (fun q => OddRound.window q d) :=
  fun _ _ h => Nat.add_le_add_right (Nat.div_le_div_right (Nat.mul_le_mul_right d h)) _

def band (d k : ℕ) : Fin 4 :=
  if k < OddRound.window 10 d then 0 else if k < OddRound.window 20 d then 1
    else if k < OddRound.window 40 d then 2 else 3

def linearCost (d k : ℕ) (i : Fin 4) : ℝ :=
  ((k : ℝ) - d) * CircleCost.t i + d * potentialMean i

def fee (d k : ℕ) := linearCost d k (band d k)

def loss : ℝ := ∑ i, |CircleCost.t i - potentialMean i|

theorem loss_nonneg : 0 ≤ loss := sum_nonneg fun _ _ => abs_nonneg _

theorem fee_lower (d k : ℕ) : -((d : ℝ) * loss) ≤ fee d k := by
  let i := band d k
  have hu : CircleCost.t i - potentialMean i ≤ loss :=
    (le_abs_self _).trans (single_le_sum (f := fun j => |CircleCost.t j - potentialMean j|)
      (fun _ _ => abs_nonneg _) (mem_univ i))
  change _ ≤ linearCost d k i
  unfold linearCost
  linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) d),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (CircleCost.t_pos i).le]

theorem all_fees (d : ℕ) :
    (∑ r ∈ labels d, fee d (index r)) = ∑ b, ∑ k ∈ range (width d b), fee d k := by
  rw [← Finset.sum_fiberwise (labels d) block]
  refine sum_congr rfl fun b _ => ?_
  have he : (labels d).filter (fun r => block r = b) = (range (width d b)).image (offset b) := by
    ext r
    rw [mem_filter, mem_labels]
    rcases b with a | u <;> rcases r with ⟨c, j⟩ | ⟨v, j⟩ <;>
      simp [block, width, offset, RowLabel.Valid, eq_comm, and_comm] <;> rintro rfl <;> exact Iff.rfl
  have hi : Function.Injective (offset b) := by
    intro i j h
    cases b <;> simpa [offset] using h
  rw [he, sum_image hi.injOn]
  exact sum_congr rfl fun k _ => by cases b <;> rfl

theorem retained_fees {d : ℕ} {x : ℚ} {f : Column d → RowLabel}
    (hf : Certificate d x f) :
    ∑ j, fee d (index (f j)) ≤
      (∑ b, ∑ k ∈ range (width d b), fee d k) + 107 * (d * loss) := by
  have h1 : - (107 * (d * loss)) ≤ ∑ r ∈ omitted d f, fee d (index r) := by
    refine le_trans ?_ (sum_le_sum (s := omitted d f) (fun r _ => fee_lower d (index r)))
    rw [sum_const, nsmul_eq_mul, mul_neg]
    exact neg_le_neg (mul_le_mul_of_nonneg_right (by exact_mod_cast hf.bounds.2)
      (mul_nonneg (Nat.cast_nonneg _) loss_nonneg))
  have h2 := sum_sdiff (f := fun r => fee d (index r)) (chosen_subset hf.valid)
  rw [all_fees] at h2
  change (∑ r ∈ omitted d f, fee d (index r)) + (∑ r ∈ chosen f, fee d (index r)) = _ at h2
  rw [chosen, sum_image hf.injective.injOn] at h2
  linarith only [h1, h2]

def sectionCost (d q : ℕ) (i : Fin 4) : ℝ :=
  ∑ k ∈ range (OddRound.window q d), linearCost d k i

theorem sum_linear (d n : ℕ) (i : Fin 4) :
    ∑ k ∈ range n, linearCost d k i =
      ((n : ℝ) * (n - 1) / 2 - d * n) * CircleCost.t i + d * (n : ℝ) * potentialMean i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, linearCost]
    push_cast
    ring

theorem below_cut (d q m : ℕ) (i j : Fin 4) :
    (∑ k ∈ range (OddRound.window q d), if k < OddRound.window m d then
      linearCost d k i - linearCost d k j else 0) =
    sectionCost d (min q m) i - sectionCost d (min q m) j := by
  have he : (range (OddRound.window q d)).filter (· < OddRound.window m d) =
      range (OddRound.window (min q m) d) := by
    ext k
    simp only [mem_filter, mem_range, (window_mono d).map_min, lt_min_iff]
  rw [← sum_filter, he, sum_sub_distrib, sectionCost, sectionCost]

theorem telescope_fee (d k : ℕ) :
    fee d k = linearCost d k 3 +
      (if k < OddRound.window 40 d then linearCost d k 2 - linearCost d k 3 else 0) +
      (if k < OddRound.window 20 d then linearCost d k 1 - linearCost d k 2 else 0) +
      (if k < OddRound.window 10 d then linearCost d k 0 - linearCost d k 1 else 0) := by
  have h : OddRound.window 10 d ≤ OddRound.window 20 d := window_mono d (by decide : 10 ≤ 20)
  have h' : OddRound.window 20 d ≤ OddRound.window 40 d := window_mono d (by decide : 20 ≤ 40)
  unfold fee band
  split_ifs <;> first | omega | ring

def windowCost (d q : ℕ) : ℝ :=
  sectionCost d q 3 +
    (sectionCost d (min q 40) 2 - sectionCost d (min q 40) 3) +
    (sectionCost d (min q 20) 1 - sectionCost d (min q 20) 2) +
    (sectionCost d (min q 10) 0 - sectionCost d (min q 10) 1)

theorem fee_window (d : ℕ) (b : Block) :
    ∑ k ∈ range (width d b), fee d k = windowCost d (height b) := by
  rw [width_window]
  simp only [telescope_fee, sum_add_distrib, below_cut, windowCost]
  rfl

#print axioms width_window
#print axioms window_mono
#print axioms loss_nonneg
#print axioms fee_lower
#print axioms all_fees
#print axioms retained_fees
#print axioms sum_linear
#print axioms below_cut
#print axioms telescope_fee
#print axioms fee_window

end DyadicNine.Arch
end

