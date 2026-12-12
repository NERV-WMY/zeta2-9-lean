module

public import DyadicNine.WindowParity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
Coefficient extraction at both cusps. The source is indexed by the
offset of the logarithmic row. The odd cusp has no term at offset k.
-/

@[expose] public noncomputable section
namespace DyadicNine.HassePair

open DoubleParameter LevelTwo LaurentSign JetConnection Finset
local notation "L" => LaurentSeries ℚ
attribute [local instance] LevelTwo.charL diffL diffK diffE
set_option synthInstance.maxHeartbeats 175000
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

def cutoff (s : Bool) (k : ℕ) := if s then k else k+1
def source (s : Bool) (k i : ℕ) := if s then 2*(k-i)-1 else k-i
def target (d : ℕ) (s : Bool) (k : ℕ) : ℤ :=
  if s then 2 * (start d + k) - 1 else 2 * (start d + k)
def exponent (s : Bool) (m : ℕ) : ℤ := if s then m else 2 * (m : ℤ)
def forcing (x : ℚ) (s : Bool) : L := if s then oddShift x else dbl (shift x)
def lambert (x : ℚ) (m : ℕ) : ℚ := if m = 0 then x else Lambert.g.coeff m
def original (x : ℚ) (s : Bool) := if s then row₁ x else row₀ x

variable {d k i m : ℕ} {s : Bool} {f w : L}

theorem source_odd (hi : i < cutoff s k) (hs : s = true) : source s k i % 2 = 1 := by
  subst s
  simp only [cutoff, source, ite_true] at *
  omega

theorem source_shift (hi : i < cutoff s k) : k = i + OddGrade.shift 1 s (source s k i) := by
  cases s <;> simp only [cutoff, source, OddGrade.shift, Bool.false_eq_true, ite_false,
    ite_true, one_mul] at * <;> omega

theorem source_bound (hi : i < cutoff s k) (hk : k < OddGrade.width d s) :
    source s k i ≤ OddRound.threshold d :=
  OddRanges.support_le hk (source_odd hi) (by have := source_shift hi; omega)

theorem source_eq (hi : i < cutoff s k) :
    target d s k - 2 * (start d + i) = exponent s (source s k i) := by
  cases s <;> simp only [cutoff, source, target, exponent, Bool.false_eq_true, ite_false,
    ite_true] at * <;> omega

theorem shift_coeff (x : ℚ) (m : ℕ) : (shift x).coeff m = lambert x m := by
  rw [shift, HahnSeries.coeff_add, LaurentSeries.algebraMap_apply, HahnSeries.C_apply,
    HahnSeries.coeff_single, Lambert.G, LaurentSeries.coeff_coe_powerSeries, lambert]
  by_cases hm : m = 0
  · subst m
    simp [Lambert.coeff_g]
  simp [hm]

theorem forcing_coeff (x : ℚ) (ho : s = true → m % 2 = 1) :
    (forcing x s).coeff (exponent s m) = lambert x m := by
  cases s with
  | false =>
    change (dbl (shift x)).coeff (2 * (m : ℤ)) = _
    rw [dbl, LaurentEuler.coeff_expand, shift_coeff]
  | true =>
    have ha : Odd (m : ℤ) := by
      have := ho rfl
      exact ⟨m / 2, by omega⟩
    have he : oddShift x = (2 : ℚ)⁻¹ • (shift x - sign (shift x)) := by
      rw [oddShift, ← HahnSeries.C_mul_eq_smul, map_inv₀, map_ofNat, div_eq_mul_inv, mul_comm]
    change (oddShift x).coeff (m : ℤ) = _
    rw [he, HahnSeries.coeff_smul, smul_eq_mul, HahnSeries.coeff_sub, coeff_sign,
      ha.neg_one_zpow, shift_coeff]
    ring

theorem forcing_order (x : ℚ) (s : Bool) (n : ℕ) :
    AtLeast 0 (half^[n] (forcing x s)) := by
  induction n with
  | zero =>
    cases s
    · exact (shift_order x).dbl_zero
    exact ((shift_order x).sub (shift_order x).sign).div_nat (n := 2) (by decide)
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.half

theorem differentiated (x : ℚ) (n : ℕ) (ho : s = true → m % 2 = 1) :
    (half^[n] (forcing x s)).coeff (exponent s m) =
      OddRanges.eulerWeight s m ^ n * lambert x m := by
  rw [coeff_iterate_half, forcing_coeff x ho]
  have h : ((exponent s m : ℤ) : ℚ) / 2 = OddRanges.eulerWeight s m := by
    cases s <;> simp [exponent, OddRanges.eulerWeight]
  rw [h]

theorem finite_product (hf : AtLeast (2 * start d) f) (he : sign f = f)
    (hw : AtLeast 0 w) (s : Bool) (k : ℕ) :
    (f * w).coeff (target d s k) =
    ∑ i ∈ range (cutoff s k),
      f.coeff (2 * (start d + i)) * w.coeff (exponent s (source s k i)) := by
  let a : ℕ → ℤ × ℤ := fun i => (2 * (start d + i), target d s k - 2 * (start d + i))
  have ha : Function.Injective a := by
    intro i j hij
    have := congrArg Prod.fst hij
    dsimp only [a] at this
    omega
  rw [HahnSeries.coeff_mul]
  refine (sum_subset (s₂ := (range (cutoff s k)).image a) ?_ ?_).trans ?_
  · intro b hb
    obtain ⟨hu, hv, hs⟩ := mem_antidiagonal.mp hb
    have hu' : 2 * start d ≤ b.1 := le_of_not_gt fun h => hu (hf.coeff h)
    have hv' : 0 ≤ b.2 := le_of_not_gt fun h => hv (hw.coeff h)
    obtain h | h := Int.even_or_odd b.1
    · obtain ⟨r, hr⟩ := h
      refine mem_image.mpr ⟨(r - start d).toNat, mem_range.mpr ?_, ?_⟩
      · cases s <;> simp only [cutoff, target, Bool.false_eq_true, ite_false, ite_true] at * <;>
          omega
      · apply Prod.ext <;> dsimp only [a] <;> omega
    exact (hu (coeff_odd_of_fixed he h)).elim
  · intro b hb hn
    obtain ⟨i, _, rfl⟩ := mem_image.mp hb
    by_contra h
    obtain ⟨hf', hw'⟩ := mul_ne_zero_iff.mp h
    exact hn (mem_antidiagonal.mpr ⟨hf', hw', by dsimp only [a]; omega⟩)
  · rw [sum_image ha.injOn]
    refine sum_congr rfl fun i hi => ?_
    dsimp only [a]
    rw [source_eq (mem_range.mp hi)]

theorem original_series (x : ℚ) (s : Bool) (v : V) (hv : v.1 = 0) :
    original x s v = ∑ n : Fin 9, logs v n * half^[n.val] (forcing x s) := by
  have h : original x s v = pairing b₄ H z Θ (forcing x s) 9 v.2.val := by
    cases s <;> simp only [original, forcing, Bool.false_eq_true, ite_false, ite_true, row₀,
      row₁, realization_apply, hv, map_zero, zero_add]
  rw [h, pairing, LinearMap.sum_apply, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun n _ => ?_
  rw [LinearMap.smul_apply, smul_eq_mul, mul_comm]
  rfl

theorem original_column (x : ℚ) (s : Bool) (k : ℕ) (b : Fin 9 × Fin d) :
    (original x s (column d (.inr b))).coeff (target d s k) =
      ∑ n : Fin 9, ∑ i ∈ range (cutoff s k),
        (logs (column d (.inr b)) n).coeff (2 * (start d + i)) *
          (OddRanges.eulerWeight s (source s k i) ^ n.val * lambert x (source s k i)) := by
  have hv : (column d (.inr b)).1 = 0 := by
    rcases b with ⟨u,l⟩
    rw [column, Y, nabla, seed_orbit a c g _ (by omega : u.val ≤ 8)]
    exact smul_zero _
  rw [original_series x s _ hv, HahnSeries.coeff_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [finite_product (lower_logs_column (.inr b) n) (sign_logs_column (.inr b) n)
    (forcing_order x s n.val)]
  refine sum_congr rfl fun i hi => ?_
  rw [differentiated x n.val (source_odd (mem_range.mp hi))]

#print axioms source_odd
#print axioms source_shift
#print axioms source_bound
#print axioms source_eq
#print axioms shift_coeff
#print axioms forcing_coeff
#print axioms forcing_order
#print axioms differentiated
#print axioms finite_product
#print axioms original_series
#print axioms original_column

end DyadicNine.HassePair
end

