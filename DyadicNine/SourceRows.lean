module

public import DyadicNine.SourceRowsMult
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Finite triangular expansions for both source coefficient functionals,
with the exact dyadic gain for every signed intermediate index.
-/

@[expose] public noncomputable section
namespace DyadicNine.SourceRows

open LevelTwo DoubleParameter Polynomial
local notation "L" => LaurentSeries ℚ

def weight (d : ℕ) (b : Bool) (k : ℤ) (l : ℕ) : ℚ :=
  scale b l * (256:ℚ)^k * ((sourcePoly d b l).coeff (k-baseIndex d b).toNat : ℚ)

theorem support (d : ℕ) (b : Bool) (k : ℤ) (l : ℕ) (h : l ≤ d+12) :
    weight d b k l = 0 := by
  simp [weight, sourcePoly, h]

theorem scale_order (b : Bool) (l : ℕ) :
    padicValRat 2 (scale b l) = 8*(l:ℤ) - (if b then 4 else 1) := by
  have hd : (if b then (16:ℚ) else 2) ≠ 0 := by split <;> norm_num
  rw [scale, padicValRat.div (pow_ne_zero _ (by norm_num)) hd,
    padicValRat.pow, TraceTail.v256, mul_comm]
  split
  · rw [TraceTail.v16]
  rw [TraceTail.vtwo]

theorem gain (d : ℕ) (b : Bool) (k : ℤ) (l : ℕ) :
    OddDet.AtLeast 2 (8*k - (if b then 4 else 1) + 8*(l:ℤ)) (weight d b k l) := by
  have hs : OddDet.AtLeast 2 (8*(l:ℤ) - (if b then 4 else 1)) (scale b l) :=
    fun _ => (scale_order b l).ge
  have hk : OddDet.AtLeast 2 (8*k) ((256:ℚ)^k) := by
    intro _
    rw [padicValRat.zpow, TraceTail.v256, mul_comm]
  unfold weight
  apply (OddDet.AtLeast.mul Nat.prime_two (OddDet.AtLeast.mul Nat.prime_two hs hk)
    (OddDet.AtLeast.intCast _ _)).mono
  omega

theorem summand (d : ℕ) (b : Bool) (l n : ℕ) :
    factor b * algebraMap ℚ L (scale b l) * scaledX^(baseIndex d b) *
      (algebraMap ℤ L ((sourcePoly d b l).coeff n) * scaledX^n) =
    algebraMap ℚ L (weight d b (baseIndex d b+n) l) *
      (factor b * (dbl x)^(baseIndex d b+n)) := by
  rw [weight, add_sub_cancel_left, Int.toNat_natCast, map_mul, map_mul,
    map_zpow₀, map_ofNat, map_intCast]
  have h : (256:L) ≠ 0 := by let := LevelTwo.charL; norm_num
  have hi (z : ℤ) : algebraMap ℤ L z = (z:L) := by
    simpa only [Int.cast_id] using map_intCast (algebraMap ℤ L) z
  rw [hi, scaledX, mul_zpow, mul_pow, zpow_add₀ h, zpow_add₀ x₀_ne,
    zpow_natCast, zpow_natCast]
  ring

theorem row_sum (d : ℕ) (b : Bool) (l N : ℕ) (h : (sourcePoly d b l).natDegree < N) :
    row d b l = ∑ n ∈ Finset.range N,
      algebraMap ℚ L (weight d b (baseIndex d b+n) l) *
        (factor b * (dbl x)^(baseIndex d b+n)) := by
  rw [shape]
  conv_lhs => rw [(sourcePoly d b l).as_sum_range_C_mul_X_pow' h]
  rw [map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [map_mul, aeval_C, map_pow, aeval_X]
  exact summand d b l n

theorem coeff_row_sum (d : ℕ) (b : Bool) (t l N : ℕ)
    (h : (sourcePoly d b l).natDegree < N) :
    (row d b l).coeff (exponent d b t) =
      ∑ n ∈ Finset.range N,
        mult d b t (baseIndex d b+n) * weight d b (baseIndex d b+n) l := by
  rw [row_sum d b l N h, HahnSeries.coeff_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
    smul_eq_mul, coeff_factor, mul_comm]

theorem coeff_row (d : ℕ) (b : Bool) (t l : ℕ) :
    (row d b l).coeff (if b then 2*(start d+t)-1 else 2*(start d+t)) =
      ∑ k ∈ terms d b t, mult d b t k * weight d b k l := by
  let N := max (length d b t) ((sourcePoly d b l).natDegree+1)
  change (row d b l).coeff (exponent d b t) = _
  rw [coeff_row_sum d b t l N (by unfold N; omega), terms, Finset.sum_image]
  · symm
    apply Finset.sum_subset (Finset.range_mono (le_max_left _ _))
    intro n _ hn
    rw [Finset.mem_range, length] at hn
    rw [mult_zero d b t _ (by omega), zero_mul]
  intro i _ j _ hij
  change baseIndex d b + i = baseIndex d b + j at hij
  omega

#print axioms support
#print axioms scale_order
#print axioms gain
#print axioms summand
#print axioms row_sum
#print axioms coeff_row_sum
#print axioms coeff_row

end DyadicNine.SourceRows
end
