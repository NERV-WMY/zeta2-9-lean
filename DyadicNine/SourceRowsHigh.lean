module

public import DyadicNine.DeltaIntegral
public import DyadicNine.TraceRoots
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Positive tail of a source monomial in the level-two coordinate.
-/

@[expose] public noncomputable section
namespace DyadicNine.SourceRows

open LevelTwo LaurentSign
local notation "L" => LaurentSeries ℚ

def High (d l : ℕ) (z : L) : L :=
  ∑ i ∈ (Finset.range (3*l+1)).filter (fun i => l+2*(d+12) < i),
    algebraMap ℚ L (↑(Nat.choose (3*l) i) * 256^i) * z^((i:ℤ)-l)

def Low (d l : ℕ) (z : L) : L :=
  ∑ i ∈ (Finset.range (3*l+1)).filter (fun i => ¬ l+2*(d+12) < i),
    algebraMap ℚ L (↑(Nat.choose (3*l) i) * 256^i) * z^((i:ℤ)-l)

def row (d : ℕ) (b : Bool) (l : ℕ) : L :=
  if b then (High d l (sign (dual x)) - High d l (dual x))/2 else High d l (dbl x)/2

theorem high_zero (d l : ℕ) (hl : l ≤ d+12) (z : L) : High d l z = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_filter, Finset.mem_range] at hi
  omega

theorem row_zero (d : ℕ) (b : Bool) (l : ℕ) (hl : l ≤ d+12) : row d b l = 0 := by
  simp [row, high_zero d l hl]

theorem high_add_low (d l : ℕ) {z : L} (hz : z ≠ 0) :
    High d l z + Low d l z = Z z ^ l := by
  rw [High, Low, Finset.sum_filter_add_sum_filter_not, Z, div_pow, ← pow_mul,
    add_comm (1:L), add_pow, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, map_natCast, map_pow, map_ofNat, zpow_sub₀ hz,
    zpow_natCast, zpow_natCast, one_pow, mul_pow]
  ring

theorem odd_eq_low (d l : ℕ) :
    row d true l = (Low d l (dual x) - Low d l (sign (dual x)))/2 := by
  have h := high_add_low d l DoubleParameter.dual_ne
  have k := high_add_low d l DoubleParameter.ord_x₂.ne
  rw [Z_dual] at h
  rw [DoubleParameter.Z₂] at k
  change (High d l (sign (dual x))-High d l (dual x))/2 = _
  congr 1
  linear_combination k - h

theorem scaled_term (l i : ℕ) (z : L) :
    algebraMap ℚ L (↑(Nat.choose (3*l) i) * 256^i) * z^((i:ℤ)-l) =
      (256:L)^l * ↑(Nat.choose (3*l) i) * (256*z)^((i:ℤ)-l) := by
  let := LevelTwo.charL
  have h : (256:L) ≠ 0 := by norm_num
  rw [map_mul, map_natCast, map_pow, map_ofNat, mul_zpow, zpow_sub₀ h,
    zpow_natCast, zpow_natCast]
  field_simp

#print axioms high_zero
#print axioms row_zero
#print axioms high_add_low
#print axioms odd_eq_low
#print axioms scaled_term

end DyadicNine.SourceRows
end
