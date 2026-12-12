module

public import DyadicNine.SourceRowsDivided
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Both source rows have an integral polynomial factor in s = 256 w.
Their initial powers are 2b+1 and 1-b respectively, with b = d+12.
-/

@[expose] public noncomputable section
namespace DyadicNine.SourceRows

open LevelTwo LaurentSign DoubleParameter Polynomial
local notation "L" => LaurentSeries ℚ

def baseIndex (d : ℕ) (b : Bool) : ℤ :=
  if b then -((d+11 : ℕ) : ℤ) else 2*(d+12:ℤ)+1

def factor (b : Bool) : L := if b then 16*(u-v)/2 else 1

def scale (b : Bool) (l : ℕ) : ℚ := 256^l / (if b then 16 else 2)

def firstPart (d l : ℕ) : L :=
  ∑ i ∈ (Finset.range (3*l+1)).filter (fun i => l+2*(d+12) < i),
    (↑(Nat.choose (3*l) i) : L) * scaledX^((i:ℤ)-l-baseIndex d false)

def secondPart (d l : ℕ) : L :=
  ∑ i ∈ (Finset.range (3*l+1)).filter (fun i => ¬ l+2*(d+12) < i),
    (↑(Nat.choose (3*l) i) : L) *
      (scaledX^(d+11) * ((u^((i:ℤ)-l)-v^((i:ℤ)-l))/(u-v)))

theorem first_mem (d l : ℕ) : firstPart d l ∈ poly := by
  apply poly.sum_mem
  intro i hi
  rw [Finset.mem_filter] at hi
  have h : 0 ≤ (i:ℤ)-l-baseIndex d false := by
    simp only [baseIndex, Bool.false_eq_true, ite_false]
    omega
  rw [← Int.toNat_of_nonneg h, zpow_natCast]
  exact mul_mem (natCast_mem _ _) (pow_mem s_mem _)

theorem second_mem (d l : ℕ) : secondPart d l ∈ poly := by
  apply poly.sum_mem
  intro i hi
  rw [Finset.mem_filter] at hi
  exact mul_mem (natCast_mem _ _) (divided_mem _ _ (by omega))

theorem first_shape (d l : ℕ) : row d false l =
    factor false * algebraMap ℚ L (scale false l) *
      scaledX^(baseIndex d false) * firstPart d l := by
  change High d l (dbl x) / 2 =
    1 * algebraMap ℚ L (256^l/2) * scaledX^(baseIndex d false) * firstPart d l
  rw [High, Finset.sum_div, firstPart, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [scaled_term, map_div₀, map_pow, map_ofNat, map_ofNat, zpow_sub₀ scaledX_ne,
    show 256*dbl x = scaledX from rfl]
  let := LevelTwo.charL
  have hs := scaledX_ne
  field_simp

theorem second_shape (d l : ℕ) : row d true l =
    factor true * algebraMap ℚ L (scale true l) *
      scaledX^(baseIndex d true) * secondPart d l := by
  rw [odd_eq_low, Low, Low, ← Finset.sum_sub_distrib, Finset.sum_div, secondPart,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [scaled_term, factor, scale, baseIndex, ite_true, map_div₀, map_pow, map_ofNat,
    zpow_neg, zpow_natCast, show 256*dual x = u from rfl, show 256*sign (dual x) = v from rfl]
  let := LevelTwo.charL
  have hs := scaledX_ne
  have hd := diff_ne
  field_simp

theorem exists_shape (d : ℕ) (b : Bool) (l : ℕ) :
    ∃ p : ℤ[X], row d b l =
      factor b * algebraMap ℚ L (scale b l) * scaledX^(baseIndex d b) * aeval scaledX p := by
  cases b with
  | false =>
    obtain ⟨p,hp⟩ := first_mem d l
    change aeval scaledX p = firstPart d l at hp
    exact ⟨p, by rw [hp, first_shape]⟩
  | true =>
    obtain ⟨p,hp⟩ := second_mem d l
    change aeval scaledX p = secondPart d l at hp
    exact ⟨p, by rw [hp, second_shape]⟩

def sourcePoly (d : ℕ) (b : Bool) (l : ℕ) : ℤ[X] :=
  if l ≤ d+12 then 0 else (exists_shape d b l).choose

theorem shape (d : ℕ) (b : Bool) (l : ℕ) : row d b l =
    factor b * algebraMap ℚ L (scale b l) * scaledX^(baseIndex d b) *
      aeval scaledX (sourcePoly d b l) := by
  rw [sourcePoly]
  split
  · rename_i h
    rw [row_zero d b l h, map_zero, mul_zero]
  exact (exists_shape d b l).choose_spec

#print axioms first_mem
#print axioms second_mem
#print axioms first_shape
#print axioms second_shape
#print axioms exists_shape
#print axioms shape

end DyadicNine.SourceRows
end
