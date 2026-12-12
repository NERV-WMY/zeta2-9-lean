module

public import DyadicNine.EisensteinWeightSeries
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Fixed-weight rational functions for the odd-divisor series in the level-two
coordinate. The denominator exponent is uniform across all monomials.
-/

@[expose] public noncomputable section
namespace DyadicNine.EisensteinWeight

open scoped PowerSeries
open LevelTwo Ramanujan Polynomial
local notation "L" => LaurentSeries ℚ

set_option maxHeartbeats 800000

abbrev polynomials : Subalgebra ℚ L := (aeval x : ℚ[X] →ₐ[ℚ] L).range

abbrev unitDisc : Subalgebra ℚ L := Algebra.adjoin ℚ ({x, (1+64*x)⁻¹} : Set L)

def ratio : L := (1+64*x)/B

theorem x_mem : x ∈ polynomials := ⟨X, aeval_X x⟩

theorem C_mem (r : ℚ) : HahnSeries.C r ∈ polynomials := by
  rw [← LaurentSeries.algebraMap_apply]
  exact polynomials.algebraMap_mem r

theorem denominator_mem : 1+64*x ∈ polynomials :=
  add_mem (one_mem _) (mul_mem (ofNat_mem _ 64) x_mem)

section
attribute [local instance] LevelTwo.charL

theorem denominator_ne : 1+64*x ≠ 0 := by
  rw [x, concrete.ratio, concrete.toSheet.at64]
  exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 B_ne)) concrete.toSheet.h_ne

theorem Q_clear : Q*(1+64*x) = B^2*(1+256*x) := by
  rw [x, concrete.ratio, concrete.toSheet.at64, concrete.toSheet.at256]
  ring

theorem R_clear : R*(1+64*x) = B^3*(1-512*x) := by
  rw [x, concrete.ratio, concrete.toSheet.at64, ← neg_sub, concrete.toSheet.at512]
  have hb := B_ne
  have hh := concrete.toSheet.h_ne
  field_simp

theorem Q2_clear : dbl Q*(1+64*x) = B^2*(1+16*x) := by
  linear_combination (1+64*x)*concrete.four/4 - Q_clear/4

theorem R2_clear : dbl R*(1+64*x) = B^3*(1-8*x) := by
  linear_combination (1+64*x)*concrete.six/8 - 3*B*Q_clear/8

end

theorem clear_scaled {U V : L} (n : ℕ) (hu : U*(1+64*x) = B^(n+1)*V)
    (hv : V ∈ polynomials) : U*ratio^(n+1) ∈ polynomials := by
  have e : U*ratio^(n+1) = V*(1+64*x)^n := by
    rw [ratio, div_pow, ← mul_div_assoc, div_eq_iff (pow_ne_zero _ B_ne),
      pow_succ' (1+64*x), ← mul_assoc, hu]
    ring
  rw [e]
  exact mul_mem hv (pow_mem denominator_mem n)

theorem Q_scaled : Q * ratio^2 ∈ polynomials :=
  clear_scaled 1 Q_clear (add_mem (one_mem _) (mul_mem (ofNat_mem _ 256) x_mem))

theorem R_scaled : R * ratio^3 ∈ polynomials :=
  clear_scaled 2 R_clear (sub_mem (one_mem _) (mul_mem (ofNat_mem _ 512) x_mem))

theorem Q2_scaled : dbl Q * ratio^2 ∈ polynomials :=
  clear_scaled 1 Q2_clear (add_mem (one_mem _) (mul_mem (ofNat_mem _ 16) x_mem))

theorem R2_scaled : dbl R * ratio^3 ∈ polynomials :=
  clear_scaled 2 R2_clear (sub_mem (one_mem _) (mul_mem (ofNat_mem _ 8) x_mem))

theorem monomial_scaled {U V : L} (hU : U*ratio^2 ∈ polynomials)
    (hV : V*ratio^3 ∈ polynomials) (c : ℚ) (a b k : ℕ) (hab : 4*a+6*b=k) :
    HahnSeries.C c * (U^a * V^b) * ratio^(k/2) ∈ polynomials := by
  have e : HahnSeries.C c * (U^a * V^b) * ratio^(k/2) =
      HahnSeries.C c * ((U*ratio^2)^a * (V*ratio^3)^b) := by
    rw [show k/2 = 2*a+3*b by omega, pow_add, pow_mul, pow_mul, mul_pow, mul_pow]
    ring
  rw [e]
  exact mul_mem (C_mem c) (mul_mem (pow_mem hU a) (pow_mem hV b))

theorem scaled_series {k : ℕ} (hk : 3 ≤ k) (he : Even k) :
    (series k : L)*ratio^(k/2) ∈ polynomials ∧
      dbl (series k : L)*ratio^(k/2) ∈ polynomials := by
  apply series_homogeneous hk he (fun f => (f : L)*ratio^(k/2) ∈ polynomials ∧
    dbl (f : L)*ratio^(k/2) ∈ polynomials)
  · simp only [map_zero, zero_mul]
    exact ⟨zero_mem _, zero_mem _⟩
  · intro u v hu hv
    simp only [map_add, add_mul]
    exact ⟨add_mem hu.1 hv.1, add_mem hu.2 hv.2⟩
  · intro c a b hab
    have hc : dbl (HahnSeries.C c) = HahnSeries.C c := by
      rw [← LaurentSeries.algebraMap_apply, dbl.commutes]
    simp only [PowerSeries.coe_C, map_mul, map_pow, hc]
    exact ⟨monomial_scaled Q_scaled R_scaled c a b k hab,
      monomial_scaled Q2_scaled R2_scaled c a b k hab⟩

theorem T_scaled {k : ℕ} (hk : 3 ≤ k) (he : Even k) :
    (T k : L)*ratio^(k/2) ∈ polynomials := by
  obtain ⟨h₁,h₂⟩ := scaled_series hk he
  rw [T_laurent hk he, mul_assoc, sub_mul, mul_assoc (HahnSeries.C _)]
  exact mul_mem (C_mem _) (sub_mem h₁ (mul_mem (C_mem _) h₂))

theorem exists_representation {k : ℕ} (hk : 3 ≤ k) (he : Even k) :
    ∃ p : ℚ[X], (T k : L) / B^(k/2) = aeval x p / (1+64*x)^(k/2) := by
  obtain ⟨p,hp⟩ := T_scaled hk he
  change aeval x p = (T k : L)*ratio^(k/2) at hp
  refine ⟨p, (eq_div_iff (pow_ne_zero _ denominator_ne)).mpr ?_⟩
  rw [hp, ratio, div_pow]
  ring

theorem T_representation (a : ℕ) :
    ∃ p : ℚ[X], (T (weight a) : L) / B^(weight a/2) =
      aeval x p / (1+64*x)^(weight a/2) :=
  exists_representation ((by decide : 3 ≤ 8).trans (eight_le_weight a)) (weight_even a)

theorem T_div_representation (a : ℕ) :
    ∃ p : ℚ[X], (T (weight a) : L) / B^(weight a/2) / (1+64*x)^2 =
      aeval x p / (1+64*x)^(weight a/2+2) := by
  obtain ⟨p,hp⟩ := T_representation a
  exact ⟨p, by rw [hp, div_div, pow_add]⟩

theorem T_mem (a : ℕ) : (T (weight a) : L) / B^(weight a/2) ∈ unitDisc := by
  obtain ⟨p,hp⟩ := T_representation a
  have h : polynomials ≤ unitDisc := by
    rw [polynomials, ← Algebra.adjoin_singleton_eq_range_aeval]
    exact Algebra.adjoin_mono (by simp)
  have hr : (1+64*x)⁻¹ ∈ unitDisc := Algebra.subset_adjoin (by simp)
  rw [hp, div_eq_mul_inv, ← inv_pow]
  exact mul_mem (h (show aeval x p ∈ polynomials from ⟨p,rfl⟩)) (pow_mem hr _)

#print axioms x_mem
#print axioms C_mem
#print axioms denominator_mem
#print axioms denominator_ne
#print axioms Q_clear
#print axioms R_clear
#print axioms Q2_clear
#print axioms R2_clear
#print axioms clear_scaled
#print axioms Q_scaled
#print axioms R_scaled
#print axioms Q2_scaled
#print axioms R2_scaled
#print axioms monomial_scaled
#print axioms scaled_series
#print axioms T_scaled
#print axioms exists_representation
#print axioms T_representation
#print axioms T_div_representation
#print axioms T_mem

end DyadicNine.EisensteinWeight
end
