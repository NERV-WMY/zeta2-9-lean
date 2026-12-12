module

public import DyadicNine.HasseBasis
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.Ring

/-!
Regular p-integral series inside the rational Laurent field. Inverting
a series with initial coefficient one takes place over the valuation
subring before embedding into the field.
-/

@[expose] public noncomputable section
namespace DyadicNine.Hasse

open Ramanujan LaurentEuler
open scoped PowerSeries

def regular (p : ℕ) [Fact p.Prime] : Subring (LaurentSeries ℚ) :=
  (series p).map (HahnSeries.ofPowerSeries ℤ ℚ)

variable {p : ℕ} [Fact p.Prime] {F : ℚ⟦X⟧} {f : LaurentSeries ℚ}

theorem coe_regular (hF : F ∈ series p) : (F : LaurentSeries ℚ) ∈ regular p :=
  ⟨F, hF, rfl⟩

theorem coeff_regular (hf : f ∈ regular p) (n : ℤ) :
    f.coeff n ∈ integers p ∧ (n < 0 → f.coeff n = 0) := by
  obtain ⟨G, hG, rfl⟩ := hf
  rw [PowerSeries.coeff_coe]
  split
  · exact ⟨zero_mem _, fun _ => rfl⟩
  next hn => exact ⟨mem_series.mp hG _, fun h => (hn h).elim⟩

theorem theta_regular (hf : f ∈ regular p) : theta f ∈ regular p := by
  obtain ⟨G, hG, rfl⟩ := hf
  rw [theta_coe_powerSeries]
  apply coe_regular
  refine mem_series.mpr fun n => ?_
  change (euler G).coeff n ∈ integers p
  rw [coeff_euler]
  exact mul_mem (natCast_mem _ _) (mem_series.mp hG n)

theorem inv_regular (hF : F ∈ series p) (h0 : F.coeff 0 = 1) :
    (F : LaurentSeries ℚ)⁻¹ ∈ regular p := by
  obtain ⟨G, rfl⟩ := hF
  rw [PowerSeries.coeff_map] at h0
  have hg : PowerSeries.constantCoeff G = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact Subtype.ext h0
  have hunit : IsUnit G := PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hg]; exact isUnit_one)
  obtain ⟨H, hH⟩ := hunit.exists_right_inv
  let ι := PowerSeries.map (integers p).subtype
  have heq : ((ι G : ℚ⟦X⟧) : LaurentSeries ℚ) * (ι H : LaurentSeries ℚ) = 1 := by
    rw [← PowerSeries.coe_mul, ← map_mul, hH, map_one, PowerSeries.coe_one]
  rw [inv_eq_of_mul_eq_one_right heq]
  exact coe_regular ⟨H, rfl⟩

theorem inv_M_regular (hp : 11 ≤ p) : M⁻¹ ∈ regular p := by
  have hq : Q⁻¹ ∈ regular p := inv_regular e4_mem (by simp [e4, coeff_eisenstein])
  have hr : R⁻¹ ∈ regular p := inv_regular e6_mem (by simp [e6, coeff_eisenstein])
  rw [M_formula, inv_div, div_eq_mul_inv,
    show (-(Q ^ 2 * R))⁻¹ = -((Q ^ 2 * R)⁻¹) from inv_neg, mul_inv_rev, ← inv_pow]
  exact mul_mem (coe_regular (delta_mem hp)) (neg_mem (mul_mem hr (pow_mem hq _)))

theorem u_regular (hp : 11 ≤ p) : u ∈ regular p := by
  have h : u = -theta M⁻¹ := by
    rw [u, Derivation.leibniz_inv, smul_eq_mul, div_eq_mul_inv]
    ring
  rw [h]
  exact neg_mem (theta_regular (inv_M_regular hp))

omit [Fact p.Prime] in
theorem half_ne (hp : 11 ≤ p) : (half p : LaurentSeries ℚ) ≠ 0 := by
  let : CharZero (LaurentSeries ℚ) :=
    charZero_of_injective_algebraMap (algebraMap ℚ (LaurentSeries ℚ)).injective
  exact Nat.cast_ne_zero.mpr (by unfold half; omega)

theorem inv_half_regular (hp : 11 ≤ p) : (half p : LaurentSeries ℚ)⁻¹ ∈ regular p := by
  have hm : 0 < half p := by unfold half; omega
  have hmp : half p < p := by unfold half; omega
  have hi : (half p : ℚ)⁻¹ ∈ integers p := by
    rw [mem_integers, Rat.den_inv_of_ne_zero (Nat.cast_ne_zero.mpr hm.ne'),
      Rat.num_natCast, Int.natAbs_natCast]
    exact fun h => hmp.not_ge (Nat.le_of_dvd hm h)
  have h := coe_regular (C_mem hi)
  rw [PowerSeries.coe_C, map_inv₀, map_natCast] at h
  exact h

theorem perturbation_regular (hF : F ∈ series p) (h0 : F.coeff 0 = 0) :
    (1 + (p : LaurentSeries ℚ) * (F : LaurentSeries ℚ))⁻¹ ∈ regular p := by
  have h : 1 + PowerSeries.C (p : ℚ) * F ∈ series p :=
    add_mem (one_mem _) (mul_mem (C_mem (natCast_mem _ _)) hF)
  have h1 := inv_regular h (by
    rw [map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, h0, mul_zero, add_zero,
      ite_eq_left rfl])
  rw [PowerSeries.coe_add, PowerSeries.coe_one, PowerSeries.coe_mul,
    PowerSeries.coe_C, map_natCast] at h1
  exact h1

#print axioms coe_regular
#print axioms coeff_regular
#print axioms theta_regular
#print axioms inv_regular
#print axioms inv_M_regular
#print axioms u_regular
#print axioms half_ne
#print axioms inv_half_regular
#print axioms perturbation_regular

end DyadicNine.Hasse
end

