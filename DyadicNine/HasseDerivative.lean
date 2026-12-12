module

public import DyadicNine.HasseShift
public import DyadicNine.HasseIntegral
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
The logarithmic derivative of the shifted polynomial and the integral
error at the cusp. The shift may be the one used for every rank bound.
-/

@[expose] public noncomputable section
namespace DyadicNine.Hasse

open Ramanujan LaurentEuler Polynomial Pole
open scoped PowerSeries
local notation "L" => LaurentSeries ℚ

def logarithmic (f : L) : L := M⁻¹ * theta f / f

variable {f g : L}

theorem logarithmic_mul (hf : f ≠ 0) (hg : g ≠ 0) :
    logarithmic (f * g) = logarithmic f + logarithmic g := by
  rw [logarithmic, logarithmic, logarithmic, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem logarithmic_div (hf : f ≠ 0) (hg : g ≠ 0) :
    logarithmic (f / g) = logarithmic f - logarithmic g := by
  apply eq_sub_of_add_eq
  rw [← logarithmic_mul (div_ne_zero hf hg) hg, div_mul_cancel₀ _ hg]

theorem logarithmic_pow (hf : f ≠ 0) (n : ℕ) :
    logarithmic (f ^ n) = n * logarithmic f := by
  induction n with
  | zero => simp [logarithmic]
  | succ n ih =>
    rw [pow_succ, logarithmic_mul (pow_ne_zero _ hf) hf, ih, Nat.cast_succ, add_mul, one_mul]

theorem theta_aeval (h : ℚ[X]) :
    theta (aeval j h) = M * aeval j h.derivative := by
  induction h using Polynomial.induction_on with
  | C c => rw [aeval_C, Derivation.map_algebraMap, derivative_C, map_zero, mul_zero]
  | add a b ha hb =>
    rw [map_add, map_add, ha, hb, derivative_add, map_add, mul_add]
  | monomial n c ih =>
    rw [pow_succ, ← mul_assoc, map_mul, Derivation.leibniz, ih, aeval_X,
      show theta j = M from rfl, smul_eq_mul, smul_eq_mul,
      derivative_mul (g := X), derivative_X]
    simp only [map_mul, map_add, map_one, aeval_X]
    ring

def logSlope (p : ℕ) (h : ℚ[X]) : L :=
  aeval j h.derivative / aeval j h - (alpha p : L) / j - (beta p : L) / (j - 1728)

def approximation (p : ℕ) (h : ℚ[X]) : L := -(half p : L)⁻¹ * logSlope p h

def xi (p : ℕ) (h : ℚ[X]) : L := (u - approximation p h) / p

variable {p : ℕ} {h B : ℚ[X]} {N : ℕ}

theorem logarithmic_ratio (hh : h ≠ 0) :
    logarithmic (aeval j h / denominator p * M ^ half p) =
      logSlope p h + (half p : L) * u := by
  have h0 : aeval j h ≠ 0 := fun hz => transcendental_j ⟨h, hh, hz⟩
  have hj : logarithmic j = 1 / j := by
    rw [logarithmic, show theta j = M from rfl, inv_mul_cancel₀ M_ne_zero]
  have he : logarithmic (j - 1728) = 1 / (j - 1728) := by
    rw [logarithmic, map_sub, show theta 1728 = 0 from theta.map_natCast 1728, sub_zero,
      show theta j = M from rfl, inv_mul_cancel₀ M_ne_zero]
  have hh' : logarithmic (aeval j h) = aeval j h.derivative / aeval j h := by
    rw [logarithmic, theta_aeval, inv_mul_cancel_left₀ M_ne_zero]
  rw [logarithmic_mul (div_ne_zero h0 (denominator_ne p)) (pow_ne_zero _ M_ne_zero),
    logarithmic_div h0 (denominator_ne p), logarithmic_pow M_ne_zero, hh', denominator,
    logarithmic_mul (pow_ne_zero _ j_ne_zero) (pow_ne_zero _ j_sub_ne),
    logarithmic_pow j_ne_zero, logarithmic_pow j_sub_ne, hj, he,
    show logarithmic M = u from rfl, logSlope]
  ring

theorem logarithmic_perturbation (p : ℕ) (f : L) :
    logarithmic (1 + (p : L) * f) = (p : L) * (M⁻¹ * theta f * (1 + (p : L) * f)⁻¹) := by
  rw [logarithmic, map_add, show theta (1 : L) = 0 by simp, Derivation.leibniz,
    Derivation.map_natCast, smul_eq_mul, smul_eq_mul, div_eq_mul_inv]
  ring

theorem xi_formula (hp : 11 ≤ p) (hh : h ≠ 0)
    (he : aeval j h / denominator p * M ^ half p = 1 + (p : L) * f) :
    xi p h = (half p : L)⁻¹ * (M⁻¹ * theta f * (1 + (p : L) * f)⁻¹) := by
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  have hp0 : (p : L) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have he' := logarithmic_ratio (p := p) hh
  rw [he, logarithmic_perturbation] at he'
  rw [xi, approximation, div_eq_iff hp0, mul_assoc, mul_comm _ (p : L), he']
  have hm := half_ne hp
  field_simp
  ring

variable [Fact p.Prime]

theorem approximation_regular (hp : 11 ≤ p) (hh : h ≠ 0)
    {V : ℚ⟦X⟧} (hV : V ∈ series p) (hv0 : V.coeff 0 = 0)
    (he : aeval j h / denominator p * M ^ half p = 1 + (p : L) * (V : L)) :
    approximation p h ∈ regular p ∧ xi p h ∈ regular p := by
  have hx : xi p h ∈ regular p := by
    rw [xi_formula hp hh he]
    exact mul_mem (inv_half_regular hp) (mul_mem
      (mul_mem (inv_M_regular hp) (theta_regular (coe_regular hV)))
      (perturbation_regular hV hv0))
  have hdiff : u - approximation p h = xi p h * p := by
    let : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
    rw [xi, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega : p ≠ 0))]
  have ha : approximation p h = u - xi p h * p := by rw [← hdiff, sub_sub_cancel]
  exact ⟨ha.symm ▸ sub_mem (u_regular hp) (mul_mem hx (natCast_mem _ _)), hx⟩

theorem shifted_regular (hp : 11 ≤ p) (hb : IsLift p B) (hh : shift B p N ≠ 0)
    (hd : (shift B p N).natDegree = p / 12)
    (hl : (shift B p N).leadingCoeff = B.leadingCoeff) :
    approximation p (shift B p N) ∈ regular p ∧ xi p (shift B p N) ∈ regular p := by
  obtain ⟨V, hV, hv0, he⟩ := shift_congruent hp hb hd hl
  exact approximation_regular hp hh hV hv0 he

theorem exists_approximation (hp : 11 ≤ p) :
    ∃ B : ℚ[X], IsLift p B ∧ ∃ N : ℕ, let h := shift B p N
      Good (elliptic (1728 : ℚ)) h ∧ h.natDegree = p / 12 ∧ h.leadingCoeff = (-1) ^ half p ∧
      (∀ n, h.coeff n ∈ integers p) ∧ approximation p h ∈ regular p ∧ xi p h ∈ regular p := by
  obtain ⟨B, hb, N, hg, hd, hl, hc, V, hV, hv0, he⟩ := exists_shift hp
  exact ⟨B, hb, N, hg, hd, hl, hc, approximation_regular hp hg.1 hV hv0 he⟩

#print axioms logarithmic_mul
#print axioms logarithmic_div
#print axioms logarithmic_pow
#print axioms theta_aeval
#print axioms logarithmic_ratio
#print axioms logarithmic_perturbation
#print axioms xi_formula
#print axioms approximation_regular
#print axioms shifted_regular
#print axioms exists_approximation

end DyadicNine.Hasse
end

