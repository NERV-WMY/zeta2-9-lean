module

public import DyadicNine.HassePolynomial
public import DyadicNine.PoleApprox
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Any shift preserving the degree and leading coefficient still gives
a normalized expansion in 1 + p q ℤ_(p)[[q]]. In degree zero the two
conditions force the shift to vanish.
-/

@[expose] public noncomputable section
namespace DyadicNine.Hasse

open Ramanujan Polynomial Pole
open scoped PowerSeries

def denominator (p : ℕ) : LaurentSeries ℚ :=
  j ^ alpha p * (j - 1728) ^ beta p

theorem j_sub_ne : j - 1728 ≠ 0 :=
  left_ne_zero_of_mul (elliptic_delta.trans_ne (pow_ne_zero _ R_ne_zero))

theorem denominator_ne (p : ℕ) : denominator p ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ j_ne_zero) (pow_ne_zero _ j_sub_ne)

variable {p : ℕ} [Fact p.Prime] {B : ℚ[X]} {N : ℕ}

theorem normalized_inverse (hp : 11 ≤ p) :
    M ^ half p / denominator p = (-1) ^ half p *
      (factor (a4 p) (a6 p) (p / 12) : LaurentSeries ℚ) := by
  apply (div_eq_iff (denominator_ne p)).mpr
  rw [mul_assoc, mul_comm _ (denominator p), denominator, normalization hp,
    ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

theorem shift_zero (hb : IsLift p B) (hs : p / 12 = 0)
    (hd : (shift B p N).natDegree = p / 12)
    (hl : (shift B p N).leadingCoeff = B.leadingCoeff) : N = 0 := by
  rw [leadingCoeff, leadingCoeff, hd, hb.2.1, hs, shift, coeff_add, coeff_C_zero,
    add_eq_left, mul_eq_zero, Nat.cast_eq_zero, Nat.cast_eq_zero] at hl
  exact hl.resolve_left (Fact.out : p.Prime).ne_zero

theorem shift_mem (hb : IsLift p B) (N n : ℕ) : (shift B p N).coeff n ∈ integers p := by
  rw [shift, coeff_add, coeff_C]
  apply add_mem (hb.2.2.2.1 n)
  split
  · exact mul_mem (natCast_mem _ _) (natCast_mem _ _)
  · exact zero_mem _

theorem X_mem : (PowerSeries.X : ℚ⟦X⟧) ∈ series p := by
  refine mem_series.mpr fun n => ?_
  rw [PowerSeries.coeff_X]
  split
  · exact one_mem _
  · exact zero_mem _

theorem shift_congruent (hp : 11 ≤ p) (hb : IsLift p B)
    (hd : (shift B p N).natDegree = p / 12)
    (hl : (shift B p N).leadingCoeff = B.leadingCoeff) :
    ∃ V ∈ series p, V.coeff 0 = 0 ∧
      aeval j (shift B p N) / denominator p * M ^ half p =
        1 + (p : LaurentSeries ℚ) * (V : LaurentSeries ℚ) := by
  obtain ⟨W, hw, he⟩ := expansion_congruent hp
  let x := (N : ℚ) * (-1) ^ half p
  let F := factor (a4 p) (a6 p) (p / 12)
  have hx : x ∈ integers p := mul_mem (natCast_mem _ _) (pow_mem (neg_mem (one_mem _)) _)
  refine ⟨PowerSeries.X * W + PowerSeries.C x * F,
    add_mem (mul_mem X_mem hw) (mul_mem (C_mem hx) (factor_mem hp _ _ _)), ?_, ?_⟩
  · rw [map_add, PowerSeries.coeff_zero_X_mul, zero_add, PowerSeries.coeff_C_mul]
    by_cases hs : p / 12 = 0
    · simp [x, shift_zero hb hs hd hl]
    · unfold F factor
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_pow,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply delta, coeff_delta_zero,
        zero_pow hs, mul_zero, mul_zero]
  · have hB : aeval j B = denominator p * (expansion p : LaurentSeries ℚ) / M ^ half p :=
      hb.2.2.2.2
    have hB' : aeval j B / denominator p * M ^ half p = (expansion p : LaurentSeries ℚ) := by
      rw [hB]
      field_simp [denominator_ne p, M_ne_zero]
    rw [shift, map_add, aeval_C, map_mul, map_natCast, map_natCast, add_div, add_mul,
      hB', div_mul_eq_mul_div, mul_div_assoc, normalized_inverse hp, he,
      PowerSeries.coe_add, PowerSeries.coe_one, PowerSeries.coe_mul, PowerSeries.coe_C,
      map_natCast, PowerSeries.coe_add, PowerSeries.coe_mul (PowerSeries.C x),
      PowerSeries.coe_C]
    unfold x F
    rw [map_mul (HahnSeries.C (Γ := ℤ) (R := ℚ)), map_natCast, map_pow, map_neg, map_one]
    ring

theorem exists_shift (hp : 11 ≤ p) :
    ∃ B : ℚ[X], IsLift p B ∧ ∃ N : ℕ, let h := shift B p N
      Good (elliptic (1728 : ℚ)) h ∧ h.natDegree = p / 12 ∧ h.leadingCoeff = (-1) ^ half p ∧
      (∀ n, h.coeff n ∈ integers p) ∧ ∃ V ∈ series p, V.coeff 0 = 0 ∧
        aeval j h / denominator p * M ^ half p = 1 + (p : LaurentSeries ℚ) * (V : LaurentSeries ℚ) := by
  obtain ⟨B, hb⟩ := exists_lift hp
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨N, hg, hd, hl⟩ := good_shift hb.1 (elliptic_ne 1728) hp0
  have hd' := hd.trans hb.2.1
  exact ⟨B, hb, N, hg, hd', hl.trans hb.2.2.1, shift_mem hb N, shift_congruent hp hb hd' hl⟩

#print axioms j_sub_ne
#print axioms denominator_ne
#print axioms normalized_inverse
#print axioms shift_zero
#print axioms shift_mem
#print axioms X_mem
#print axioms shift_congruent
#print axioms exists_shift

end DyadicNine.Hasse
end

