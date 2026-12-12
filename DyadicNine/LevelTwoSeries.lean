module

public import DyadicNine.Duplication
public import DyadicNine.Lambert
public import DyadicNine.LevelTwo
public import DyadicNine.RamanujanCoordinate
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.NormNum

/-!
The two rational coordinates and the Lambert forcing terms, now
specialized to the Fourier series over the rational numbers.
-/

@[expose] public noncomputable section
namespace DyadicNine.LevelTwo

open LaurentEuler Ramanujan
open scoped PowerSeries
local notation "L" => LaurentSeries ℚ

def dbl : L →ₐ[ℚ] L := LaurentEuler.expand (d := 2) (by decide)
def B : L := Duplication.b
def x : L := dbl Δ / Δ
def shift (c : ℚ) : L := algebraMap ℚ L c + Lambert.G
def residual : L := -(31*dbl Q*dbl R)/4096

theorem dbl_coe (f : ℚ⟦X⟧) :
    dbl (f : L) = (Duplication.twice f : L) := Lambert.expand_two_coe f

theorem B_ne : B ≠ 0 := by
  apply HahnSeries.ne_zero_of_coeff_ne_zero (g := ((0 : ℕ) : ℤ))
  rw [B, LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    Duplication.init_b.1]
  exact one_ne_zero

theorem concrete : DoubleSheet B Q R Δ (dbl Q) (dbl R) (dbl Δ) := by
  refine ⟨⟨?_, discriminant_relation, delta_ne_zero, B_ne, Q_ne_zero, R_ne_zero⟩, ?_, ?_,
    ?_, (map_ne_zero_iff dbl dbl.injective).mpr delta_ne_zero,
    (map_ne_zero_iff dbl dbl.injective).mpr Q_ne_zero,
    (map_ne_zero_iff dbl dbl.injective).mpr R_ne_zero⟩
  · have a := congrArg (algebraMap ℚ⟦X⟧ L) Duplication.cubic
    simp only [map_sub, map_mul, map_pow, map_ofNat] at a
    exact a
  · rw [Q, dbl_coe]
    have a := congrArg (algebraMap ℚ⟦X⟧ L) Duplication.doubled_four
    simp only [map_sub, map_mul, map_pow, map_ofNat] at a
    exact a
  · rw [R, dbl_coe]
    have a := congrArg (algebraMap ℚ⟦X⟧ L) Duplication.doubled_six
    simp only [map_sub, map_mul, map_pow, map_ofNat] at a
    exact a
  · simpa only [map_sub, map_mul, map_pow, map_ofNat] using
      congrArg dbl discriminant_relation

theorem x_ne : x ≠ 0 := div_ne_zero concrete.d₂0 delta_ne_zero

theorem x_delta : x * Δ = dbl Δ := div_mul_cancel₀ _ delta_ne_zero

theorem shift_nine (c : ℚ) : theta^[9] (shift c) = (dbl Q * dbl R - Q * R) / 264 := by
  rw [← map_mul]
  exact Lambert.theta_nine_shift c

theorem residual_coeff : residual.coeff 0 = -31/4096 := by
  have eq : residual = ((-31:ℚ)/4096) • dbl (Q*R) := by
    rw [← HahnSeries.C_mul_eq_smul, map_div₀, map_neg, map_ofNat, map_ofNat, map_mul,
      residual, div_mul_eq_mul_div, neg_mul, ← mul_assoc]
  rw [eq, HahnSeries.coeff_smul, smul_eq_mul, dbl,
    show (0 : ℤ) = 2 * ((0 : ℕ) : ℤ) by decide, coeff_expand,
    Q, R, ← PowerSeries.coe_mul, LaurentSeries.coeff_coe_powerSeries,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, Duplication.init_e4.1,
    Duplication.init_e6.1, mul_one, mul_one]

local instance charL : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap ℚ L).injective

theorem Z_x : Z x = j := by
  rw [x, concrete.ratio]
  exact concrete.toSheet.j_formula

theorem Z_dual : Z (dual x) = dbl j := by
  rw [x, concrete.dual_coord, j, map_div₀, map_pow]
  exact concrete.other.j_formula

theorem DZ_x : DZ x * B = M := by
  rw [x, concrete.ratio, M_formula]
  exact concrete.toSheet.M_formula

theorem DZ_dual : DZ (dual x) * (-B/2) = dbl M := by
  rw [x, concrete.dual_coord, M_formula, map_div₀, map_neg, map_mul, map_pow]
  exact concrete.other.M_formula

theorem first (c : ℚ) : M^5 * force x = theta^[9] (shift c) := by
  rw [M_formula, shift_nine]
  exact concrete.first_forcing

theorem second (c : ℚ) : theta^[9] (shift c) / 512 =
    residual - 2 * ((dbl M)^5 * force (dual x)) := by
  rw [shift_nine, M_formula, map_div₀, map_neg, map_mul, map_pow]
  exact concrete.other_forcing

#print axioms dbl_coe
#print axioms B_ne
#print axioms concrete
#print axioms x_ne
#print axioms x_delta
#print axioms shift_nine
#print axioms residual_coeff
#print axioms Z_x
#print axioms Z_dual
#print axioms DZ_x
#print axioms DZ_dual
#print axioms first
#print axioms second

end DyadicNine.LevelTwo
end
