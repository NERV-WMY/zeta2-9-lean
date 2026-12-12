module

public import DyadicNine.SourceRowsShape
public import DyadicNine.TraceTail
public import DyadicNine.WindowParity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
The triangular multipliers are integral even for negative indices.
The odd coefficient of a half-difference equals the same coefficient
of its first term.
-/

@[expose] public noncomputable section
namespace DyadicNine.SourceRows

open LevelTwo LaurentSign DoubleParameter DeltaIntegral
local notation "L" => LaurentSeries ℚ

def length (d : ℕ) (b : Bool) (t : ℕ) := (start d+t-baseIndex d b+1).toNat

def terms (d : ℕ) (b : Bool) (t : ℕ) : Finset ℤ :=
  (Finset.range (length d b t)).image fun n : ℕ => baseIndex d b + n

def exponent (d : ℕ) (b : Bool) (t : ℕ) : ℤ :=
  if b then 2*(start d+t)-1 else 2*(start d+t)

def mult (d : ℕ) (b : Bool) (t : ℕ) (k : ℤ) : ℚ :=
  if b then (x⁻¹ * (dbl x)^k).coeff (2*(start d+t)-1)
  else ((dbl x)^k).coeff (2*(start d+t))

theorem above (d : ℕ) (b : Bool) (t : ℕ) (k : ℤ) (h : k ∈ terms d b t) :
    (if b then -(d+12:ℤ) else 2*(d+12:ℤ)) < k := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
  cases b <;> simp only [baseIndex, ite_true, Bool.false_eq_true, ite_false] <;> omega

theorem xpow_mem (k : ℤ) : (dbl x)^k ∈ laurent := by
  have h : dbl x ∈ laurent :=
    expand_mem (power_le x_mem) (by decide : (0:ℤ) < 2)
  have hi : (dbl x)⁻¹ ∈ laurent := by
    rw [← map_inv₀]
    exact expand_mem x_inv_mem (by decide : (0:ℤ) < 2)
  cases k with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact pow_mem h _
  | negSucc n => rw [zpow_negSucc, ← inv_pow]; exact pow_mem hi _

theorem mult_int (d : ℕ) (b : Bool) (t : ℕ) (k : ℤ) :
    ∃ z : ℤ, (z:ℚ) = mult d b t k := by
  cases b with
  | false => exact mem_laurent.mp (xpow_mem k) _
  | true => exact mem_laurent.mp (laurent.mul_mem x_inv_mem (xpow_mem k)) _

theorem integral (d : ℕ) (b : Bool) (t : ℕ) (k : ℤ) (_ : k ∈ terms d b t) :
    OddDet.AtLeast 2 0 (mult d b t k) := by
  obtain ⟨z,hz⟩ := mult_int d b t k
  rw [← hz]
  exact OddDet.AtLeast.intCast _ _

theorem xpow_order (k : ℤ) : ExactOrder (2*k) ((dbl x)^k) := by
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, mul_comm]
    exact ord_x₀.pow n
  | negSucc n =>
    rw [zpow_negSucc]
    convert (ord_x₀.pow (n+1)).inv using 1
    omega

theorem mult_zero (d : ℕ) (b : Bool) (t : ℕ) (k : ℤ) (h : start d+t < k) :
    mult d b t k = 0 := by
  cases b with
  | false => exact (xpow_order k).lower.coeff (by omega)
  | true => exact (ord_x.inv.mul (xpow_order k)).lower.coeff (by omega)

theorem factor_true : factor true = (x⁻¹-sign (x⁻¹))/2 := by
  have h : 16*u = x⁻¹ := by
    let := LevelTwo.charL
    rw [u, dual]
    ring_nf
  have k := congrArg sign h
  rw [map_mul, map_ofNat, show sign u = v by rw [u, v, map_mul, map_ofNat]] at k
  change 16*(u-v)/2 = _
  rw [mul_sub, h, k]

theorem coeff_half_diff (f : L) {n : ℤ} (hn : Odd n) :
    ((f-sign f)/2).coeff n = f.coeff n := by
  have h : (f-sign f)/2 = HahnSeries.C ((2:ℚ)⁻¹) * (f-sign f) := by
    rw [map_inv₀, map_ofNat, div_eq_mul_inv, mul_comm]
  rw [h, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul,
    HahnSeries.coeff_sub, coeff_sign, hn.neg_one_zpow]
  ring

theorem coeff_factor (d : ℕ) (b : Bool) (t : ℕ) (k : ℤ) :
    (factor b * (dbl x)^k).coeff (exponent d b t) = mult d b t k := by
  cases b with
  | false => simp [factor, exponent, mult]
  | true =>
    have h : Odd (2*(start d+t)-1) := by rw [Int.odd_iff]; omega
    have he := coeff_half_diff (x⁻¹ * (dbl x)^k) h
    rw [map_mul, map_zpow₀, sign_dbl] at he
    rw [factor_true, div_mul_eq_mul_div, sub_mul]
    exact he

#print axioms above
#print axioms xpow_mem
#print axioms mult_int
#print axioms integral
#print axioms xpow_order
#print axioms mult_zero
#print axioms factor_true
#print axioms coeff_half_diff
#print axioms coeff_factor

end DyadicNine.SourceRows
end
