module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Rational coordinate, derivative and forcing on both level-two sheets.
We work over an arbitrary characteristic-zero field.
-/

@[expose] public noncomputable section

namespace DyadicNine.LevelTwo

variable {L : Type*} [Field L]

def Z (x : L) := (1 + 256*x)^3 / x
def DZ (x : L) := (512*x-1)*(1+256*x)^2 / x
def dual (x : L) := 1 / (4096*x)
def source (x : L) := x*(1+496*x)/(1+64*x)^2
def force (x : L) := source x / DZ x ^ 5
def k (b q : L) := q-b^2
def h (b q : L) := 4*b^2-q
def coord (b q : L) := k b q / (64 * h b q)

/-- Relations for one sheet of the cubic. -/
structure Sheet (b q r d : L) : Prop where
  cubic : r = 4*b^3 - 3*b*q
  disc : q^3-r^2 = 1728*d
  d0 : d ≠ 0
  b0 : b ≠ 0
  q0 : q ≠ 0
  r0 : r ≠ 0

variable {b q r d q₂ r₂ d₂ : L}

theorem Sheet.factor (s : Sheet b q r d) : k b q * h b q ^ 2 = 1728*d := by
  rw [← s.disc, s.cubic]
  unfold k h
  ring

variable [CharZero L]

theorem Sheet.k_ne (s : Sheet b q r d) : k b q ≠ 0 := by
  have hn : k b q * h b q ^ 2 ≠ 0 := by rw [s.factor]; exact mul_ne_zero (by norm_num) s.d0
  exact left_ne_zero_of_mul hn

theorem Sheet.h_ne (s : Sheet b q r d) : h b q ≠ 0 := by
  intro he
  have ht := s.factor
  rw [he, zero_pow (by decide : 2 ≠ 0), mul_zero] at ht
  exact mul_ne_zero (by norm_num : (1728:L) ≠ 0) s.d0 ht.symm

theorem Sheet.coord_ne (s : Sheet b q r d) : coord b q ≠ 0 :=
  div_ne_zero s.k_ne (mul_ne_zero (by norm_num) s.h_ne)

theorem Sheet.at64 (s : Sheet b q r d) :
    1+64*coord b q = 3*b^2 / h b q := by
  have hh := s.h_ne
  unfold coord
  field_simp
  unfold k h
  ring

theorem Sheet.at256 (s : Sheet b q r d) :
    1+256*coord b q = 3*q / h b q := by
  have hh := s.h_ne
  unfold coord
  field_simp
  unfold k h
  ring

theorem Sheet.at512 (s : Sheet b q r d) :
    512*coord b q-1 = -(3*r)/(b*h b q) := by
  have hh := s.h_ne
  have hb := s.b0
  unfold coord
  field_simp
  rw [s.cubic]
  unfold k h
  ring

theorem Sheet.j_formula (s : Sheet b q r d) : Z (coord b q) = q^3/d := by
  rw [Z, s.at256, coord]
  have hk := s.k_ne
  have hh := s.h_ne
  have hd := s.d0
  field_simp
  linear_combination -q^3*s.factor

theorem Sheet.M_formula (s : Sheet b q r d) :
    DZ (coord b q) * b = -(q^2*r)/d := by
  rw [DZ, s.at512, s.at256, coord]
  have hk := s.k_ne
  have hh := s.h_ne
  have hd := s.d0
  have hb := s.b0
  field_simp
  linear_combination q^2*r*s.factor

theorem Sheet.DZ_ne (s : Sheet b q r d) : DZ (coord b q) ≠ 0 := by
  apply left_ne_zero_of_mul (b := b)
  rw [s.M_formula]
  exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 s.q0) s.r0)) s.d0

theorem Sheet.source_formula (s : Sheet b q r d) :
    b^5 * source (coord b q) = b*k b q*(4*h b q+31*k b q)/2304 := by
  rw [source, s.at64, coord]
  have hh := s.h_ne
  have hb := s.b0
  field_simp
  ring

theorem Sheet.product (s : Sheet b q r d) :
    (-(q^2*r)/d)^5 * force (coord b q) = b*k b q*(4*h b q+31*k b q)/2304 := by
  rw [← s.M_formula, force, mul_pow, ← s.source_formula]
  have hn := s.DZ_ne
  field_simp

/-- The change of sheet replaces b by -b/2. -/
structure DoubleSheet (b q r d q₂ r₂ d₂ : L) : Prop extends Sheet b q r d where
  four : 4 * q₂ = 5*b^2 - q
  six : 8 * r₂ = 11*b^3 - 3*b*q
  disc₂ : q₂^3-r₂^2 = 1728*d₂
  d₂0 : d₂ ≠ 0
  q₂0 : q₂ ≠ 0
  r₂0 : r₂ ≠ 0

theorem DoubleSheet.other (s : DoubleSheet b q r d q₂ r₂ d₂) :
    Sheet (-b/2) q₂ r₂ d₂ := by
  refine ⟨?_, s.disc₂, s.d₂0, div_ne_zero (neg_ne_zero.mpr s.b0) (by norm_num), s.q₂0, s.r₂0⟩
  linear_combination s.six / 8 - 3*b*s.four / 8

theorem DoubleSheet.factors (s : DoubleSheet b q r d q₂ r₂ d₂) :
    k (-b/2) q₂ = h b q/4 ∧ h (-b/2) q₂ = k b q/4 := by
  unfold k h
  constructor
  · linear_combination s.four / 4
  · linear_combination -s.four / 4

theorem DoubleSheet.ratio (s : DoubleSheet b q r d q₂ r₂ d₂) :
    d₂ / d = coord b q := by
  have ha := s.other.factor
  rw [s.factors.1, s.factors.2] at ha
  have hd : d ≠ 0 := s.d0
  have hh := s.toSheet.h_ne
  have hk := s.toSheet.k_ne
  have he : d = k b q * h b q ^ 2 / 1728 := by rw [s.toSheet.factor]; field_simp
  have he₂ : d₂ = h b q/4 * (k b q/4)^2 / 1728 := by rw [ha]; field_simp
  rw [he, he₂, coord]
  field_simp
  norm_num

theorem DoubleSheet.dual_coord (s : DoubleSheet b q r d q₂ r₂ d₂) :
    dual (d₂/d) = coord (-b/2) q₂ := by
  rw [s.ratio, dual, coord, coord, s.factors.1, s.factors.2]
  have hk := s.toSheet.k_ne
  have hh := s.toSheet.h_ne
  field_simp
  norm_num

theorem DoubleSheet.first_forcing (s : DoubleSheet b q r d q₂ r₂ d₂) :
    (-(q^2*r)/d)^5 * force (d₂/d) = (q₂*r₂-q*r)/264 := by
  rw [s.ratio, s.toSheet.product, s.cubic]
  have hq : q₂ = (5*b^2 - q)/4 := by linear_combination s.four / 4
  have hr : r₂ = (11*b^3 - 3*b*q)/8 := by linear_combination s.six / 8
  rw [hq, hr]
  unfold k h
  ring

theorem DoubleSheet.other_forcing (s : DoubleSheet b q r d q₂ r₂ d₂) :
    (q₂*r₂-q*r)/264 / 512 =
      -(31*q₂*r₂)/4096 - 2 * ((-(q₂^2*r₂)/d₂)^5 * force (dual (d₂/d))) := by
  rw [s.dual_coord, s.other.product, s.factors.1, s.factors.2, s.cubic]
  have hq : q₂ = (5*b^2 - q)/4 := by linear_combination s.four / 4
  have hr : r₂ = (11*b^3 - 3*b*q)/8 := by linear_combination s.six / 8
  rw [hq, hr]
  unfold k h
  ring

#print axioms Sheet.factor
#print axioms Sheet.k_ne
#print axioms Sheet.h_ne
#print axioms Sheet.coord_ne
#print axioms Sheet.at64
#print axioms Sheet.at256
#print axioms Sheet.at512
#print axioms Sheet.j_formula
#print axioms Sheet.M_formula
#print axioms Sheet.DZ_ne
#print axioms Sheet.source_formula
#print axioms Sheet.product
#print axioms DoubleSheet.other
#print axioms DoubleSheet.factors
#print axioms DoubleSheet.ratio
#print axioms DoubleSheet.dual_coord
#print axioms DoubleSheet.first_forcing
#print axioms DoubleSheet.other_forcing

end DyadicNine.LevelTwo
end
