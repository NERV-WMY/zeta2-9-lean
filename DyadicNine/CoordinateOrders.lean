module

public import DyadicNine.LaurentBounds
public import DyadicNine.CoverSheets
import Mathlib.Tactic.NormNum

/-!
Orders of the three roots, their differences and the jet factors.
-/

@[expose] public noncomputable section
namespace DyadicNine

open LevelTwo LaurentSign Ramanujan
open scoped PowerSeries
local notation "L" => LaurentSeries ℚ
attribute [local instance] LevelTwo.charL

theorem ExactOrder.doubled {f : L} {n : ℤ} (hf : ExactOrder n f) :
    ExactOrder (2*n) (dbl f) := by
  apply exactOrder_iff.mpr
  exact ⟨(map_ne_zero_iff dbl dbl.injective).mpr hf.ne, by rw [dbl, order_expand_two, hf.eq]⟩

theorem ExactOrder.signed {f : L} {n : ℤ} (hf : ExactOrder n f) :
    ExactOrder n (sign f) := by
  apply exactOrder_iff.mpr
  exact ⟨(map_ne_zero_iff sign sign.injective).mpr hf.ne, by rw [order_sign, hf.eq]⟩

theorem ExactOrder.diff_sign {f : L} {n : ℤ} (hf : ExactOrder n f) (hn : Odd n) :
    ExactOrder n (sign f - f) := by
  apply exactOrder_of_coeff (hf.signed.lower.sub hf.lower)
  rw [HahnSeries.coeff_sub, coeff_sign, hn.neg_one_zpow, neg_one_mul]
  intro h
  exact HahnSeries.coeff_orderTop_ne (show f.orderTop = ↑n from hf)
    (CharZero.eq_neg_self_iff.mp (sub_eq_zero.mp h).symm)

theorem AtLeast.powerSeries (f : ℚ⟦X⟧) : AtLeast 0 (f : L) := by
  apply atLeast_iff.mpr
  intro i hi
  rw [PowerSeries.coeff_coe, ite_eq_left hi]

theorem AtLeast.sign {f : L} {n : ℤ} (hf : AtLeast n f) : AtLeast n (LaurentSign.sign f) := by
  apply atLeast_iff.mpr
  intro i hi
  rw [coeff_sign, hf.coeff hi, mul_zero]

theorem AtLeast.dbl_zero {f : L} (hf : AtLeast 0 f) : AtLeast 0 (dbl f) := by
  rw [AtLeast, WithTop.coe_zero, HahnSeries.zero_le_orderTop_iff] at hf ⊢
  rw [dbl, order_expand_two]
  exact mul_nonneg (by decide) hf

theorem exactOrder_nat {n : ℕ} (hn : n ≠ 0) : ExactOrder 0 (n : L) := by
  have h := exactOrder_rat (Nat.cast_ne_zero (R := ℚ) |>.mpr hn)
  rwa [map_natCast] at h

theorem AtLeast.div_nat {f : L} {i : ℤ} (hf : AtLeast i f) {n : ℕ} (hn : n ≠ 0) :
    AtLeast i (f / n) := by
  rw [div_eq_mul_inv]
  exact (hf.mul (exactOrder_nat hn).inv.lower).mono (by omega)

namespace DoubleParameter

theorem ord_J : ExactOrder (-2) (algebraMap base L J) :=
  (exactOrder_iff.mpr ⟨j_ne_zero, order_j⟩).doubled

theorem ord_m : ExactOrder (-2) (dbl M) :=
  (exactOrder_iff.mpr ⟨M_ne_zero, order_M⟩).doubled

theorem ord_T : ExactOrder (-4) (algebraMap base L T) := by
  rw [T, map_mul, map_sub, map_ofNat]
  have h : ExactOrder 0 (1728 : L) := exactOrder_nat (n := 1728) (by decide)
  exact ord_J.mul (ord_J.sub h.lower (by decide))

theorem ord_H : ExactOrder (-2) H := ord_T.div ord_m

theorem ord_b₄ : ExactOrder (-8) b₄ := ord_m.pow 4

theorem ord_x : ExactOrder 1 x := exactOrder_iff.mpr ⟨x_ne, order_x⟩

theorem ord_x₀ : ExactOrder 2 (dbl x) := ord_x.doubled

theorem ord_x₁ : ExactOrder (-1) (dual x) := by
  have h : ExactOrder 0 (4096 : L) := exactOrder_nat (n := 4096) (by decide)
  rw [dual, one_div]
  exact (h.mul ord_x).inv

theorem ord_x₂ : ExactOrder (-1) (sign (dual x)) := ord_x₁.signed

theorem ord_diff₁₀ : ExactOrder (-1) (dual x - dbl x) := ord_x₁.sub ord_x₀.lower (by decide)

theorem ord_diff₂₀ : ExactOrder (-1) (sign (dual x) - dbl x) :=
  ord_x₂.sub ord_x₀.lower (by decide)

theorem ord_diff₂₁ : ExactOrder (-1) (sign (dual x) - dual x) :=
  ord_x₁.diff_sign (by exact ⟨-1, by decide⟩)

theorem shift_order (s : ℚ) : AtLeast 0 (shift s) := by
  refine AtLeast.add ?_ (AtLeast.powerSeries Lambert.g)
  rw [LaurentSeries.algebraMap_apply]
  by_cases h : s = 0
  · rw [h, map_zero]
    exact AtLeast.zero _
  exact (exactOrder_rat h).lower

end DoubleParameter

#print axioms ExactOrder.doubled
#print axioms ExactOrder.signed
#print axioms ExactOrder.diff_sign
#print axioms AtLeast.powerSeries
#print axioms AtLeast.sign
#print axioms AtLeast.dbl_zero
#print axioms exactOrder_nat
#print axioms AtLeast.div_nat
#print axioms DoubleParameter.ord_J
#print axioms DoubleParameter.ord_m
#print axioms DoubleParameter.ord_T
#print axioms DoubleParameter.ord_H
#print axioms DoubleParameter.ord_b₄
#print axioms DoubleParameter.ord_x
#print axioms DoubleParameter.ord_x₀
#print axioms DoubleParameter.ord_x₁
#print axioms DoubleParameter.ord_x₂
#print axioms DoubleParameter.ord_diff₁₀
#print axioms DoubleParameter.ord_diff₂₀
#print axioms DoubleParameter.ord_diff₂₁
#print axioms DoubleParameter.shift_order

end DyadicNine
end
