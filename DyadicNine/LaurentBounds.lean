module

public import DyadicNine.LaurentSign
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.NormNum

/-!
Integral order thresholds in the square-root Laurent parameter.
The lower bound is valid for zero too.
-/

@[expose] public noncomputable section
namespace DyadicNine

open HahnSeries LaurentSign
local notation "L" => LaurentSeries ℚ

def AtLeast (n : ℤ) (f : L) : Prop := (n : WithTop ℤ) ≤ f.orderTop
def ExactOrder (n : ℤ) (f : L) : Prop := f.orderTop = ↑n

variable {n m : ℤ} {f g : L}

theorem atLeast_iff : AtLeast n f ↔ ∀ i : ℤ, i < n → f.coeff i = 0 := by
  simp only [AtLeast, le_orderTop_iff_forall, WithTop.coe_lt_coe]

theorem AtLeast.coeff (h : AtLeast n f) {i : ℤ} (hi : i < n) : f.coeff i = 0 :=
  atLeast_iff.mp h i hi

theorem AtLeast.mono (h : AtLeast n f) (hm : m ≤ n) : AtLeast m f :=
  le_trans (WithTop.coe_le_coe.mpr hm) h

theorem AtLeast.zero (n : ℤ) : AtLeast n 0 := by simp [AtLeast]

theorem AtLeast.add (hf : AtLeast n f) (hg : AtLeast n g) : AtLeast n (f+g) :=
  le_trans (le_min hf hg) min_orderTop_le_orderTop_add

theorem AtLeast.sub (hf : AtLeast n f) (hg : AtLeast n g) : AtLeast n (f-g) :=
  le_trans (le_min hf hg) min_orderTop_le_orderTop_sub

theorem AtLeast.neg (hf : AtLeast n f) : AtLeast n (-f) := by
  rwa [AtLeast, orderTop_neg]

theorem AtLeast.mul (hf : AtLeast n f) (hg : AtLeast m g) : AtLeast (n+m) (f*g) := by
  rw [AtLeast, orderTop_mul, WithTop.coe_add]
  exact add_le_add hf hg

theorem AtLeast.half (hf : AtLeast n f) : AtLeast n (LaurentSign.half f) := by
  apply atLeast_iff.mpr
  intro i hi
  rw [coeff_half, hf.coeff hi, mul_zero]

theorem AtLeast.sum {ι : Type*} (s : Finset ι) (u : ι → L)
    (h : ∀ i ∈ s, AtLeast n (u i)) : AtLeast n (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact AtLeast.zero _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem AtLeast.prod {ι : Type*} (s : Finset ι) (u : ι → L) (b : ι → ℤ)
    (h : ∀ i ∈ s, AtLeast (b i) (u i)) : AtLeast (∑ i ∈ s, b i) (∏ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AtLeast]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem AtLeast.det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι L) (r c : ι → ℤ)
    (h : ∀ i j, AtLeast (r i + c j) (A i j)) :
    AtLeast ((∑ i, r i) + ∑ j, c j) A.det := by
  rw [Matrix.det_apply]
  apply AtLeast.sum
  intro σ _
  have hp := AtLeast.prod Finset.univ (fun i => A (σ i) i) (fun i => r (σ i) + c i)
    (fun i _ => h _ _)
  rw [Finset.sum_add_distrib, Equiv.sum_comp σ r] at hp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he | he
  · rw [he, one_smul]; exact hp
  · rw [he, Units.smul_def, Units.val_neg, Units.val_one, neg_one_smul]
    exact hp.neg

theorem exactOrder_iff : ExactOrder n f ↔ f ≠ 0 ∧ f.order = n := by
  by_cases h : f = 0
  · simp [h, ExactOrder]
  rw [ExactOrder, ← order_eq_orderTop_of_ne_zero h, WithTop.coe_eq_coe, and_iff_right h]

theorem ExactOrder.ne (h : ExactOrder n f) : f ≠ 0 := (exactOrder_iff.mp h).1

theorem ExactOrder.eq (h : ExactOrder n f) : f.order = n := (exactOrder_iff.mp h).2

theorem ExactOrder.lower (h : ExactOrder n f) : AtLeast n f := le_of_eq h.symm

theorem ExactOrder.upper (h : ExactOrder n f) (hb : AtLeast m f) : m ≤ n :=
  WithTop.coe_le_coe.mp (le_trans hb (le_of_eq h))

theorem ExactOrder.mul (hf : ExactOrder n f) (hg : ExactOrder m g) :
    ExactOrder (n+m) (f*g) := by
  rw [ExactOrder, orderTop_mul, WithTop.coe_add, show f.orderTop = _ from hf,
    show g.orderTop = _ from hg]

theorem ExactOrder.pow (hf : ExactOrder n f) (k : ℕ) : ExactOrder (k*n) (f^k) := by
  apply exactOrder_iff.mpr
  exact ⟨pow_ne_zero _ hf.ne, by rw [order_pow, hf.eq, nsmul_eq_mul]⟩

theorem ExactOrder.inv (hf : ExactOrder n f) : ExactOrder (-n) f⁻¹ := by
  have h := order_mul hf.ne (inv_ne_zero hf.ne)
  rw [mul_inv_cancel₀ hf.ne, order_one, hf.eq] at h
  exact exactOrder_iff.mpr ⟨inv_ne_zero hf.ne, by omega⟩

theorem ExactOrder.div (hf : ExactOrder n f) (hg : ExactOrder m g) :
    ExactOrder (n-m) (f/g) := by
  rw [div_eq_mul_inv, sub_eq_add_neg]
  exact hf.mul hg.inv

theorem ExactOrder.sub (hf : ExactOrder n f) (hg : AtLeast m g) (hl : n < m) :
    ExactOrder n (f-g) := by
  have he : f.orderTop = ↑n := hf
  exact (orderTop_sub (he ▸ (WithTop.coe_lt_coe.mpr hl).trans_le hg : f.orderTop < g.orderTop)).trans he

theorem exactOrder_of_coeff (hf : AtLeast n f) (hn : f.coeff n ≠ 0) : ExactOrder n f :=
  le_antisymm (orderTop_le_of_coeff_ne_zero hn) hf

theorem exactOrder_rat {a : ℚ} (ha : a ≠ 0) : ExactOrder 0 (HahnSeries.C a) :=
  exactOrder_iff.mpr ⟨(map_ne_zero_iff _ C_injective).mpr ha, order_C⟩

#print axioms atLeast_iff
#print axioms AtLeast.coeff
#print axioms AtLeast.mono
#print axioms AtLeast.zero
#print axioms AtLeast.add
#print axioms AtLeast.sub
#print axioms AtLeast.neg
#print axioms AtLeast.mul
#print axioms AtLeast.half
#print axioms AtLeast.sum
#print axioms AtLeast.prod
#print axioms AtLeast.det
#print axioms exactOrder_iff
#print axioms ExactOrder.ne
#print axioms ExactOrder.eq
#print axioms ExactOrder.lower
#print axioms ExactOrder.upper
#print axioms ExactOrder.mul
#print axioms ExactOrder.pow
#print axioms ExactOrder.inv
#print axioms ExactOrder.div
#print axioms ExactOrder.sub
#print axioms exactOrder_of_coeff
#print axioms exactOrder_rat

end DyadicNine
end
