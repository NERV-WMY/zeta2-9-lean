module

public import DyadicNine.TraceTail
public import DyadicNine.DeltaIntegral
public import DyadicNine.CoordinateOrders
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Uniform lower bounds on the dyadic valuations of rational Laurent
coefficients. Hahn multiplication uses a finite sum at each exponent.
-/

@[expose] public noncomputable section
namespace DyadicNine.UnitDisc

open LevelTwo DeltaIntegral TraceTail
open DoubleParameter (ord_x)
local notation "L" => LaurentSeries ℚ

def Bound (t : ℤ) (f : L) : Prop := ∀ i : ℤ, V2 t (f.coeff i)

variable {s t : ℤ} {f g : L}

theorem Bound.zero (t : ℤ) : Bound t 0 := by
  intro i
  rw [HahnSeries.coeff_zero]
  exact OddDet.AtLeast.zero _ _

theorem Bound.mono (h : Bound t f) (hs : s ≤ t) : Bound s f :=
  fun i => (h i).mono hs

theorem Bound.add (h : Bound t f) (k : Bound t g) : Bound t (f+g) := by
  intro i
  rw [HahnSeries.coeff_add]
  exact OddDet.AtLeast.add Nat.prime_two (h i) (k i)

theorem Bound.neg (h : Bound t f) : Bound t (-f) := by
  intro i
  rw [HahnSeries.coeff_neg]
  intro hn
  rw [padicValRat.neg]
  exact h i (neg_ne_zero.mp hn)

theorem Bound.sub (h : Bound t f) (k : Bound t g) : Bound t (f-g) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem Bound.mul (h : Bound t f) (k : Bound s g) : Bound (t+s) (f*g) := by
  intro i
  rw [HahnSeries.coeff_mul]
  exact OddDet.AtLeast.sum Nat.prime_two fun j _ =>
    OddDet.AtLeast.mul Nat.prime_two (h j.1) (k j.2)

theorem Bound.mul_right (h : Bound t f) (k : Bound 0 g) : Bound t (f*g) :=
  (h.mul k).mono (by omega)

theorem Bound.mul_left (h : Bound 0 f) (k : Bound t g) : Bound t (f*g) :=
  (h.mul k).mono (by omega)

theorem Bound.integral (h : f ∈ laurent) : Bound 0 f := by
  intro i
  obtain ⟨z,hz⟩ := mem_laurent.mp h i
  rw [← hz]
  exact OddDet.AtLeast.intCast _ _

theorem Bound.power (h : f ∈ DeltaIntegral.power) : Bound 0 f :=
  Bound.integral (power_le h)

theorem Bound.rat {r : ℚ} (h : V2 t r) : Bound t (HahnSeries.C r) := by
  intro i
  rw [HahnSeries.C_apply, HahnSeries.coeff_single]
  split
  · exact h
  exact OddDet.AtLeast.zero _ _

theorem Bound.one : Bound 0 1 := Bound.integral laurent.one_mem

theorem Bound.two : Bound 1 2 := by
  have h : V2 1 2 := fun _ => vtwo.ge
  simpa only [map_ofNat] using Bound.rat h

theorem Bound.pow (h : Bound t f) (n : ℕ) : Bound (n*t) (f^n) := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_mul, pow_zero]; exact Bound.one
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul h

theorem Bound.pow_near (h : Bound t (f-1)) (ht : 0 ≤ t) (n : ℕ) :
    Bound t (f^n-1) := by
  have hf : Bound 0 f := by
    simpa only [sub_add_cancel] using (h.mono ht).add Bound.one
  induction n with
  | zero => rw [pow_zero, sub_self]; exact Bound.zero _
  | succ n ih =>
    rw [show f^(n+1)-1 = (f^n-1)*f+(f-1) by ring]
    exact (ih.mul_right hf).add h

theorem Bound.dyadic (h : Bound 1 (f-1)) (a : ℕ) :
    Bound (a+1) (f^(2^a)-1) := by
  induction a with
  | zero => simpa using h
  | succ a ih =>
    rw [show f^(2^(a+1))-1 = (f^(2^a)-1)*((f^(2^a)-1)+2) by rw [pow_succ, pow_mul]; ring]
    exact (ih.mul ((ih.mono (by omega : (1 : ℤ) ≤ a+1)).add Bound.two)).mono (by omega)

theorem B_near : Bound 1 (B-1) := by
  have hb : B = 2*dbl Ramanujan.P - Ramanujan.P := by
    rw [B, Ramanujan.P, dbl_coe, Duplication.b, PowerSeries.coe_sub, PowerSeries.coe_mul]
    rw [show ((2 : PowerSeries ℚ) : L) = 2 from map_ofNat (HahnSeries.ofPowerSeries ℤ ℚ) 2]
  have hi : dbl Ramanujan.P ∈ power :=
    expand_mem_power P_unit.mem (by decide : (0 : ℤ) < 2)
  rw [hb, show 2*dbl Ramanujan.P - Ramanujan.P - 1 =
    2 * (dbl Ramanujan.P - 1 + 12 * liftSeries (divisorSeries 1)) by rw [P_lift]; ring]
  exact Bound.two.mul_right (Bound.power (add_mem (sub_mem hi (one_mem _))
    (mul_mem (ofNat_mem _ 12) (divisor_mem 1))))

def D : L := 1+64*x

theorem D_head : D.coeff 0 = 1 := by
  have h64 : AtLeast 0 (64:L) := atLeast_iff.mpr
    (mem_power.mp (show (64:L) ∈ power from ofNat_mem _ _)).2
  rw [D, HahnSeries.coeff_add, (h64.mul ord_x.lower).coeff (by decide), add_zero,
    HahnSeries.coeff_one, ite_eq_left rfl]

theorem D_unit : UnitSeries D :=
  UnitSeries.of_one (add_mem (one_mem _) (mul_mem (ofNat_mem _ _) x_mem)) D_head

theorem D_near : Bound 1 (1-D) := by
  rw [D, show 1-(1+64*x) = 2*(-(32*x)) by ring]
  exact Bound.two.mul_right (Bound.power (neg_mem (mul_mem (ofNat_mem _ _) x_mem)))

#print axioms Bound.zero
#print axioms Bound.mono
#print axioms Bound.add
#print axioms Bound.neg
#print axioms Bound.sub
#print axioms Bound.mul
#print axioms Bound.mul_right
#print axioms Bound.mul_left
#print axioms Bound.integral
#print axioms Bound.power
#print axioms Bound.rat
#print axioms Bound.one
#print axioms Bound.two
#print axioms Bound.pow
#print axioms Bound.pow_near
#print axioms Bound.dyadic
#print axioms B_near
#print axioms D_head
#print axioms D_unit
#print axioms D_near

end DyadicNine.UnitDisc
end
