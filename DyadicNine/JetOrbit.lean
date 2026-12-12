module

public import DyadicNine.Cyclicity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
The first nine transforms of the unit vector, in raw polynomial
coordinates. A step has a single raising term with coefficient 8-i.
-/

@[expose] public noncomputable section
namespace DyadicNine.JetConnection

open Polynomial Differential

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

def unitJet (K : Type*) [Field K] : degreeLT K 9 :=
  ⟨1, by rw [mem_degreeLT, degree_one]; norm_num⟩

def seed (K E : Type*) [Field K] [Field E] : E × degreeLT K 9 := (0, unitJet K)

theorem unitJet_ne : unitJet K ≠ 0 := fun h => one_ne_zero (congrArg Subtype.val h : (1:K[X]) = 0)

variable [Differential K] (a c : K)

theorem coeff_act_above (p : K[X]) {i : ℕ} (hi : p.natDegree ≤ i) :
    (act a c p).coeff (i+1) = (8-i : K) * p.coeff i := by
  rw [show act a c p = mapCoeffs p + C c * derivative p +
      C a * (X * derivative p) + X * (C 8 * p - X * derivative p) by unfold act; ring]
  have he := coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hi)
  have hd : (derivative p).natDegree ≤ i := (natDegree_derivative_le p).trans
    ((Nat.sub_le _ 1).trans hi)
  rw [coeff_add, coeff_add, coeff_add, coeff_mapCoeffs, he, map_zero,
    coeff_C_mul, coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hd),
    coeff_C_mul, Darboux.coeff_euler, he, coeff_X_mul, coeff_sub, coeff_C_mul,
    Darboux.coeff_euler]
  ring

theorem natDegree_act_succ (p : K[X]) {n : ℕ} (hn : p.natDegree ≤ n) :
    (act a c p).natDegree ≤ n+1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  rintro (_ | i) hi
  · omega
  have h : p.natDegree < i := by omega
  rw [coeff_act_above a c p h.le, coeff_eq_zero_of_natDegree_lt h, mul_zero]

def transform (n : ℕ) : degreeLT K 9 := (onJets a c)^[n] (unitJet K)

theorem transform_zero : transform a c 0 = unitJet K := rfl

theorem transform_succ (n : ℕ) :
    transform a c (n+1) = onJets a c (transform a c n) :=
  Function.iterate_succ_apply' _ _ _

theorem transform_degree (n : ℕ) : (transform a c n).val.natDegree ≤ n := by
  induction n with
  | zero => exact natDegree_one.le
  | succ n ih =>
    rw [transform_succ]
    exact natDegree_act_succ a c _ ih

theorem transform_coeff (n : ℕ) (hn : n ≤ 8) :
    (transform a c n).val.coeff n = ((8 : ℕ).descFactorial n : K) := by
  induction n with
  | zero => change (1:K[X]).coeff 0 = _; simp
  | succ n ih =>
    rw [transform_succ]
    change (act a c (transform a c n).val).coeff (n+1) = _
    rw [coeff_act_above a c _ (transform_degree a c n), ih (by omega),
      Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega : n ≤ 8), Nat.cast_ofNat]

theorem top_zero (n : ℕ) (hn : n < 8) :
    topCoeff K (transform a c n) = 0 := by
  rw [topCoeff_apply]
  exact coeff_eq_zero_of_natDegree_lt ((transform_degree a c n).trans_lt hn)

variable [Differential E] (g : E)

theorem seed_orbit (n : ℕ) (hn : n ≤ 8) :
    (Cyclicity.connection a c g)^[n] (seed K E) = (0, transform a c n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih (by omega), Cyclicity.connection, transform_succ]
    simp only [top_zero a c n (by omega : n < 8), map_zero, zero_smul, add_zero]

theorem ninth_fst :
    ((Cyclicity.connection a c g)^[9] (seed K E)).1 = (Nat.factorial 8 : K) • g := by
  rw [Function.iterate_succ_apply' _ 8, seed_orbit a c g 8 le_rfl]
  change (0 : E)′ + topCoeff K (transform a c 8) • g = _
  rw [map_zero, zero_add, topCoeff_apply, transform_coeff _ _ 8 le_rfl,
    Nat.descFactorial_self]

#print axioms unitJet_ne
#print axioms coeff_act_above
#print axioms natDegree_act_succ
#print axioms transform_zero
#print axioms transform_succ
#print axioms transform_degree
#print axioms transform_coeff
#print axioms top_zero
#print axioms seed_orbit
#print axioms ninth_fst

end DyadicNine.JetConnection
end
