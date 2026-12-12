module

public import DyadicNine.HassePairOffsets
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
At sources prime to p, the Lambert coefficient is integral. At multiples
of p the entire coefficient can be used after multiplication by p^9.
The zero-source term can survive removal only on an ordinary carrier.
-/

@[expose] public noncomputable section
namespace DyadicNine.HassePair

open OddRanges (eulerWeight)
open OddRound (threshold H)
open OddGrade (width)

variable {x y : ℚ} {d p k i n m : ℕ} {s : Bool}

theorem nonnegative (h : OddDet.AtLeast p 0 x) : 0 ≤ padicValRat p x := by
  by_cases hx : x = 0
  · simp [hx]
  exact h hx

theorem local_mul (hp : p.Prime) (hx : 0 ≤ padicValRat p x) (hy : 0 ≤ padicValRat p y) :
    0 ≤ padicValRat p (x * y) :=
  nonnegative (OddDet.AtLeast.mul hp (.integral hx) (.integral hy))

theorem local_pow (hp : p.Prime) (n : ℕ) : 0 ≤ padicValRat p ((p : ℚ)^n) := by
  let : Fact p.Prime := ⟨hp⟩
  rw [padicValRat.pow, padicValRat.self hp.one_lt, mul_one]
  exact Int.natCast_nonneg _

theorem scaled_local (hp : p.Prime) (h : OddDet.AtLeast p (-(n : ℤ)) x) :
    0 ≤ padicValRat p ((p : ℚ)^n * x) := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases hx : x = 0
  · simp [hx]
  rw [padicValRat.mul (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)) hx,
    padicValRat.pow, padicValRat.self hp.one_lt, mul_one]
  have := h hx
  omega

theorem lambert_local (hp : p.Prime) (h : ¬ p ∣ m) (x : ℚ) :
    0 ≤ padicValRat p (lambert x m) := by
  let : Fact p.Prime := ⟨hp⟩
  have h0 : m ≠ 0 := fun hm => h (hm ▸ dvd_zero _)
  rw [lambert, ite_eq_right h0, Lambert.coeff_g]
  apply nonnegative
  apply OddDet.AtLeast.sum hp
  intro r hr
  have he : ¬ p ∣ r := fun hpr => h (hpr.trans (Nat.dvd_of_mem_divisors hr))
  split
  · intro _
    rw [padicValRat.inv, padicValRat.pow, padicValRat.of_nat,
      multiplicity_eq_zero_of_not_dvd he, Nat.cast_zero, mul_zero, neg_zero]
  exact OddDet.AtLeast.zero _ _

theorem lambert_scaled (hp : p.Prime) (ht : threshold d < p^2)
    (hm : m ≤ threshold d) (hm0 : 0 < m) (x : ℚ) :
    0 ≤ padicValRat p ((p : ℚ)^9 * lambert x m) := by
  rw [lambert, ite_eq_right hm0.ne']
  apply scaled_local hp
  have := Nat.log_lt_of_lt_pow' (by decide : 2 ≠ 0) ht
  exact (OddRanges.lambert_order hp hm).mono (by omega)

def cost (d p : ℕ) (x : ℚ) (s : Bool) (k : ℕ) : ℕ :=
  if s = false ∧ H d 0 ≤ k ∧ k < OddRound.l₀ d then x.den.factorization p else 0

def scalar (d p : ℕ) (x : ℚ) (s : Bool) (k n m : ℕ) : ℚ :=
  (p : ℚ)^cost d p x s k * (eulerWeight s m ^ n * lambert x m)

theorem scalar_unit (hp : p.Prime) (ho : p ≠ 2) (h : ¬ p ∣ m)
    (d : ℕ) (x : ℚ) (s : Bool) (k n : ℕ) :
    0 ≤ padicValRat p (scalar d p x s k n m) :=
  local_mul hp (local_pow hp _) (local_mul hp (nonnegative (OddRanges.euler_integral hp ho s m n))
    (lambert_local hp h x))

theorem scalar_zero (hp : p.Prime) (hk : k < width d s) (hi : i < cutoff s k)
    (hm : source s k i = 0) (hu : H d n ≤ i) (x : ℚ) :
    0 ≤ padicValRat p (scalar d p x s k n (source s k i)) := by
  have hs : s = false := by
    cases s
    · rfl
    have := source_odd hi rfl
    omega
  subst s
  have hik : i = k := by
    have := source_shift hi
    rw [hm] at this
    simpa [OddGrade.shift] using this.symm
  subst i
  rw [hm, scalar, lambert, ite_eq_left rfl]
  cases n with
  | zero =>
    rw [pow_zero, one_mul, cost, ite_eq_left ⟨rfl, hu, hk⟩]
    exact scaled_local hp (OddRanges.den_order hp x)
  | succ n => simp [eulerWeight]

def peeled (d p : ℕ) (x : ℚ) (s : Bool) (k n m : ℕ) : ℚ :=
  (p : ℚ)^cost d p x s k * (eulerWeight s m ^ n * ((p : ℚ)^9 * lambert x (p*m)))

theorem peeled_local (hp : p.Prime) (ho : p ≠ 2) (ht : threshold d < p^2)
    (hm : p*m ≤ threshold d) (hm0 : 0 < p*m) (x : ℚ) (s : Bool) (k n : ℕ) :
    0 ≤ padicValRat p (peeled d p x s k n m) :=
  local_mul hp (local_pow hp _) (local_mul hp (nonnegative (OddRanges.euler_integral hp ho s m n))
    (lambert_scaled hp ht hm hm0 x))

theorem peel (d p : ℕ) (x : ℚ) (s : Bool) (k n m : ℕ) :
    (p : ℚ)^9 * scalar d p x s k n (p*m) = peeled d p x s k n m * (p : ℚ)^n := by
  have he : eulerWeight s (p*m) = (p : ℚ) * eulerWeight s m := by
    cases s <;> simp [eulerWeight, mul_div_assoc]
  rw [scalar, peeled, he, mul_pow]
  ring

theorem admissible (hp : Odd p) (hk : k < width d s) (hi : i < cutoff s k)
    (hm : source s k i = p*m) (hm0 : 0 < p*m) (hu : H d n ≤ i) {g : ℕ} (hg : n ≤ g) :
    OddGrade.Admissible d p g ⟨s, k, n, i, m⟩ := by
  have he := source_shift hi
  rw [hm] at he
  refine ⟨hk, ?_, Nat.pos_of_mul_pos_left hm0, ?_, hg, hu⟩
  · simpa only [OddGrade.shift, one_mul] using he
  · intro hs
    have ho := source_odd hi hs
    have hp' : p % 2 = 1 := by obtain ⟨r, hr⟩ := hp; omega
    simpa only [hm, Nat.mul_mod p m 2, hp', one_mul, Nat.mod_mod] using ho

#print axioms nonnegative
#print axioms local_mul
#print axioms local_pow
#print axioms scaled_local
#print axioms lambert_local
#print axioms lambert_scaled
#print axioms scalar_unit
#print axioms scalar_zero
#print axioms peeled_local
#print axioms peel
#print axioms admissible

end DyadicNine.HassePair
end

