module

public import DyadicNine.OddDetRows
public import DyadicNine.LambertSeries
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Support of the outer odd-prime ranges

The Lambert index is bounded by the offset interval on each cusp.
One may either use these individual coefficients or an entrywise
common denominator. The small-prime estimate is uniform in the prime
and eventually in the fixed rational parameter.
-/

@[expose] public noncomputable section

namespace DyadicNine.OddRanges

open Finset Filter Real DyadicNine.OddRound DyadicNine.OddDet

variable {d p m k : ℕ} {c x : ℚ} {s : Bool} {r : ℕ → ℕ}

def commonDen (d : ℕ) (c : ℚ) := c.den * (Nat.lcmUpto (threshold d)) ^ 9

def exponent (d p : ℕ) (c : ℚ) :=
  c.den.factorization p + 9 * Nat.log p (threshold d)

def Cleared (d : ℕ) (c x : ℚ) : Prop := ∃ b : ℕ, x.den ∣ 2 ^ b * commonDen d c

def EntryBound (d p : ℕ) (c x : ℚ) : Prop :=
  AtLeast p (-(exponent d p c : ℤ)) x

def DetBound (d p : ℕ) (c x : ℚ) : Prop :=
  AtLeast p (-(((12 * d + 36) * exponent d p c : ℕ) : ℤ)) x

theorem den_order (hp : p.Prime) (x : ℚ) :
    AtLeast p (-(x.den.factorization p : ℤ)) x := by
  intro _
  rw [padicValRat_def, Nat.factorization_def _ hp]
  omega

theorem commonDen_ne (d : ℕ) (c : ℚ) : commonDen d c ≠ 0 :=
  mul_ne_zero c.den_ne_zero (pow_ne_zero _ (Nat.lcmUpto_ne_zero _))

theorem commonDen_factorization (hp : p.Prime) (d : ℕ) (c : ℚ) :
    (commonDen d c).factorization p = exponent d p c := by
  rw [commonDen, Nat.factorization_mul c.den_ne_zero
    (pow_ne_zero _ (Nat.lcmUpto_ne_zero _)), Finsupp.add_apply, Nat.factorization_pow,
    Finsupp.smul_apply, smul_eq_mul, Nat.factorization_lcmUpto _ hp]
  rfl

theorem two_factorization (hp : p.Prime) (ho : p ≠ 2) :
    (2 : ℕ).factorization p = 0 :=
  Nat.factorization_eq_zero_of_not_dvd fun h => ho ((Nat.prime_dvd_prime_iff_eq hp
    Nat.prime_two).mp h)

theorem cleared_order (hp : p.Prime) (ho : p ≠ 2) {D : ℕ} (hD : D ≠ 0)
    (h : ∃ b : ℕ, x.den ∣ 2 ^ b * D) :
    AtLeast p (-(D.factorization p : ℤ)) x := by
  obtain ⟨b, hb⟩ := h
  have ht : (2 : ℕ) ^ b ≠ 0 := pow_ne_zero _ (by decide)
  have he := (Nat.factorization_le_iff_dvd x.den_ne_zero
    (mul_ne_zero ht hD)).mpr hb p
  rw [Nat.factorization_mul ht hD, Finsupp.add_apply, Nat.factorization_pow,
    Finsupp.smul_apply, two_factorization hp ho, smul_zero, zero_add] at he
  exact (den_order hp x).mono (by omega)

theorem Cleared.entry (h : Cleared d c x) (hp : p.Prime) (ho : p ≠ 2) :
    EntryBound d p c x := by
  unfold EntryBound
  rw [← commonDen_factorization hp]
  exact cleared_order hp ho (commonDen_ne d c) h

theorem dyadic_integral (hp : p.Prime) (ho : p ≠ 2)
    (h : ∃ b : ℕ, x.den ∣ 2 ^ b) : AtLeast p 0 x := by
  simpa using cleared_order (x := x) hp ho (D := 1) one_ne_zero (by simpa using h)

theorem integral_entry (d : ℕ) (c : ℚ) (h : AtLeast p 0 x) : EntryBound d p c x :=
  h.mono (by omega)

/-- The ordinary coefficient uses shift m and the odd coefficient uses
shift (m+1)/2 with m odd. The second upper endpoint is 2*l₁-3. -/
theorem support_le (hk : k < OddGrade.width d s)
    (ho : s = true → m % 2 = 1) (hi : OddGrade.shift 1 s m ≤ k) :
    m ≤ threshold d := by
  unfold threshold
  cases s with
  | false =>
    simp only [OddGrade.width, OddGrade.shift, Bool.false_eq_true, ite_false, one_mul] at hk hi
    omega
  | true =>
    have hm := ho rfl
    simp only [OddGrade.width, OddGrade.shift, ite_true, one_mul] at hk hi
    omega

theorem lambert_order (hp : p.Prime) (hm : m ≤ threshold d) :
    AtLeast p (-(9 * (Nat.log p (threshold d) : ℤ))) (Lambert.g.coeff m) := by
  let : Fact p.Prime := ⟨hp⟩
  rw [Lambert.coeff_g]
  apply AtLeast.sum hp
  intro n hn
  by_cases h : Odd n
  · rw [ite_eq_left h]
    have he := (multiplicity_le_nat_log (p := p) n).trans
      (Nat.log_mono_right ((Nat.divisor_le hn).trans hm))
    intro _
    rw [padicValRat.inv, padicValRat.pow, padicValRat.of_nat]
    norm_num
    omega
  rw [ite_eq_right h]
  exact AtLeast.zero _ _

def eulerWeight (s : Bool) (m : ℕ) : ℚ := if s then (m : ℚ) / 2 else m

theorem euler_integral (hp : p.Prime) (ho : p ≠ 2) (s : Bool) (m n : ℕ) :
    AtLeast p 0 (eulerWeight s m ^ n) := by
  let : Fact p.Prime := ⟨hp⟩
  have hw : 0 ≤ padicValRat p (eulerWeight s m) := by
    cases s with
    | false => exact zero_le_padicValRat_of_nat m
    | true =>
      have ht : padicValRat p 2 = 0 := by
        have he := two_factorization hp ho
        rw [Nat.factorization_def _ hp] at he
        simpa only [Nat.cast_ofNat, he, Nat.cast_zero] using
          (padicValRat.of_nat (p := p) (n := 2))
      by_cases hm : m = 0
      · simp [eulerWeight, hm]
      change 0 ≤ padicValRat p ((m : ℚ) / 2)
      rw [padicValRat.div (Nat.cast_ne_zero.mpr hm) (by norm_num), ht, sub_zero]
      exact zero_le_padicValRat_of_nat m
  apply AtLeast.integral
  rw [padicValRat.pow]
  exact mul_nonneg (Int.natCast_nonneg _) hw

def coefficient (Q : ℕ → ℕ → ℚ) (s : Bool) (k m : ℕ) :=
  ∑ n ∈ range 9, Q n (k - OddGrade.shift 1 s m) * eulerWeight s m ^ n

def shifted (c u v : ℚ) (Q : ℕ → ℕ → ℚ) (s : Bool) (k : ℕ) (S : Finset ℕ) :=
  u + v * c + ∑ m ∈ S, coefficient Q s k m * Lambert.g.coeff m

theorem shifted_entry (hp : p.Prime) (ho : p ≠ 2) (hk : k < OddGrade.width d s)
    {u v : ℚ} (hu : AtLeast p 0 u) (hv : AtLeast p 0 v) (Q : ℕ → ℕ → ℚ)
    (hQ : ∀ n < 9, ∀ i ≤ k, AtLeast p 0 (Q n i)) (S : Finset ℕ)
    (hS : ∀ m ∈ S, (s = true → m % 2 = 1) ∧ OddGrade.shift 1 s m ≤ k) :
    EntryBound d p c (shifted c u v Q s k S) := by
  unfold EntryBound exponent shifted
  apply AtLeast.add hp
  · exact AtLeast.add hp (hu.mono (by omega))
      ((AtLeast.mul hp hv (den_order hp c)).mono (by omega))
  apply AtLeast.sum hp
  intro m hm
  have ha : AtLeast p 0 (coefficient Q s k m) := by
    apply AtLeast.sum hp
    intro n hn
    exact (AtLeast.mul hp (hQ n (mem_range.mp hn) _ (Nat.sub_le _ _))
      (euler_integral hp ho s m n)).mono (by omega)
  have hl := lambert_order hp (support_le hk (hS m hm).1 (hS m hm).2)
  exact (AtLeast.mul hp ha hl).mono (by omega)

theorem det_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hp : p.Prime) (A : Matrix ι ι ℚ) (hsize : Fintype.card ι ≤ 12 * d + 36)
    (ha : ∀ i j, EntryBound d p c (A i j)) : DetBound d p c A.det := by
  have h := AtLeast.det hp A (fun _ => -(exponent d p c : ℤ)) ha
  rw [sum_const, card_univ, nsmul_eq_mul, mul_neg] at h
  apply h.mono
  have he := Nat.mul_le_mul_right (exponent d p c) hsize
  rw [← Nat.cast_mul]
  exact neg_le_neg (Int.ofNat_le.mpr he)

theorem det_of_cleared {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hp : p.Prime) (ho : p ≠ 2) (A : Matrix ι ι ℚ) (hsize : Fintype.card ι ≤ 12 * d + 36)
    (ha : ∀ i j, Cleared d c (A i j)) : DetBound d p c A.det :=
  det_bound hp A hsize fun i j => (ha i j).entry hp ho

theorem DetBound.loss (h : DetBound d p c x) :
    -(padicValRat p x : ℝ) ≤ (12 * (d : ℝ) + 36) * exponent d p c := by
  by_cases hx : x = 0
  · rw [hx, padicValRat.zero, Int.cast_zero, neg_zero]
    positivity
  have he : -padicValRat p x ≤ (((12 * d + 36) * exponent d p c : ℕ) : ℤ) := by
    have := h hx
    omega
  exact_mod_cast he

theorem fixed_power_le (hc : c.den ^ 2 ≤ d) (p : ℕ) :
    p ^ (c.den.factorization p) ≤ 5 * d := by
  have h := Nat.le_of_dvd c.den_pos (Nat.ordProj_dvd c.den p)
  have hh := Nat.le_self_pow (show 2 ≠ 0 by decide) c.den
  omega

theorem threshold_power_le (hd : 39 ≤ d) (p : ℕ) :
    p ^ Nat.log p (threshold d) ≤ 5 * d := by
  have ht : threshold d ≠ 0 := by
    unfold threshold l₀ l₁ window
    omega
  exact (Nat.pow_log_le_self p ht).trans (threshold_le hd)

theorem log_le_of_power (hp : p.Prime) {n : ℕ} (h : p ^ n ≤ 5 * d) :
    (n : ℝ) * log p ≤ log (5 * (d : ℝ)) := by
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast h)

theorem exponent_log_le (hp : p.Prime) (hd : 39 ≤ d) (hc : c.den ^ 2 ≤ d) :
    (exponent d p c : ℝ) * log p ≤ 10 * log (5 * (d : ℝ)) := by
  have h₁ := log_le_of_power hp (fixed_power_le hc p)
  have h₂ := log_le_of_power hp (threshold_power_le hd p)
  unfold exponent
  push_cast
  linarith only [h₁, h₂]

theorem small (hp : p.Prime) (hd : 39 ≤ d) (hc : c.den ^ 2 ≤ d) (h : DetBound d p c x) :
    -(padicValRat p x : ℝ) * log p ≤ 130 * (d : ℝ) * log (5 * (d : ℝ)) := by
  have hd' : (39 : ℝ) ≤ d := by exact_mod_cast hd
  have hl : 0 ≤ log (5 * (d : ℝ)) :=
    Real.log_nonneg (by linarith only [hd'])
  calc
    _ ≤ ((12 * (d : ℝ) + 36) * exponent d p c) * log p :=
      mul_le_mul_of_nonneg_right h.loss (log_natCast_nonneg p)
    _ ≤ (12 * (d : ℝ) + 36) * (10 * log (5 * (d : ℝ))) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (exponent_log_le hp hd hc) (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith only [hd']) hl

theorem large (hc : c.den ^ 2 ≤ d) (hs : 5 * d < p ^ 2) (ht : threshold d < p)
    (h : DetBound d p c x) : -(padicValRat p x : ℝ) ≤ 0 := by
  have hnd : ¬p ∣ c.den := by
    intro div
    have he := Nat.pow_le_pow_left (Nat.le_of_dvd c.den_pos div) 2
    omega
  have he : exponent d p c = 0 := by
    rw [exponent, Nat.factorization_eq_zero_of_not_dvd hnd, Nat.log_of_lt ht]
  simpa only [he, Nat.cast_zero, mul_zero] using h.loss

def Regular (d p : ℕ) (c x : ℚ) (r : ℕ → ℕ) : Prop :=
  5 ≤ p → 5 * d < p ^ 2 → p ≤ threshold d →
    -(padicValRat p x : ℝ) - OddSum.denLoss c d p ≤ F4 d p r

theorem lossBound (hp : p.Prime) (ho : p ≠ 2) (hd : 39 ≤ d) (hc : c.den ^ 2 ≤ d)
    (hr : Retained d r) (h : DetBound d p c x) (hm : Regular d p c x r) :
    OddSum.LossBound 130 d p (-(padicValRat p x : ℝ)) := by
  have ht := threshold_le hd
  refine ⟨fun _ => small hp hd hc h, ?_, fun hb =>
    large hc (hb.trans_le (Nat.le_self_pow (by decide) p)) (ht.trans_lt hb) h⟩
  intro hs _
  by_cases hb : threshold d < p
  · exact (large hc hs hb h).trans (add_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (OddProfile.Ψ_nonneg (by positivity))) (by norm_num))
  have hp5 : 5 ≤ p := by
    by_contra! hlt
    have he := Nat.pow_le_pow_left (show p ≤ 4 by omega) 2
    omega
  have he := hm hp5 hs (le_of_not_gt hb)
  rw [OddSum.denLoss_zero hc hs, sub_zero] at he
  exact middle_of_F4 (by omega) (hp.odd_of_ne_two ho) hr he

theorem frequently_oddCost_le (D : ℕ → ℚ) (c : ℚ) (r : ℕ → ℕ → ℕ)
    (h : ∀ᶠ d in atTop, Retained d (r d) ∧ ∀ p ∈ oddPrimes (D d),
      DetBound d p c (D d) ∧ Regular d p c (D d) (r d)) :
    ∃ᶠ (d : ℕ) in atTop, oddCost (D d) ≤ 60.38 * (d : ℝ) ^ 2 := by
  refine OddSum.frequently_oddCost_le D ⟨130, by norm_num, ?_⟩
  filter_upwards [h, eventually_ge_atTop 39, eventually_ge_atTop (c.den ^ 2)] with d he hd hc
  intro p hp
  obtain ⟨hpp, hpo⟩ := odd_prime hp
  exact lossBound hpp hpo hd hc he.1 (he.2 p hp).1 (he.2 p hp).2

/-- The shifted formula is only needed for nonintegral entries that do
not already have a common denominator certificate. -/
def Supported (d p : ℕ) (c x : ℚ) : Prop :=
  Cleared d c x ∨ AtLeast p 0 x ∨
  ∃ (s : Bool) (k : ℕ) (u v : ℚ) (Q : ℕ → ℕ → ℚ) (S : Finset ℕ),
    k < OddGrade.width d s ∧ AtLeast p 0 u ∧ AtLeast p 0 v ∧
    (∀ n < 9, ∀ i ≤ k, AtLeast p 0 (Q n i)) ∧
    (∀ m ∈ S, (s = true → m % 2 = 1) ∧ OddGrade.shift 1 s m ≤ k) ∧
    x = shifted c u v Q s k S

theorem Supported.entry (h : Supported d p c x) (hp : p.Prime) (ho : p ≠ 2) :
    EntryBound d p c x := by
  rcases h with h | h | ⟨s, k, u, v, Q, S, hk, hu, hv, hQ, hS, rfl⟩
  · exact h.entry hp ho
  · exact integral_entry d c h
  exact shifted_entry hp ho hk hu hv Q hQ S hS

open Polynomial

def GradedRows (F : Type*) [Field F] [Algebra ℚ F] [Algebra ℚ[X] F]
    [IsFractionRing ℚ[X] F] [IsScalarTower ℚ ℚ[X] F]
    {J E : Type*} [Fintype J] [Fintype E] [DecidableEq J] [DecidableEq E]
    (d p : ℕ) (c : ℚ) (r : ℕ → ℕ) (A : Matrix (J ⊕ E) (J ⊕ E) ℚ) : Prop :=
  ∃ (R : Rows J E) (f : ℕ → (J → ℚ) →ₗ[ℚ] F) (g h : ℚ[X]) (a : ℕ → F),
    R.Valid d p r ∧ R.Prepared A d p c ∧ R.Factors f ∧
    IsCoprime g h ∧ h ≠ 0 ∧ g.natDegree ≤ h.natDegree + 1 ∧ h.natDegree = p / 12 ∧
    (∀ i < 9, a i ≠ 0) ∧
    ∀ v, ∃ P : ℚ[X][X], Pole.Bounded P 8 (d + 8) ∧
      ∀ i < 9, f i v = a i * Pole.jet F g h P i

variable (F : Type*) [Field F] [Algebra ℚ F] [Algebra ℚ[X] F]
  [IsFractionRing ℚ[X] F] [IsScalarTower ℚ ℚ[X] F]

theorem regular_of_rows {J E : Type*} [Fintype J] [Fintype E] [DecidableEq J] [DecidableEq E]
    {A : Matrix (J ⊕ E) (J ⊕ E) ℚ} (hA : A.det ≠ 0)
    (hp : p.Prime) (hd : 39 ≤ d)
    (h : 5 ≤ p → threshold d < p ^ 2 → p ≤ threshold d → GradedRows F d p c r A) :
    Regular d p c A.det r := by
  intro h₅ hs ht
  obtain ⟨R, f, g, h, a, hv, he, hf, hc, hh, hg, hdeg, ha, hrow⟩ :=
    h h₅ ((threshold_le hd).trans_lt hs) ht
  exact R.adjusted_le_of_jets hp hv he hA hf hc hh hg hdeg a ha hrow

/-- The input now consists of original matrix entries and the individual
row and jet data only on the range where the signed bound is used. -/
theorem frequently_of_matrices {J E : ℕ → Type*}
    [∀ d, Fintype (J d)] [∀ d, Fintype (E d)] [∀ d, DecidableEq (J d)] [∀ d, DecidableEq (E d)]
    (A : (d : ℕ) → Matrix (J d ⊕ E d) (J d ⊕ E d) ℚ) (c : ℚ) (r : ℕ → ℕ → ℕ)
    (h : ∀ᶠ d in atTop,
      Fintype.card (J d) = 9 * d ∧ Fintype.card (E d) = 3 * (d + 12) ∧
      (A d).det ≠ 0 ∧ Retained d (r d) ∧ ∀ p ∈ oddPrimes (A d).det,
        (∀ i j, Supported d p c (A d i j)) ∧
        (5 ≤ p → threshold d < p ^ 2 → p ≤ threshold d → GradedRows F d p c (r d) (A d))) :
    ∃ᶠ (d : ℕ) in atTop, oddCost (A d).det ≤ 60.38 * (d : ℝ) ^ 2 := by
  apply frequently_oddCost_le (fun d => (A d).det) c r
  filter_upwards [h, eventually_ge_atTop 39] with d hd h₃₉
  obtain ⟨hj, he, ha, hr, hu⟩ := hd
  refine ⟨hr, ?_⟩
  intro p hp
  obtain ⟨hpp, hpo⟩ := odd_prime hp
  obtain ⟨hs, hg⟩ := hu p hp
  have hsize : Fintype.card (J d ⊕ E d) ≤ 12 * d + 36 := by
    rw [Fintype.card_sum, hj, he]
    omega
  exact ⟨det_bound hpp (A d) hsize (fun i j => (hs i j).entry hpp hpo),
    regular_of_rows F ha hpp h₃₉ hg⟩

#print axioms den_order
#print axioms commonDen_ne
#print axioms commonDen_factorization
#print axioms two_factorization
#print axioms cleared_order
#print axioms Cleared.entry
#print axioms dyadic_integral
#print axioms integral_entry
#print axioms support_le
#print axioms lambert_order
#print axioms euler_integral
#print axioms shifted_entry
#print axioms det_bound
#print axioms det_of_cleared
#print axioms DetBound.loss
#print axioms fixed_power_le
#print axioms threshold_power_le
#print axioms log_le_of_power
#print axioms exponent_log_le
#print axioms small
#print axioms large
#print axioms lossBound
#print axioms frequently_oddCost_le
#print axioms Supported.entry
#print axioms regular_of_rows
#print axioms frequently_of_matrices

end DyadicNine.OddRanges
