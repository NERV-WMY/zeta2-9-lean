module

public import DyadicNine.LaurentEuler
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Tactic.NormNum

/-!
Coefficient subrings and finite coefficient bounds on rational Laurent series.
Integral power series are represented by the image of the series over ℤ.
-/

@[expose] public noncomputable section
namespace DyadicNine.DeltaIntegral

open HahnSeries LaurentEuler
open scoped PowerSeries

local notation "L" => LaurentSeries ℚ

def coeffs (A : Subring ℚ) : Subring L where
  carrier := {f | ∀ n : ℤ, f.coeff n ∈ A}
  one_mem' := by
    intro n
    rw [coeff_one]
    split
    · exact A.one_mem
    · exact A.zero_mem
  zero_mem' := by
    intro n
    rw [coeff_zero]
    exact A.zero_mem
  add_mem' := by
    intro f g hf hg n
    rw [coeff_add]
    exact A.add_mem (hf n) (hg n)
  neg_mem' := by
    intro f hf n
    rw [coeff_neg]
    exact A.neg_mem (hf n)
  mul_mem' := by
    intro f g hf hg n
    rw [coeff_mul]
    exact A.sum_mem fun i _ => A.mul_mem (hf i.1) (hg i.2)

def laurent : Subring L := coeffs ⊥

theorem mem_coeffs {A : Subring ℚ} {f : L} : f ∈ coeffs A ↔ ∀ n : ℤ, f.coeff n ∈ A := Iff.rfl

theorem mem_laurent {f : L} :
    f ∈ laurent ↔ ∀ n : ℤ, ∃ z : ℤ, (z : ℚ) = f.coeff n := Iff.rfl

theorem laurent_le (A : Subring ℚ) : laurent ≤ coeffs A := by
  intro f hf n
  obtain ⟨z, hz⟩ := mem_laurent.mp hf n
  exact hz ▸ intCast_mem A z

theorem theta_mem {A : Subring ℚ} {f : L} (hf : f ∈ coeffs A) : theta f ∈ coeffs A := by
  intro n
  rw [coeff_theta]
  exact A.mul_mem (intCast_mem A n) (mem_coeffs.mp hf n)

theorem expand_mem {A : Subring ℚ} {f : L} (hf : f ∈ coeffs A)
    {d : ℤ} (hd : 0 < d) : expand hd f ∈ coeffs A := by
  intro n
  by_cases h : d ∣ n
  · obtain ⟨m, rfl⟩ := h
    rw [coeff_expand]
    exact mem_coeffs.mp hf m
  rw [coeff_expand_of_not_dvd _ _ h]
  exact A.zero_mem

def q : L := single 1 1

theorem q_ne : q ≠ 0 := single_ne_zero one_ne_zero

theorem q_eq_X : q = ((PowerSeries.X : ℚ⟦X⟧) : L) := PowerSeries.coe_X.symm

theorem q_zpow (a : ℤ) : q ^ a = single a 1 := by
  have h (n : ℕ) : q ^ n = single (n : ℤ) 1 := by
    rw [q, single_pow, one_pow, nsmul_eq_mul, mul_one]
  cases a with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, h]
  | negSucc n => rw [zpow_negSucc, h, inv_single, inv_one, Int.negSucc_eq, Nat.cast_succ]

theorem coeff_q_zpow_mul (a : ℤ) (f : L) (n : ℤ) :
    (q ^ a * f).coeff n = f.coeff (n - a) := by
  rw [q_zpow, coeff_single_mul, one_mul]

theorem coeff_div_q (f : L) (n : ℤ) : (f / q).coeff n = f.coeff (n + 1) := by
  rw [div_eq_mul_inv, q, inv_single, inv_one, coeff_mul_single, sub_neg_eq_add, mul_one]

theorem q_zpow_mem (a : ℤ) : q ^ a ∈ laurent := by
  intro n
  rw [q_zpow, coeff_single]
  split
  · exact (⊥ : Subring ℚ).one_mem
  · exact (⊥ : Subring ℚ).zero_mem

theorem q_mem : q ∈ laurent := by simpa using q_zpow_mem 1

theorem q_inv_mem : q⁻¹ ∈ laurent := by simpa using q_zpow_mem (-1)

def Through (A : Subring ℚ) (N : ℤ) (f : L) : Prop :=
  ∀ n ≤ N, f.coeff n ∈ A

variable {A : Subring ℚ} {N r s : ℤ} {f g : L}

theorem through_of_mem (hf : f ∈ coeffs A) (N : ℤ) : Through A N f :=
  fun n _ => mem_coeffs.mp hf n

theorem Through.mono (hf : Through A N f) (h : r ≤ N) : Through A r f :=
  fun n hn => hf n (hn.trans h)

theorem Through.add (hf : Through A N f) (hg : Through A N g) : Through A N (f + g) := by
  intro n hn
  rw [coeff_add]
  exact A.add_mem (hf n hn) (hg n hn)

theorem Through.sub (hf : Through A N f) (hg : Through A N g) : Through A N (f - g) := by
  intro n hn
  rw [coeff_sub]
  exact A.sub_mem (hf n hn) (hg n hn)

theorem Through.euler (hf : Through A N f) : Through A N (theta f) := by
  intro n hn
  rw [coeff_theta]
  exact A.mul_mem (intCast_mem A n) (hf n hn)

/-- The two lower bounds determine the last exponents of the two factors needed. -/
theorem Through.mul (hf : Through A (N - s) f) (hg : Through A (N - r) g)
    (hr : r ≤ f.order) (hs : s ≤ g.order) : Through A N (f * g) := by
  intro n hn
  rw [coeff_mul]
  refine A.sum_mem fun ij hij => ?_
  obtain ⟨hi, hj, he⟩ := Finset.mem_antidiagonal.mp hij
  have h₁ : f.order ≤ ij.1 := order_le_of_coeff_ne_zero hi
  have h₂ : g.order ≤ ij.2 := order_le_of_coeff_ne_zero hj
  exact A.mul_mem (hf _ (by omega)) (hg _ (by omega))

theorem Through.mul_left (hg : Through A (N - r) g) (hf : f ∈ coeffs A)
    (hr : r ≤ f.order) : Through A N (f * g) :=
  (through_of_mem hf (N - g.order)).mul hg hr le_rfl

theorem through_shift (a : ℤ) : Through A N (q ^ a * f) ↔ Through A (N - a) f := by
  constructor
  · intro h n hn
    have he := h (n + a) (by omega)
    rwa [coeff_q_zpow_mul, add_sub_cancel_right] at he
  intro h n hn
  rw [coeff_q_zpow_mul]
  exact h _ (by omega)

def liftSeries : ℤ⟦X⟧ →+* L :=
  (HahnSeries.ofPowerSeries ℤ ℚ).comp (PowerSeries.map (Int.castRingHom ℚ))

def power : Subring L := liftSeries.range

theorem coeff_liftSeries (u : ℤ⟦X⟧) (n : ℕ) :
    (liftSeries u).coeff n = (u.coeff n : ℚ) := by
  change ((PowerSeries.map (Int.castRingHom ℚ) u : ℚ⟦X⟧) : L).coeff n = _
  rw [LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_map]
  rfl

theorem mem_power :
    f ∈ power ↔ f ∈ laurent ∧ ∀ n : ℤ, n < 0 → f.coeff n = 0 := by
  constructor
  · rintro ⟨u, rfl⟩
    have hs (n : ℤ) (hn : n < 0) : (liftSeries u).coeff n = 0 := by
      change ((PowerSeries.map (Int.castRingHom ℚ) u : ℚ⟦X⟧) : L).coeff n = _
      rw [PowerSeries.coeff_coe, ite_eq_left hn]
    refine ⟨mem_laurent.mpr fun n => ?_, hs⟩
    rcases lt_or_ge n 0 with hn | hn
    · exact ⟨0, by rw [hs n hn, Int.cast_zero]⟩
    lift n to ℕ using hn
    exact ⟨u.coeff n, (coeff_liftSeries u n).symm⟩
  rintro ⟨hf, hz⟩
  choose z hz' using mem_laurent.mp hf
  refine ⟨PowerSeries.mk (fun n => z n), ?_⟩
  ext n
  rcases lt_or_ge n 0 with hn | hn
  · change ((PowerSeries.map (Int.castRingHom ℚ) _ : ℚ⟦X⟧) : L).coeff n = _
    rw [PowerSeries.coeff_coe, ite_eq_left hn, hz n hn]
  lift n to ℕ using hn
  rw [coeff_liftSeries, PowerSeries.coeff_mk, hz']

theorem power_le : power ≤ laurent := fun _ h => (mem_power.mp h).1

theorem coe_mem_power (u : ℚ⟦X⟧) :
    (u : L) ∈ power ↔ ∀ n : ℕ, ∃ z : ℤ, (z : ℚ) = u.coeff n := by
  constructor
  · intro h n
    simpa only [LaurentSeries.coeff_coe_powerSeries] using mem_laurent.mp (power_le h) n
  intro h
  choose z hz using h
  refine ⟨PowerSeries.mk z, ?_⟩
  have hm : PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.mk z) = u := by
    ext n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
    exact hz n
  exact congrArg (fun g : ℚ⟦X⟧ => (g : L)) hm

theorem q_mem_power : q ∈ power := by
  rw [q_eq_X, coe_mem_power]
  intro n
  rw [PowerSeries.coeff_X]
  split
  · exact ⟨1, Int.cast_one⟩
  · exact ⟨0, Int.cast_zero⟩

theorem expand_mem_power (hf : f ∈ power) {d : ℤ} (hd : 0 < d) : expand hd f ∈ power := by
  obtain ⟨hi, hz⟩ := mem_power.mp hf
  refine mem_power.mpr ⟨expand_mem hi hd, ?_⟩
  intro n hn
  by_cases h : d ∣ n
  · obtain ⟨m, rfl⟩ := h
    rw [coeff_expand]
    exact hz m (lt_of_not_ge fun hm => hn.not_ge (mul_nonneg hd.le hm))
  exact coeff_expand_of_not_dvd _ _ h

theorem theta_mem_power (hf : f ∈ power) : theta f ∈ power := by
  obtain ⟨hi, hz⟩ := mem_power.mp hf
  refine mem_power.mpr ⟨theta_mem hi, ?_⟩
  intro n hn
  rw [coeff_theta, hz _ hn, mul_zero]

def UnitSeries (f : L) : Prop := f ∈ power ∧ f⁻¹ ∈ power ∧ f ≠ 0

theorem UnitSeries.mem (hf : UnitSeries f) : f ∈ power := hf.1

theorem UnitSeries.inv_mem (hf : UnitSeries f) : f⁻¹ ∈ power := hf.2.1

theorem UnitSeries.ne_zero (hf : UnitSeries f) : f ≠ 0 := hf.2.2

theorem UnitSeries.of_one (hf : f ∈ power) (h0 : f.coeff 0 = 1) : UnitSeries f := by
  refine ⟨hf, ?_, ne_zero_of_coeff_ne_zero (h0.trans_ne one_ne_zero)⟩
  obtain ⟨u, rfl⟩ := hf
  have hu : PowerSeries.constantCoeff u = 1 := by
    apply Int.cast_injective (α := ℚ)
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← coeff_liftSeries, Int.cast_one]
    exact h0
  have hm : u * PowerSeries.invOfUnit u 1 = 1 := PowerSeries.mul_invOfUnit u 1 hu
  refine ⟨PowerSeries.invOfUnit u 1, ?_⟩
  apply eq_inv_of_mul_eq_one_right
  rw [← map_mul, hm, map_one]

theorem UnitSeries.neg (hf : UnitSeries f) : UnitSeries (-f) := by
  refine ⟨power.neg_mem hf.mem, ?_, neg_ne_zero.mpr hf.ne_zero⟩
  rw [show (-f)⁻¹ = -(f⁻¹) from inv_neg]
  exact power.neg_mem hf.inv_mem

theorem UnitSeries.of_neg_one (hf : f ∈ power) (h0 : f.coeff 0 = -1) : UnitSeries f := by
  have h : UnitSeries (-f) := UnitSeries.of_one (power.neg_mem hf) (by rw [coeff_neg, h0, neg_neg])
  simpa only [neg_neg] using h.neg

theorem UnitSeries.inv (hf : UnitSeries f) : UnitSeries f⁻¹ :=
  ⟨hf.inv_mem, by rw [inv_inv]; exact hf.mem, inv_ne_zero hf.ne_zero⟩

theorem UnitSeries.mul (hf : UnitSeries f) (hg : UnitSeries g) : UnitSeries (f * g) := by
  refine ⟨power.mul_mem hf.mem hg.mem, ?_, mul_ne_zero hf.ne_zero hg.ne_zero⟩
  rw [mul_inv_rev]
  exact power.mul_mem hg.inv_mem hf.inv_mem

theorem UnitSeries.div (hf : UnitSeries f) (hg : UnitSeries g) : UnitSeries (f / g) := by
  rw [div_eq_mul_inv]
  exact hf.mul hg.inv

theorem UnitSeries.pow (hf : UnitSeries f) (n : ℕ) : UnitSeries (f ^ n) :=
  ⟨power.pow_mem hf.mem _, by rw [← inv_pow]; exact power.pow_mem hf.inv_mem _,
    pow_ne_zero n hf.ne_zero⟩

theorem UnitSeries.zpow (hf : UnitSeries f) (n : ℤ) : UnitSeries (f ^ n) := by
  cases n with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact hf.pow n
  | negSucc n =>
    rw [zpow_negSucc]
    exact (hf.pow _).inv

theorem UnitSeries.expand (hf : UnitSeries f) {d : ℤ} (hd : 0 < d) :
    UnitSeries (LaurentEuler.expand hd f) := by
  refine ⟨expand_mem_power hf.mem hd, ?_,
    (map_ne_zero_iff (LaurentEuler.expand hd)
      (LaurentEuler.expand (K := ℚ) hd).injective).mpr hf.ne_zero⟩
  rw [← map_inv₀]
  exact expand_mem_power hf.inv_mem hd

#print axioms coeffs
#print axioms laurent
#print axioms mem_coeffs
#print axioms mem_laurent
#print axioms laurent_le
#print axioms theta_mem
#print axioms expand_mem
#print axioms q
#print axioms q_ne
#print axioms q_eq_X
#print axioms q_zpow
#print axioms coeff_q_zpow_mul
#print axioms coeff_div_q
#print axioms q_zpow_mem
#print axioms q_mem
#print axioms q_inv_mem
#print axioms Through
#print axioms through_of_mem
#print axioms Through.mono
#print axioms Through.add
#print axioms Through.sub
#print axioms Through.euler
#print axioms Through.mul
#print axioms Through.mul_left
#print axioms through_shift
#print axioms liftSeries
#print axioms power
#print axioms coeff_liftSeries
#print axioms mem_power
#print axioms power_le
#print axioms coe_mem_power
#print axioms q_mem_power
#print axioms expand_mem_power
#print axioms theta_mem_power
#print axioms UnitSeries
#print axioms UnitSeries.mem
#print axioms UnitSeries.inv_mem
#print axioms UnitSeries.ne_zero
#print axioms UnitSeries.of_one
#print axioms UnitSeries.neg
#print axioms UnitSeries.of_neg_one
#print axioms UnitSeries.inv
#print axioms UnitSeries.mul
#print axioms UnitSeries.div
#print axioms UnitSeries.pow
#print axioms UnitSeries.zpow
#print axioms UnitSeries.expand

end DyadicNine.DeltaIntegral
end
