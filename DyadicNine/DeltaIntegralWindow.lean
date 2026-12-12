module

public import DyadicNine.DeltaIntegral
public import DyadicNine.LaurentSign
public import DyadicNine.OddRanges
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Denominators for both Laurent evaluations in the prescribed coefficient windows.
The order of the multiplier of the Euler operator governs the index shift.
-/

@[expose] public noncomputable section
namespace DyadicNine.DeltaIntegral

open HahnSeries LaurentEuler Ramanujan LevelTwo LaurentSign OddRanges
open OddRound (threshold l₀ l₁)

local notation "L" => LaurentSeries ℚ
attribute [local instance] LevelTwo.charL

variable {d i k t N D : ℕ} {r s n : ℤ} {c : ℚ} {f g : L}

theorem den_dvd_of_scaled {y : ℚ} (h : (D : ℚ) * y ∈ (⊥ : Subring ℚ)) :
    y.den ∣ D := by
  by_cases hd : D = 0
  · rw [hd]
    exact dvd_zero _
  obtain ⟨z, hz⟩ := h
  have he : y = Rat.divInt z D := by
    rw [Rat.divInt_eq_div, Int.cast_natCast, eq_div_iff (Nat.cast_ne_zero.mpr hd), mul_comm]
    exact hz.symm
  rw [he]
  exact_mod_cast Rat.den_dvd z D

def Scaled (r : ℤ) (D : ℕ) (f : L) : Prop := Through ⊥ r ((D : ℚ) • f)

theorem Scaled.den_dvd (hf : Scaled r D f) (hn : n ≤ r) :
    (f.coeff n).den ∣ D := by
  have h := hf n hn
  rw [coeff_smul, smul_eq_mul] at h
  exact den_dvd_of_scaled h

theorem Scaled.sub (hf : Scaled r D f) (hg : Scaled r D g) : Scaled r D (f - g) := by
  unfold Scaled
  rw [smul_sub]
  exact Through.sub hf hg

theorem Scaled.sign (hf : Scaled r D f) : Scaled r D (LaurentSign.sign f) := by
  intro m hm
  have h := hf m hm
  rw [coeff_smul, smul_eq_mul] at h
  rw [coeff_smul, smul_eq_mul, coeff_sign, mul_left_comm, neg_one_zpow_eq_ite]
  split
  · rwa [one_mul]
  rw [neg_one_mul]
  exact (⊥ : Subring ℚ).neg_mem h

theorem Scaled.mul (hf : Scaled r D f) (hg : g ∈ laurent) (hs : s ≤ g.order) :
    Scaled (r + s) D (g * f) := by
  unfold Scaled
  rw [← mul_smul_comm]
  exact Through.mul_left (by rw [add_sub_cancel_right]; exact hf) hg hs

theorem Scaled.euler (hf : Scaled r D f) : Scaled r D (theta f) := by
  intro m hm
  have h := hf m hm
  rw [coeff_smul, smul_eq_mul] at h
  rw [coeff_smul, smul_eq_mul, coeff_theta, mul_left_comm]
  exact (⊥ : Subring ℚ).mul_mem (intCast_mem _ _) h

theorem Scaled.div_two (hf : Scaled r D f) : Scaled r (2 * D) (f / 2) := by
  have he : f / 2 = (2 : ℚ)⁻¹ • f := by
    rw [← C_mul_eq_smul, map_inv₀, map_ofNat, div_eq_mul_inv, mul_comm]
  unfold Scaled
  rw [he, smul_smul, Nat.cast_mul, Nat.cast_ofNat, mul_comm (2 : ℚ),
    mul_inv_cancel_right₀ two_ne_zero]
  exact hf

theorem Scaled.half (hf : Scaled r D f) : Scaled r (2 * D) (LaurentSign.half f) := by
  rw [half_apply_div]
  exact hf.euler.div_two

theorem scaled_G (hn : t ≤ N) :
    (Nat.lcmUpto N : ℚ)^9 * Lambert.G.coeff t ∈ (⊥ : Subring ℚ) := by
  rw [Lambert.coeff_G, Finset.mul_sum]
  refine (⊥ : Subring ℚ).sum_mem fun m hm => ?_
  have hp := Nat.pos_of_mem_divisors hm
  have hd : m ∣ Nat.lcmUpto N :=
    Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨hp, (Nat.divisor_le hm).trans hn⟩)
  split
  · obtain ⟨a, ha⟩ := hd
    rw [ha, Nat.cast_mul, mul_pow, mul_comm ((m : ℚ)^9),
      mul_inv_cancel_right₀ (pow_ne_zero 9 (Nat.cast_ne_zero.mpr hp.ne'))]
    exact (⊥ : Subring ℚ).pow_mem (natCast_mem _ _) _
  rw [mul_zero]
  exact (⊥ : Subring ℚ).zero_mem

theorem scaled_shift (d : ℕ) (c : ℚ) :
    Scaled (threshold d) (commonDen d c) (shift c) := by
  intro m hm
  rw [coeff_smul, smul_eq_mul, commonDen, Nat.cast_mul, Nat.cast_pow, shift,
    coeff_add, mul_add, LaurentSeries.algebraMap_apply, C_apply, coeff_single]
  apply (⊥ : Subring ℚ).add_mem
  · split
    · rw [mul_comm (c.den : ℚ), mul_assoc, Rat.den_mul_eq_num]
      exact (⊥ : Subring ℚ).mul_mem ((⊥ : Subring ℚ).pow_mem (natCast_mem _ _) _)
        (intCast_mem _ _)
    rw [mul_zero]
    exact (⊥ : Subring ℚ).zero_mem
  rw [mul_assoc]
  apply (⊥ : Subring ℚ).mul_mem (natCast_mem _ _)
  rcases lt_or_ge m 0 with h | h
  · rw [Lambert.G, PowerSeries.coeff_coe, ite_eq_left h, mul_zero]
    exact (⊥ : Subring ℚ).zero_mem
  lift m to ℕ using h
  exact scaled_G (by omega)

def multiplier : L := j * (j - 1728) / M

theorem multiplier_order : -1 ≤ multiplier.order := by
  have h : multiplier * q ∈ power := by
    have e : multiplier * q = (j * q) * (j * q - 1728 * q) * (M * q)⁻¹ := by
      rw [multiplier]
      field_simp [q_ne, M_ne_zero]
    rw [e]
    exact power.mul_mem (power.mul_mem j_mul_q_unit.mem
      (power.sub_mem j_mul_q_unit.mem (power.mul_mem (ofNat_mem _ _) q_mem_power)))
        M_mul_q_unit.inv_mem
  by_contra! he
  have hne : multiplier ≠ 0 := by
    intro h0
    rw [h0, order_zero] at he
    omega
  have hz := (mem_power.mp h).2 (multiplier.order + 1) (by omega)
  rw [q, coeff_mul_single_add, mul_one] at hz
  exact coeff_order_eq_zero.not.mpr hne hz

theorem dbl_mem (hf : f ∈ laurent) : dbl f ∈ laurent :=
  expand_mem hf (by decide : (0 : ℤ) < 2)

theorem order_dbl (f : L) : (dbl f).order = 2 * f.order := order_expand_two f

def step₀ (f : L) := multiplier * theta f
def step₁ (f : L) := dbl multiplier * half f

theorem Scaled.steps₀ (hf : Scaled r D f) (i : ℕ) :
    Scaled (r - i) D (step₀^[i] f) := by
  induction i with
  | zero => simpa
  | succ i ih =>
    rw [Function.iterate_succ_apply', show r - ((i + 1 : ℕ) : ℤ) = r - i + -1 by omega]
    exact ih.euler.mul delta_multiplier_mem multiplier_order

theorem Scaled.steps₁ (hf : Scaled r D f) (i : ℕ) :
    Scaled (r - 2 * i) (2 ^ i * D) (step₁^[i] f) := by
  induction i with
  | zero => simpa
  | succ i ih =>
    rw [Function.iterate_succ_apply', show r - 2 * ((i + 1 : ℕ) : ℤ) = r - 2 * i + -2 by omega,
      pow_succ', mul_assoc]
    exact ih.half.mul (dbl_mem delta_multiplier_mem) (by
      rw [order_dbl]
      have := multiplier_order
      omega)

def firstJet (c : ℚ) (i k : ℕ) : L := j^k * step₀^[i] (M^4 * shift c)
def secondJet (c : ℚ) (i k : ℕ) : L :=
  (dbl j)^k * step₁^[i] ((dbl M)^4 * ((shift c - sign (shift c)) / 2))

theorem firstJet_scaled (c : ℚ) (d i k : ℕ) :
    Scaled ((threshold d : ℤ) - 4 - i - k) (commonDen d c) (firstJet c i k) := by
  have h := (scaled_shift d c).mul (laurent.pow_mem M_mem 4)
    (show -4 ≤ (M ^ 4).order by rw [order_pow, order_M]; norm_num)
  rw [sub_eq_add_neg _ (k : ℤ), sub_eq_add_neg _ (4 : ℤ)]
  exact (h.steps₀ i).mul (laurent.pow_mem j_mem k)
    (by rw [order_pow, order_j, nsmul_eq_mul]; simp)

theorem secondJet_scaled (c : ℚ) (d i k : ℕ) :
    Scaled ((threshold d : ℤ) - 8 - 2 * i - 2 * k) (2 ^ (i+1) * commonDen d c)
      (secondJet c i k) := by
  have hs := scaled_shift d c
  have h := (hs.sub hs.sign).div_two.mul (laurent.pow_mem (dbl_mem M_mem) 4)
    (show -8 ≤ ((dbl M) ^ 4).order by rw [order_pow, order_dbl, order_M]; norm_num)
  rw [sub_eq_add_neg _ (2 * (k : ℤ)), sub_eq_add_neg _ (8 : ℤ), pow_succ, mul_assoc]
  exact (h.steps₁ i).mul (laurent.pow_mem (dbl_mem j_mem) k)
    (by rw [order_pow, order_dbl, order_j, nsmul_eq_mul]; ring_nf; exact le_rfl)

def offset (d t : ℕ) : ℤ := -(d : ℤ) - 11 + t

theorem firstJet_den (c : ℚ) (hi : i ≤ 8) (hk : k < d) (ht : t < l₀ d) :
    ((firstJet c i k).coeff (offset d t)).den ∣ commonDen d c := by
  apply (firstJet_scaled c d i k).den_dvd
  unfold offset threshold
  omega

theorem firstJet_cleared (c : ℚ) (hi : i ≤ 8) (hk : k < d) (ht : t < l₀ d) :
    Cleared d c ((firstJet c i k).coeff (offset d t)) :=
  ⟨0, by rw [pow_zero, one_mul]; exact firstJet_den c hi hk ht⟩

theorem secondJet_den (c : ℚ) (hi : i ≤ 8) (hk : k < d) (ht : t < l₁ d) :
    ((secondJet c i k).coeff (2 * offset d t - 1)).den ∣ 2 ^ (i+1) * commonDen d c := by
  apply (secondJet_scaled c d i k).den_dvd
  unfold offset threshold
  omega

theorem secondJet_cleared (c : ℚ) (hi : i ≤ 8) (hk : k < d) (ht : t < l₁ d) :
    Cleared d c ((secondJet c i k).coeff (2 * offset d t - 1)) :=
  ⟨i+1, secondJet_den c hi hk ht⟩

#print axioms den_dvd_of_scaled
#print axioms Scaled
#print axioms Scaled.den_dvd
#print axioms Scaled.sub
#print axioms Scaled.sign
#print axioms Scaled.mul
#print axioms Scaled.euler
#print axioms Scaled.div_two
#print axioms Scaled.half
#print axioms scaled_G
#print axioms scaled_shift
#print axioms multiplier
#print axioms multiplier_order
#print axioms dbl_mem
#print axioms order_dbl
#print axioms step₀
#print axioms step₁
#print axioms Scaled.steps₀
#print axioms Scaled.steps₁
#print axioms firstJet
#print axioms secondJet
#print axioms firstJet_scaled
#print axioms secondJet_scaled
#print axioms offset
#print axioms firstJet_den
#print axioms firstJet_cleared
#print axioms secondJet_den
#print axioms secondJet_cleared

end DyadicNine.DeltaIntegral
end
