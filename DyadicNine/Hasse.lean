module

public import DyadicNine.RamanujanCoordinate
public import Mathlib.NumberTheory.Bernoulli
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
The rational expansion of the level-one Eisenstein series of weight p − 1.
The valuation subring is taken in ℚ, so its elements retain rational lifts.
-/

@[expose] public noncomputable section
namespace DyadicNine.Hasse

open Ramanujan
open scoped PowerSeries ArithmeticFunction.sigma

abbrev integers (p : ℕ) [Fact p.Prime] : Subring ℚ :=
  (Rat.padicValuation p).integer

def series (p : ℕ) [Fact p.Prime] : Subring ℚ⟦X⟧ :=
  (PowerSeries.map (integers p).subtype).range

variable {p : ℕ} [Fact p.Prime]

theorem mem_integers {x : ℚ} : x ∈ integers p ↔ ¬ p ∣ x.den :=
  Rat.padicValuation_le_one_iff

theorem mem_series {F : ℚ⟦X⟧} :
    F ∈ series p ↔ ∀ n, F.coeff n ∈ integers p := by
  constructor
  · rintro ⟨G, rfl⟩ n
    rw [PowerSeries.coeff_map]
    exact (G.coeff n).property
  · intro h
    refine ⟨PowerSeries.mk fun n => ⟨_, h n⟩, ?_⟩
    ext n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
    rfl

theorem C_mem {x : ℚ} (hx : x ∈ integers p) : PowerSeries.C x ∈ series p := by
  refine mem_series.mpr fun n => ?_
  rw [PowerSeries.coeff_C]
  split
  · exact hx
  · exact zero_mem _

theorem eisenstein_mem {x : ℚ} (hx : x ∈ integers p) (k : ℕ) :
    eisenstein x k ∈ series p := by
  refine mem_series.mpr fun n => ?_
  rw [coeff_eisenstein]
  split
  · exact one_mem _
  · exact mul_mem hx (natCast_mem _ _)

theorem e4_mem : e4 ∈ series p :=
  eisenstein_mem (by exact_mod_cast natCast_mem (integers p) 240) _

theorem e6_mem : e6 ∈ series p :=
  eisenstein_mem (neg_mem (by exact_mod_cast natCast_mem (integers p) 504)) _

theorem inv1728_mem (hp : 11 ≤ p) : (1728 : ℚ)⁻¹ ∈ integers p := by
  rw [mem_integers, show ((1728 : ℚ)⁻¹).den = 1728 by
      rw [Rat.den_inv_of_ne_zero (by norm_num)]; rfl,
    show (1728 : ℕ) = (4 * 3) ^ 3 by decide]
  have hpr : p.Prime := Fact.out
  intro h
  rcases hpr.dvd_mul.mp (hpr.dvd_of_dvd_pow h) with h4 | h3
  · have := Nat.le_of_dvd (by decide : 0 < 4) h4
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 3) h3
    omega

theorem delta_mem (hp : 11 ≤ p) : delta ∈ series p :=
  mul_mem (C_mem (inv1728_mem hp)) (sub_mem (pow_mem e4_mem _) (pow_mem e6_mem _))

theorem even_weight (hp : 11 ≤ p) : Even (p - 1) :=
  (Fact.out : p.Prime).even_sub_one (by omega)

theorem bernoulli_unit (hp : 11 ≤ p) :
    Rat.padicValuation p ((p : ℚ) * bernoulli (p - 1)) = 1 := by
  have h : p - 1 = 2 * ((p - 1) / 2) := by
    obtain ⟨k, hk⟩ := even_weight hp
    omega
  have hb := Bernoulli.padicValuation_bernoulli
    (p := p) (k := (p - 1) / 2) (by omega) (by rw [← h])
  rw [← h] at hb
  rw [map_mul, Rat.padicValuation_self, hb, ← WithZero.exp_add, neg_add_cancel,
    WithZero.exp_zero]

def scale (p : ℕ) : ℚ := -(2 * ((p - 1 : ℕ) : ℚ) / bernoulli (p - 1))

theorem scale_dvd (hp : 11 ≤ p) :
    ∃ a ∈ integers p, scale p = (p : ℚ) * a := by
  have h : ((p : ℚ) * bernoulli (p - 1))⁻¹ ∈ integers p := by
    change Rat.padicValuation p _ ≤ 1
    rw [map_inv₀, bernoulli_unit hp, inv_one]
  refine ⟨-(2 * ((p - 1 : ℕ) : ℚ) * ((p : ℚ) * bernoulli (p - 1))⁻¹),
    neg_mem (mul_mem (mul_mem (by exact_mod_cast natCast_mem (integers p) 2)
      (natCast_mem _ _)) h), ?_⟩
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [scale, div_eq_mul_inv, mul_inv_rev]
  field_simp

def expansion (p : ℕ) := eisenstein (scale p) (p - 1 - 1)

theorem expansion_zero (p : ℕ) : (expansion p).coeff 0 = 1 := by
  rw [expansion, coeff_eisenstein, ite_eq_left rfl]

theorem expansion_mem (hp : 11 ≤ p) : expansion p ∈ series p := by
  obtain ⟨a, ha, hs⟩ := scale_dvd hp
  exact eisenstein_mem (hs.symm ▸ mul_mem (natCast_mem _ _) ha) _

theorem expansion_congruent (hp : 11 ≤ p) :
    ∃ W ∈ series p, expansion p = 1 + PowerSeries.C (p : ℚ) * (PowerSeries.X * W) := by
  obtain ⟨a, ha, hs⟩ := scale_dvd hp
  refine ⟨PowerSeries.mk fun n => a * (σ (p - 1 - 1) (n + 1) : ℚ), ?_, ?_⟩
  · refine mem_series.mpr fun n => ?_
    rw [PowerSeries.coeff_mk]
    exact mul_mem ha (natCast_mem _ _)
  · ext n
    rw [expansion, coeff_eisenstein, map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul]
    cases n with
    | zero => simp
    | succ n =>
      rw [← pow_one (PowerSeries.X : ℚ⟦X⟧), PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_mk]
      simp [hs, mul_assoc]

open EisensteinSeries UpperHalfPlane ModularForm in
theorem map_expansion (hp : 11 ≤ p) :
    PowerSeries.map (Rat.castHom ℂ) (expansion p) =
      qExpansion 1 (E (by omega : 3 ≤ p - 1)) := by
  ext n
  rw [PowerSeries.coeff_map, expansion, coeff_eisenstein, E_qExpansion_coeff _ (even_weight hp)]
  split <;> simp [scale]

#print axioms mem_integers
#print axioms mem_series
#print axioms C_mem
#print axioms eisenstein_mem
#print axioms e4_mem
#print axioms e6_mem
#print axioms inv1728_mem
#print axioms delta_mem
#print axioms even_weight
#print axioms bernoulli_unit
#print axioms scale_dvd
#print axioms expansion_zero
#print axioms expansion_mem
#print axioms expansion_congruent
#print axioms map_expansion

end DyadicNine.Hasse
end

