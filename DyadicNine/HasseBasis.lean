module

public import DyadicNine.Hasse
import Mathlib.Tactic.Ring

/-!
Triangular q-expansion elimination at level one. Each step subtracts an
integral multiple of a form whose first term is q^i. The Sturm bound
identifies the final residual with zero.
-/

@[expose] public noncomputable section
namespace DyadicNine.Hasse

open Ramanujan UpperHalfPlane ModularForm ModularFormClass
open scoped PowerSeries MatrixGroups

def Realized (k : ℕ) (F : ℚ⟦X⟧) : Prop :=
  ∃ f : ModularForm 𝒮ℒ k, PowerSeries.map (Rat.castHom ℂ) F = qExpansion 1 f

variable {F G : ℚ⟦X⟧} {k a b s i n : ℕ}

theorem Realized.sub_mul (hf : Realized k F) (hg : Realized k G) (c : ℚ) :
    Realized k (F - PowerSeries.C c * G) := by
  obtain ⟨f, hf⟩ := hf
  obtain ⟨g, hg⟩ := hg
  refine ⟨f - (Rat.castHom ℂ) c • g, ?_⟩
  rw [map_sub, map_mul, PowerSeries.map_C, hf, hg,
    ← qExpansionAddHom_apply one_pos one_mem_strictPeriods_SL _ (f - _),
    map_sub, qExpansionAddHom_apply, qExpansionAddHom_apply,
    ← PowerSeries.smul_eq_C_mul]
  exact congrArg (qExpansion 1 f - ·)
    (ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL ((Rat.castHom ℂ) c) g).symm

theorem Realized.sturm (hf : Realized k F) (hz : ∀ i < k / 12 + 1, F.coeff i = 0) :
    F = 0 := by
  obtain ⟨f, hf⟩ := hf
  have h0 : f = 0 := by
    apply sturm_bound_levelOne_nat
    rw [← hf]
    apply lt_of_lt_of_le (show (↑(k / 12) : ℕ∞) < ↑(k / 12 + 1) by exact_mod_cast Nat.lt_succ_self _)
    apply PowerSeries.nat_le_order
    intro i hi
    rw [PowerSeries.coeff_map, hz i hi, map_zero]
  apply PowerSeries.map_injective (Rat.castHom ℂ) (Rat.castHom ℂ).injective
  rw [hf, map_zero]
  exact (ModularForm.qExpansion_eq_zero_iff one_pos one_mem_strictPeriods_SL f).mpr h0

def term (a b s i : ℕ) : ℚ⟦X⟧ :=
  delta ^ i * (e4 ^ (a + 3 * (s - i)) * e6 ^ b)

theorem realized_term (hi : i ≤ s) (hk : k = 4 * a + 6 * b + 12 * s) :
    Realized k (term a b s i) := by
  let D : ModularForm 𝒮ℒ 12 := CuspForm.discriminant
  have hD : PowerSeries.map (Rat.castHom ℂ) delta = qExpansion 1 D := map_delta
  refine ⟨ModularForm.mcast (by lia)
    ((D.pow i).mul ((E₄.pow (a + 3 * (s - i))).mul (E₆.pow b))), ?_⟩
  simp only [term, map_mul, map_pow, hD, map_e4, map_e6,
    ModularForm.qExpansion_mcast, ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]

theorem term_coeff (a b s i n : ℕ) (hn : n ≤ i) :
    (term a b s i).coeff n = if n = i then 1 else 0 := by
  obtain ⟨D, hd⟩ : PowerSeries.X ∣ delta := PowerSeries.X_dvd_iff.mpr
    (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_delta_zero])
  have hd1 : PowerSeries.constantCoeff D = 1 := by
    have h := coeff_delta_one
    rw [hd, ← pow_one (PowerSeries.X : ℚ⟦X⟧),
      PowerSeries.coeff_X_pow_mul D 1 0, PowerSeries.coeff_zero_eq_constantCoeff_apply] at h
    exact h
  rw [term, hd, mul_pow, mul_assoc, PowerSeries.coeff_X_pow_mul']
  rcases hn.eq_or_lt with rfl | h
  · rw [ite_eq_left le_rfl, Nat.sub_self, ite_eq_left rfl,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_pow, hd1, map_mul, map_pow,
      map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff_apply e4,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply e6, e4, e6, coeff_eisenstein, coeff_eisenstein]
    simp
  · rw [ite_eq_right (not_le.mpr h), ite_eq_right h.ne]

variable {p : ℕ} [Fact p.Prime]

theorem term_mem (hp : 11 ≤ p) (a b s i : ℕ) : term a b s i ∈ series p :=
  mul_mem (pow_mem (delta_mem hp) _) (mul_mem (pow_mem e4_mem _) (pow_mem e6_mem _))

def remainder (a b s : ℕ) (F : ℚ⟦X⟧) (c : ℕ → ℚ) (n : ℕ) :=
  F - ∑ i ∈ Finset.range n, PowerSeries.C (c i) * term a b s i

theorem remainder_succ (a b s : ℕ) (F : ℚ⟦X⟧) (c : ℕ → ℚ) (n : ℕ) (x : ℚ) :
    remainder a b s F (Function.update c n x) (n + 1) =
      remainder a b s F c n - PowerSeries.C x * term a b s n := by
  rw [remainder, remainder, Finset.sum_range_succ, Function.update_self, sub_add_eq_sub_sub]
  congr 2
  apply Finset.sum_congr rfl
  intro i hi
  rw [Function.update_of_ne (Finset.mem_range.mp hi).ne]

theorem eliminate (hp : 11 ≤ p) (hk : k = 4 * a + 6 * b + 12 * s)
    (hf : Realized k F) (hm : F ∈ series p) (hn : n ≤ s + 1) :
    ∃ c : ℕ → ℚ, (∀ i, c i ∈ integers p) ∧
      Realized k (remainder a b s F c n) ∧ remainder a b s F c n ∈ series p ∧
        ∀ i < n, (remainder a b s F c n).coeff i = 0 := by
  induction n with
  | zero =>
    refine ⟨fun _ => 0, fun _ => zero_mem _, ?_, ?_, by simp⟩
    · simpa [remainder] using hf
    · simpa [remainder] using hm
  | succ n ih =>
    obtain ⟨c, hc, hr, hmr, hz⟩ := ih (by omega)
    let x := (remainder a b s F c n).coeff n
    have hx : x ∈ integers p := mem_series.mp hmr n
    refine ⟨Function.update c n x, ?_, ?_⟩
    · intro i
      by_cases h : i = n
      · rw [h, Function.update_self]
        exact hx
      · rw [Function.update_of_ne h]
        exact hc i
    rw [remainder_succ]
    refine ⟨hr.sub_mul (realized_term (by omega) hk) x,
      sub_mem hmr (mul_mem (C_mem hx) (term_mem hp _ _ _ _)), ?_⟩
    intro i hi
    rw [map_sub, PowerSeries.coeff_C_mul, term_coeff _ _ _ _ _ (by omega)]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · rw [hz i h, ite_eq_right h.ne, mul_zero, sub_zero]
    · rw [ite_eq_left rfl, mul_one]
      exact sub_self _

theorem homogeneous (hp : 11 ≤ p) (hk : k = 4 * a + 6 * b + 12 * s)
    (hs : k / 12 = s) (hf : Realized k F) (hm : F ∈ series p) :
    ∃ c : ℕ → ℚ, (∀ i, c i ∈ integers p) ∧ c 0 = F.coeff 0 ∧
      F = ∑ i ∈ Finset.range (s + 1), PowerSeries.C (c i) * term a b s i := by
  obtain ⟨c, hc, hr, _, hz⟩ := eliminate hp hk hf hm (le_refl (s + 1))
  have h := sub_eq_zero.mp (hr.sturm (hs.symm ▸ hz))
  refine ⟨c, hc, ?_, h⟩
  rw [h, map_sum, Finset.sum_eq_single 0]
  · rw [PowerSeries.coeff_C_mul, term_coeff _ _ _ _ _ le_rfl, ite_eq_left rfl, mul_one]
  · intro i _ hi
    rw [PowerSeries.coeff_C_mul, term_coeff _ _ _ _ _ (Nat.zero_le i),
      ite_eq_right (Ne.symm hi), mul_zero]
  · simp

def half (p : ℕ) := (p - 1) / 2
def alpha (p : ℕ) := 2 * half p / 3
def beta (p : ℕ) := half p / 2
def a4 (p : ℕ) := 2 * half p - 3 * alpha p
def a6 (p : ℕ) := half p - 2 * beta p

theorem weight_data (hp : 11 ≤ p) :
    p - 1 = 2 * half p ∧ 2 * half p = 3 * alpha p + a4 p ∧ half p = 2 * beta p + a6 p ∧
    a4 p ≤ 1 ∧ a6 p ≤ 1 ∧ alpha p + beta p = half p + p / 12 ∧
    p - 1 = 4 * a4 p + 6 * a6 p + 12 * (p / 12) ∧ (p - 1) / 12 = p / 12 := by
  obtain ⟨m, hm⟩ := even_weight hp
  have h3 : ¬ 3 ∣ p := by
    intro h
    rcases (Nat.dvd_prime (Fact.out : p.Prime)).mp h with h | h <;> omega
  have ha : 2 * half p ≤ 3 * alpha p + 1 := by
    unfold alpha half
    by_contra! h
    exact h3 ⟨2 * ((p - 1) / 2) / 3 + 1, by omega⟩
  unfold a4 a6
  unfold alpha beta half at *
  omega

theorem eisenstein_homogeneous (hp : 11 ≤ p) :
    ∃ c : ℕ → ℚ, (∀ i, c i ∈ integers p) ∧ c 0 = 1 ∧
      expansion p = ∑ i ∈ Finset.range (p / 12 + 1),
        PowerSeries.C (c i) * term (a4 p) (a6 p) (p / 12) i := by
  obtain ⟨_, _, _, _, _, _, hk, hs⟩ := weight_data hp
  have hf : Realized (p - 1) (expansion p) := ⟨E (by omega : 3 ≤ p - 1), map_expansion hp⟩
  simpa only [expansion_zero] using homogeneous hp hk hs hf (expansion_mem hp)

#print axioms Realized.sub_mul
#print axioms Realized.sturm
#print axioms realized_term
#print axioms term_coeff
#print axioms term_mem
#print axioms remainder_succ
#print axioms eliminate
#print axioms homogeneous
#print axioms weight_data
#print axioms eisenstein_homogeneous

end DyadicNine.Hasse
end

