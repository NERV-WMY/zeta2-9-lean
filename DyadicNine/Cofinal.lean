module

public import DyadicNine.Tent
public import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Cofinal degree selection from a logarithmic average

All estimates retain the finite initial segment. The threshold can
have either sign. The final comparison absorbs a one-sided error
that is smaller than any prescribed positive quadratic coefficient.
-/

public section

namespace DyadicNine.Tent

open Finset Filter Real

theorem weighted_succ (F : ℝ → ℝ) (d : ℕ) :
    weighted F (d + 1) = weighted F d + primeSum F (d + 1) / ((d + 1 : ℕ) : ℝ)^2 := by
  rw [weighted, weighted, sum_Icc_succ_top (by omega : 1 ≤ d + 1)]

/-- The harmonic estimate with a signed real multiplier. -/
theorem log_mul_le_harmonic (B : ℝ) (N : ℕ) :
    B * log N ≤ B * (harmonic N : ℝ) + |B| := by
  have hlo := log_le_harmonic_floor (N : ℝ) (Nat.cast_nonneg _)
  rw [Nat.floor_natCast] at hlo
  have h : |log N - (harmonic N : ℝ)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [hlo, harmonic_le_one_add_log N]
  have hm : |B * (log N - (harmonic N : ℝ))| ≤ |B| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg B) h
  linarith only [(abs_le.mp hm).2]

variable {F : ℝ → ℝ} {A B C : ℝ} {K N : ℕ}

/-- If the prime sum at each degree d beyond K is at least B d,
then B times the harmonic number minus the weighted sum cannot increase. -/
theorem tail_comparison (hKN : K ≤ N)
    (h : ∀ d : ℕ, K < d → d ≤ N → B * d ≤ primeSum F d) :
    B * (harmonic N : ℝ) - weighted F N ≤ B * (harmonic K : ℝ) - weighted F K := by
  induction N, hKN using Nat.le_induction with
  | base => exact le_rfl
  | succ d hd ih =>
    have hprev := ih (fun i hi hid => h i hi (hid.trans (Nat.le_succ d)))
    have hstep : B * (((d + 1 : ℕ) : ℝ))⁻¹ ≤ primeSum F (d + 1) / ((d + 1 : ℕ) : ℝ)^2 := by
      calc
        _ = B * ((d + 1 : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ)^2 := by field_simp
        _ ≤ _ := div_le_div_of_nonneg_right (h (d + 1) (by omega) le_rfl) (sq_nonneg _)
    rw [weighted_succ, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
    linarith only [hprev, hstep]

/-- A finite witness in the interval after any given K. -/
theorem exists_degree_of_weighted_le (hKN : K ≤ N)
    (hu : weighted F N - A * log N ≤ C)
    (hgap : C + |B| + (B * (harmonic K : ℝ) - weighted F K) < (B - A) * log N) :
    ∃ d : ℕ, K < d ∧ d ≤ N ∧ primeSum F d < B * d := by
  by_contra! h
  linarith only [tail_comparison hKN h, log_mul_le_harmonic B N, hu, hgap]

theorem HasAverage.frequently_primeSum_lt (hf : HasAverage F A) (hAB : A < B) :
    ∃ᶠ (d : ℕ) in atTop, primeSum F d < B * d := by
  obtain ⟨C, hC⟩ := hf
  refine frequently_atTop'.mpr fun K => ?_
  let T := C + |B| + (B * (harmonic K : ℝ) - weighted F K)
  have hlarge : ∀ᶠ (N : ℕ) in atTop, T / (B - A) < log N :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop _)
  obtain ⟨N, hN, hlog⟩ := ((eventually_gt_atTop K).and hlarge).exists
  have hgap : T < (B - A) * log N := by
    rw [mul_comm]
    exact (div_lt_iff₀ (sub_pos.mpr hAB)).mp hlog
  obtain ⟨d, hd, _, hp⟩ := exists_degree_of_weighted_le hN.le
    (abs_le.mp (hC N (by omega))).2 hgap
  exact ⟨d, hd, hp⟩

theorem HasAverage.frequently_primeSum_le (hf : HasAverage F A) (hAB : A < B) :
    ∃ᶠ (d : ℕ) in atTop, primeSum F d ≤ B * d :=
  (hf.frequently_primeSum_lt hAB).mono fun _ h => h.le

/-- An eventual upper comparison with an arbitrarily small quadratic
error preserves the cofinal conclusion at any larger coefficient. -/
theorem HasAverage.frequently_quadratic_le (hf : HasAverage F A) (hAB : A < B)
    (X : ℕ → ℝ)
    (hX : ∀ ε : ℝ, 0 < ε → ∀ᶠ (d : ℕ) in atTop,
      X d ≤ (d : ℝ) * primeSum F d + ε * (d : ℝ)^2) :
    ∃ᶠ (d : ℕ) in atTop, X d ≤ B * (d : ℝ)^2 := by
  let ε := (B - A) / 2
  have hε : 0 < ε := by unfold ε; linarith
  have hmid : A < B - ε := by unfold ε; linarith
  refine ((hf.frequently_primeSum_le hmid).and_eventually (hX ε hε)).mono ?_
  intro d hd
  linarith only [hd.2, mul_le_mul_of_nonneg_left hd.1 (Nat.cast_nonneg d)]

#print axioms weighted_succ
#print axioms log_mul_le_harmonic
#print axioms tail_comparison
#print axioms exists_degree_of_weighted_le
#print axioms HasAverage.frequently_primeSum_lt
#print axioms HasAverage.frequently_primeSum_le
#print axioms HasAverage.frequently_quadratic_le

end DyadicNine.Tent
