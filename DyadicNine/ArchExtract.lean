module

public import DyadicNine.ArchCompact
public import DyadicNine.ArchTail
import Mathlib.Tactic.Ring

/-!
Reindex either Laurent parity in the doubled variable. After multiplying
an odd Laurent series by r, both parities use the same power of q.
Continuity is recovered from the ordinary power series, so no continuous
choice of square root is required on a whole circle.
-/

@[expose] public noncomputable section
namespace DyadicNine.Arch

open DoubleParameter CircleEnergy Metric LaurentSign
local notation "L" => LaurentSeries ℚ
set_option maxHeartbeats 800000

def exponent (d : ℕ) (b : Bool) (n : ℕ) : ℤ :=
  if b then 2 * (start d + n) - 1 else 2 * (start d + n)

theorem exponent_injective (d : ℕ) (b : Bool) : Function.Injective (exponent d b) := by
  intro m n he
  cases b <;> simp [exponent] at he <;> omega

theorem exponent_range (d : ℕ) (b : Bool) (i : ℤ) (hl : exponent d b 0 ≤ i)
    (hp : i % 2 = if b then 1 else 0) : i ∈ Set.range (exponent d b) := by
  refine ⟨((i - exponent d b 0) / 2).toNat, ?_⟩
  cases b <;> simp [exponent] at hl hp ⊢ <;> omega

theorem exponent_mul (d : ℕ) (b : Bool) (q r : ℂ) (hr : r ≠ 0) (he : r^2 = q) (n : ℕ) :
    q^(d+11) * (if b then r else 1) * r ^ exponent d b n = q^n := by
  have hf : (if b then r else 1) = r ^ (if b then (1 : ℤ) else 0) := by cases b <;> simp
  have h : ((2 * (d+11) : ℕ) : ℤ) + (if b then 1 else 0) + exponent d b n =
      ((2 * n : ℕ) : ℤ) := by cases b <;> simp [exponent, start] <;> omega
  rw [← he, ← pow_mul, ← pow_mul, hf, ← zpow_natCast, ← zpow_natCast,
    ← zpow_add₀ hr, ← zpow_add₀ hr, h]

theorem sqrt_disc {q r : ℂ} (hq : q ≠ 0) (h1 : ‖q‖ < 1) (he : r^2 = q) :
    r ≠ 0 ∧ ‖r‖ < 1 := by
  refine ⟨fun hr => hq (by rw [← he, hr, zero_pow (by decide : 2 ≠ 0)]), ?_⟩
  rw [← he, norm_pow] at h1
  exact (pow_lt_one_iff_of_nonneg (norm_nonneg r) (by decide : 2 ≠ 0)).mp h1

theorem extract_at (f : L) (b : Bool) (d : ℕ) (hlo : AtLeast (exponent d b 0) f)
    (hp : ∀ i : ℤ, i % 2 ≠ (if b then 1 else 0) → f.coeff i = 0)
    {q r v : ℂ} (hr : r ≠ 0) (he : r^2 = q)
    (hs : HasSum (fun i : ℤ => (f.coeff i : ℂ) * r^i) v) :
    HasSum (fun n : ℕ => (f.coeff (exponent d b n) : ℂ) * q^n)
      (q^(d+11) * (if b then r else 1) * v) := by
  have hz (i : ℤ) (hi : i ∉ Set.range (exponent d b)) : (f.coeff i : ℂ) * r^i = 0 := by
    have hc : f.coeff i = 0 := by
      by_cases hl : i < exponent d b 0
      · exact hlo.coeff hl
      exact hp i fun h => hi (exponent_range d b i (le_of_not_gt hl) h)
    rw [hc, Rat.cast_zero, zero_mul]
  have ht := ((exponent_injective d b).hasSum_iff hz).mpr hs
  refine (ht.mul_left (q^(d+11) * (if b then r else 1))).congr_fun fun n => ?_
  rw [Function.comp_apply, mul_left_comm, exponent_mul d b q r hr he]

theorem extract (f : L) (b : Bool) (d : ℕ) (hlo : AtLeast (exponent d b 0) f)
    (hp : ∀ i : ℤ, i % 2 ≠ (if b then 1 else 0) → f.coeff i = 0)
    (hs : ∀ r : ℂ, r ≠ 0 → ‖r‖ < 1 → Summable (fun i : ℤ => (f.coeff i : ℂ) * r^i))
    (q r : ℂ) (hq : q ≠ 0) (h1 : ‖q‖ < 1) (he : r^2 = q) :
    HasSum (fun n : ℕ => (f.coeff (exponent d b n) : ℂ) * q^n)
      (q^(d+11) * (if b then r else 1) * (∑' i : ℤ, (f.coeff i : ℂ) * r^i)) := by
  obtain ⟨hr,hr'⟩ := sqrt_disc hq h1 he
  exact extract_at f b d hlo hp hr he (hs r hr hr').hasSum

theorem multiplier_continuous (a : ℕ → ℂ) (m : ℂ → ℂ)
    (hs : ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → HasSum (fun n => a n * q^n) (q^12 * m q))
    (i : Fin 4) : ContinuousOn m (sphere 0 (radius i)) := by
  have hz : ∀ n < 0, a n = 0 := fun _ hn => (Nat.not_lt_zero _ hn).elim
  have hc := (cut_analytic hz (fun q hn hr => (hs q hn hr).summable)).continuousOn
  have hsub : sphere (0 : ℂ) (radius i) ⊆ ball 0 1 := by
    intro q hq
    rw [mem_ball, dist_zero_right, sphere_norm hq]
    exact radius_lt i
  have ht := (hc.mono hsub).div (continuousOn_id.pow 12)
    (fun q hq => pow_ne_zero _ (sphere_ne hq))
  refine ht.congr fun q hq => ?_
  have he := cut_eq (sphere_ne hq) hz (hs q (sphere_ne hq)
    ((sphere_norm hq).trans_lt (radius_lt i)))
  change m q = cut a 0 q / q^12
  rw [he, pow_zero, div_one, mul_div_cancel_left₀ _ (pow_ne_zero 12 (sphere_ne hq))]

#print axioms exponent_injective
#print axioms exponent_range
#print axioms exponent_mul
#print axioms sqrt_disc
#print axioms extract_at
#print axioms extract
#print axioms multiplier_continuous

end DyadicNine.Arch
end

