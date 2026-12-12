module

public import DyadicNine.InverseSheets
public import DyadicNine.InverseInterpolation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
One cubic correction per jet. Its two image formulas have opposite
signs on the dual sheets, as required by the odd projection.
-/

@[expose] public noncomputable section
namespace DyadicNine.DoubleParameter

open LevelTwo LaurentSign Ramanujan Polynomial FiniteTrace TraceExpansion SourceRows
local notation "L" => LaurentSeries ℚ
local notation "ξ" => AdjoinRoot.root (CubicCover.cover J)
local instance charEE : CharZero E :=
  charZero_of_injective_algebraMap (algebraMap base E).injective
set_option synthInstance.maxHeartbeats 175000
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

def sourcePart (d : ℕ) (s : Bool) (p : ℚ[X]) : L :=
  ∑ l ∈ p.support, p.coeff l • row d s l

theorem source_first (d : ℕ) (p : ℚ[X]) :
    sourcePart d false p = highPart d p / 2 := by
  rw [sourcePart, highPart, Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [LaurentSeries.algebraMap_apply, mul_div_assoc, HahnSeries.C_mul_eq_smul]
  rfl

theorem source_second (d : ℕ) (p : ℚ[X]) :
    sourcePart d true p = (σ₁ (lowPart d p) - σ₂ (lowPart d p)) / 2 := by
  rw [sourcePart, image_lowPart, image_lowPart, ← swap, root₁,
    ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [odd_eq_low, ← mul_sub, mul_div_assoc, LaurentSeries.algebraMap_apply,
    HahnSeries.C_mul_eq_smul]

def correction (d : ℕ) (p : ℚ[X]) (u : E) : E := (lowPart d p - u) / 2

theorem upper_correction (d : ℕ) (p : ℚ[X]) {u : E} (hu : Upper ξ (2*(d+12)) u) :
    Upper ξ (2*(d+12)) (correction d p u) := by
  have h := Upper.rat ξ ((2:ℚ)⁻¹)
  rw [map_inv₀, map_ofNat] at h
  rw [correction, div_eq_mul_inv, mul_comm _ ((2:E)⁻¹)]
  exact h.mul_left ((upper_lowPart d p).sub hu)

theorem lower_half {n : ℤ} {f : L} (h : AtLeast n f) : AtLeast n (f/2) :=
  h.div_nat (n := 2) (by decide)

theorem first_correction {r : L} {d : ℕ} {p : ℚ[X]} {u : E} {n : ℤ}
    (h : AtLeast n (2*r - (aeval (dbl j) p - σ₀ u))) :
    AtLeast n (r - σ₀ (correction d p u) - sourcePart d false p) := by
  rw [eval_split d] at h
  rw [source_first, correction, map_div₀, map_ofNat, map_sub]
  convert lower_half h using 1
  have h₂ : (2:L) ≠ 0 := (exactOrder_nat (n := 2) (by decide)).ne
  field_simp
  ring

theorem second_correction {r : L} (d : ℕ) (p : ℚ[X]) {u : E} {n : ℤ}
    (h : AtLeast n (2*r - (σ₁ u - σ₂ u))) :
    AtLeast n (r - (σ₂ (correction d p u) - σ₁ (correction d p u)) -
      sourcePart d true p) := by
  rw [source_second, correction, map_div₀, map_div₀, map_ofNat, map_ofNat, map_sub, map_sub]
  convert lower_half h using 1
  have h₂ : (2:L) ≠ 0 := (exactOrder_nat (n := 2) (by decide)).ne
  field_simp
  ring

variable {b : ℕ → ℚ} {s : ℚ}

theorem eliminate (h : Expansion s b) (d : ℕ) (i : Fin 9) (k : Fin d) :
    ∃ w : AlgebraicIndex d → ℚ,
      AtLeast (18*(d:ℤ)+218) (row₀ s (column d (.inr (i,k))) -
        ∑ a, w a • row₀ s (column d (.inl a)) -
        sourcePart d false (jetSource b (cutoff d) i.val k.val)) ∧
      AtLeast (18*(d:ℤ)+218) (row₁ s (column d (.inr (i,k))) -
        ∑ a, w a • row₁ s (column d (.inl a)) -
        sourcePart d true (jetSource b (cutoff d) i.val k.val)) := by
  let p := jetSource b (cutoff d) i.val k.val
  let u := invColumn b (cutoff d) i.val k.val
  have h₀ : AtLeast (18*(d:ℤ)+218)
      (2*row₀ s (column d (.inr (i,k))) - (aeval (dbl j) p - σ₀ u)) := by
    unfold u
    rw [image_invColumn, root₀]
    exact first_error h d i k
  have h₁ : AtLeast (18*(d:ℤ)+218)
      (2*row₁ s (column d (.inr (i,k))) - (σ₁ u - σ₂ u)) := by
    unfold u
    rw [image_invColumn, image_invColumn, ← swap, root₁]
    exact second_error h d i k
  have f := first_correction (d := d) h₀
  have g := second_correction d p h₁
  have hl : AtLeast (2*start d) (σ₀ (correction d p u)) := by
    have hh : AtLeast (2*start d) (sourcePart d false p) := by
      rw [source_first]
      exact (lower_half (lower_highPart d p)).mono (by unfold start; omega)
    have hr := (lower_row₀_column s (.inr (i,k))).sub hh
    convert hr.sub (f.mono (by unfold start; omega)) using 1
    ring
  obtain ⟨w, hw⟩ := interpolate
    (upper_correction d p (upper_invColumn b (cutoff d) d i k)) hl
  rw [← hw, image₀_sum d s] at f
  rw [← hw, image₁_sum d s] at g
  exact ⟨w, f, g⟩

#print axioms source_first
#print axioms source_second
#print axioms upper_correction
#print axioms lower_half
#print axioms first_correction
#print axioms second_correction
#print axioms eliminate

end DyadicNine.DoubleParameter
end
