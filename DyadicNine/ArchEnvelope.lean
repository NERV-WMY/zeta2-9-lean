module

public import DyadicNine.ArchBlocks
public import DyadicNine.ArchTruncate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Continuous upper envelopes for the transformed polynomial blocks.
The same polynomial factor occurs for all twelve blocks. Clipping
absorbs the omission of a single node from a Lagrange polynomial.
-/

@[expose] public noncomputable section
namespace DyadicNine.Arch

open DoubleParameter Finset Matrix MeasureTheory Real
set_option maxHeartbeats 800000

variable {d n : ℕ} {H : ℝ} {z : ℂ} {x : ℚ}

def logProduct (A : ℕ) (β : Fin d → ℂ) (z : ℂ) := ∑ k, clip A (z,β k)

def envelope (A : ℕ) (H : ℝ) (β : Fin d → ℂ) (z : ℂ) :=
  log ((d : ℝ) + 12) + (12*H + A + logProduct A β z)

theorem clip_section_continuous (A : ℕ) (w : ℂ) : Continuous (fun z => clip A (z,w)) :=
  (clip_continuous A).comp (continuous_id.prodMk continuous_const)

theorem envelope_continuous (A : ℕ) (H : ℝ) (β : Fin d → ℂ) :
    Continuous (envelope A H β) :=
  continuous_const.add (continuous_const.add
    (continuous_finsetSum _ fun k _ => clip_section_continuous A (β k)))

theorem clipped_product (A : ℕ) (β : Fin d → ℂ) (z : ℂ) (s : Finset (Fin d)) :
    ‖∏ k ∈ s, (z - β k)‖ ≤ exp (∑ k ∈ s, clip A (z,β k)) := by
  rw [norm_prod, Real.exp_sum]
  apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro k _
  rw [clip_exp]
  exact le_max_right _ _

theorem nodal_bound (A : ℕ) (hH : 0 ≤ H) (β : Fin d → ℂ) (z : ℂ) (i : Fin d) :
    ‖(nodal β i).eval z‖ ≤ exp (12*H + A + logProduct A β z) := by
  rw [nodal_eval]
  refine (clipped_product A β z _).trans (Real.exp_le_exp.mpr ?_)
  rw [logProduct, ← add_sum_erase _ _ (mem_univ i)]
  linarith [clip_lower A z (β i)]

theorem extra_bound (A : ℕ) (hH : 0 ≤ H) (β : Fin d → ℂ) (hz : ‖z‖ ≤ exp H) (i : Fin 12) :
    ‖(extraPoly β i).eval z‖ ≤ exp (12*H + A + logProduct A β z) := by
  rw [extraPoly, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, full_eval,
    norm_mul, norm_pow, exp_add]
  refine mul_le_mul ?_ (clipped_product A β z _) (norm_nonneg _) (exp_pos _).le
  refine (pow_le_pow_left₀ (norm_nonneg _) hz i.val).trans ?_
  rw [← exp_nat_mul, exp_le_exp]
  have hi : (i.val : ℝ) ≤ 12 := by exact_mod_cast i.isLt.le
  exact (mul_le_mul_of_nonneg_right hi hH).trans (le_add_of_nonneg_right (Nat.cast_nonneg A))

theorem extended_bound (A : ℕ) (hH : 0 ≤ H) (β : Fin d → ℂ) (hz : ‖z‖ ≤ exp H)
    (i : Fin (d+12)) :
    ‖(extended β i).eval z‖ ≤ exp (12*H + A + logProduct A β z) := by
  unfold extended
  cases finSumFinEquiv.symm i with
  | inl a => exact nodal_bound A hH β z a
  | inr b => exact extra_bound A hH β hz b

theorem sum_envelope (A : ℕ) (H : ℝ) (β : Fin d → ℂ) (z : ℂ) (hn : n ≤ d+12)
    (v g : Fin n → ℂ) (hv : ∀ i, ‖v i‖ ≤ 1)
    (hg : ∀ i, ‖g i‖ ≤ exp (12*H + A + logProduct A β z)) :
    ‖∑ i, v i * g i‖ ≤ exp (envelope A H β z) := by
  refine (norm_sum_le _ _).trans ?_
  have bound : ∀ i, ‖v i * g i‖ ≤ exp (12*H + A + logProduct A β z) := by
    intro i
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hv i)).trans (hg i)
  refine (sum_le_sum (fun i _ => bound i)).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, envelope, exp_add (log _),
    Real.exp_log (by positivity)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (exp_pos _).le

theorem power_bound (A : ℕ) (hH : 0 ≤ H) (β : Fin d → ℂ)
    (v : Vec d) (hv : ∀ j, ‖v j‖ ≤ 1) (z : ℂ) (hz : ‖z‖ ≤ exp H) (a : Family) :
    ‖power d (basisChange β *ᵥ v) a z‖ ≤ exp (envelope A H β z) := by
  cases a with
  | inl a =>
    rw [power_left]
    exact sum_envelope A H β z le_rfl _ _ (fun _ => hv _) (extended_bound A hH β hz)
  | inr a =>
    rw [power_right]
    exact sum_envelope A H β z (Nat.le_add_right d 12) _ _ (fun _ => hv _) (nodal_bound A hH β z)

theorem integral_envelope (D : Data x) (A : ℕ) (β : Fin d → ℂ) (i : Fin 4) :
    (∫ z, envelope A D.H β z ∂D.μ i) =
      log ((d : ℝ)+12) + (12*D.H + A + ∑ k, potential D A i (β k)) := by
  have := D.prob i
  have hi : ∀ k ∈ (univ : Finset (Fin d)), Integrable (fun z => clip A (z,β k)) (D.μ i) :=
    fun k _ => integral_on_ball D i (clip_section_continuous A (β k))
  have hs : Integrable (logProduct A β) (D.μ i) := integrable_finsetSum _ hi
  unfold envelope
  have hsum : Integrable (fun z => 12 * D.H + A + logProduct A β z) (D.μ i) :=
    (integrable_const _).add hs
  rw [integral_add (integrable_const _) hsum,
    integral_add (integrable_const _) hs]
  simp only [integral_const, probReal_univ, one_smul, logProduct, integral_finsetSum _ hi,
    potential]

#print axioms clip_section_continuous
#print axioms envelope_continuous
#print axioms clipped_product
#print axioms nodal_bound
#print axioms extra_bound
#print axioms extended_bound
#print axioms sum_envelope
#print axioms power_bound
#print axioms integral_envelope

end DyadicNine.Arch
end

