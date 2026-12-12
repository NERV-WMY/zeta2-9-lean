module

public import DyadicNine.ArchExterior
public import DyadicNine.ArchEnvelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Apply the leading coefficient inequality to each orthogonal direction
of the very same retained rational matrix. All vectors disappear before
integration over the nodes.
-/

@[expose] public noncomputable section
namespace DyadicNine.Arch

open DoubleParameter Retention Real Matrix Finset
set_option maxHeartbeats 1000000

variable {d : ℕ} {x : ℚ} {f : Column d → RowLabel}

def overhead (d A : ℕ) (H : ℝ) : ℝ := log ((d : ℝ)+12) + 13*H + A

def exponentCost (d : ℕ) (r : RowLabel) (i : Fin 4) : ℝ :=
  ((start d : ℤ) + (index r : ℝ)) * CircleCost.t i

def nodeCost (D : Data x) (A : ℕ) (β : Fin d → ℂ) (r : RowLabel) (i : Fin 4) : ℝ :=
  exponentCost d r i + overhead d A D.H + ∑ j, potential D A i (β j)

def embedded (d : ℕ) (x : ℚ) (f : Column d → RowLabel) : Matrix (Column d) (Column d) ℂ :=
  (Rat.castHom ℂ).mapMatrix (RowLabel.matrix d x f)

theorem embedded_det (d : ℕ) (x : ℚ) (f : Column d → RowLabel) :
    ‖(embedded d x f).det‖ = |((RowLabel.matrix d x f).det : ℝ)| := by
  rw [embedded, ← RingHom.map_det]
  change ‖((RowLabel.matrix d x f).det : ℂ)‖ = _
  rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]

theorem transformed (d : ℕ) (x : ℚ) (f : Column d → RowLabel) (β : Fin d → ℂ)
    (j : Column d) (v : Vec d) :
    (embedded d x f * basisChange β) j ⬝ᵥ v =
      complexRow d x (f j) ⬝ᵥ (basisChange β *ᵥ v) := by
  change ((embedded d x f * basisChange β) *ᵥ v) j =
    (embedded d x f *ᵥ (basisChange β *ᵥ v)) j
  rw [Matrix.mulVec_mulVec]

theorem row_bound (D : Data x) (A : ℕ) (hf : Certificate d x f) (β : Fin d → ℂ)
    (j : Column d) (v : Vec d) (hv : ∀ k, ‖v k‖ ≤ 1)
    (hzero : ∀ l, position d l < position d j → (embedded d x f * basisChange β) l ⬝ᵥ v = 0)
    (i : Fin 4) :
    ‖(embedded d x f * basisChange β) j ⬝ᵥ v‖ ≤ exp (nodeCost D A β (f j) i) := by
  have hz := preceding hf j (basisChange β *ᵥ v)
    (fun l hl => (transformed d x f β l v).symm.trans (hzero l hl))
  have hv' : RowLabel.Valid d (offset (block (f j)) (index (f j))) := by
    rw [offset_index]
    exact hf.valid j
  have he := D.leading d _ _ _ i _ hv' hz (envelope_continuous A D.H β)
    (power_bound A D.H_nonneg β v hv)
  rw [coeff_index, integral_envelope] at he
  rw [transformed, nodeCost, exponentCost, overhead]
  convert he using 2
  ring

theorem nodes (D : Data x) (A : ℕ) (hf : Certificate d x f)
    (c : Column d → Fin 4) (β : Fin d → ℂ) (hb : Function.Injective β) :
    log |((RowLabel.matrix d x f).det : ℝ)| ≤
      ∑ j, nodeCost D A β (f j) (c j) - 6 * pairSum β := by
  obtain ⟨v,hv,hz,hd⟩ := exterior (position d) (embedded d x f * basisChange β)
  have ht := prod_le_prod₀ (s := univ) (fun _ _ => norm_nonneg _)
    (fun j _ => row_bound D A hf β j (v j) (hv j) (hz j) (c j))
  rw [← hd, det_mul, norm_mul, embedded_det, volume β hb, ← Real.exp_sum] at ht
  have hp : 0 < |((RowLabel.matrix d x f).det : ℝ)| :=
    abs_pos.mpr (Rat.cast_ne_zero.mpr hf.det_ne)
  rw [Real.log_le_iff_le_exp hp, Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]
  exact ht

#print axioms embedded_det
#print axioms transformed
#print axioms row_bound
#print axioms nodes

end DyadicNine.Arch
end

