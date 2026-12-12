module

public import DyadicNine.JetConnection
public import DyadicNine.JetSpan
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Evaluation of the polynomial model on the formal logarithmic jets.
The factorial in the scale accounts for divided powers of the logarithm.
-/

@[expose] public noncomputable section

open Polynomial Differential

namespace DyadicNine.JetConnection

variable {K L : Type*} [Field K] [Field L]

def denom (n : ℕ) := n.factorial * (8 : ℕ).descFactorial n

def scale (B H : L) (n : ℕ) : L := B * H ^ n / (denom n : L)

theorem denom_pos {n : ℕ} (hn : n ≤ 8) : 0 < denom n :=
  Nat.mul_pos (Nat.factorial_pos n) (Nat.descFactorial_pos.mpr hn)

theorem scale_zero (B H : L) : scale B H 0 = B := by simp [scale, denom]

theorem scale_succ [CharZero L] (B H : L) {n : ℕ} (hn : n < 8) :
    scale B H (n+1) * (((n:L)+1) * (8 - n)) = H * scale B H n := by
  have h₁ : (denom (n+1) : L) ≠ 0 := Nat.cast_ne_zero.mpr (denom_pos hn).ne'
  have h₀ : (denom n : L) ≠ 0 := Nat.cast_ne_zero.mpr (denom_pos hn.le).ne'
  have he : (denom (n+1) : L) = (denom n : L) * (((n:L)+1)*(8-n)) := by
    unfold denom
    rw [Nat.factorial_succ, Nat.descFactorial_succ]
    simp only [Nat.cast_mul, Nat.cast_succ, Nat.cast_sub hn.le]
    ring
  unfold scale
  field_simp
  rw [he, pow_succ]
  ring

section Weights
variable [Differential L] {H B b h : L}

theorem deriv_pow (hH : H′ = h * H) (n : ℕ) :
    (H^n)′ = n * h * H^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Derivation.leibniz, ih, hH, smul_eq_mul, smul_eq_mul, Nat.cast_succ]
    ring

theorem deriv_scale (hB : B′ = b * B) (hH : H′ = h * H) (n : ℕ) :
    (scale B H n)′ = (b + n*h) * scale B H n := by
  unfold scale
  rw [Derivation.leibniz_div_const _ _ _ (Derivation.map_natCast _ _),
    smul_eq_mul, Derivation.leibniz, hB, deriv_pow hH, smul_eq_mul, smul_eq_mul,
    div_eq_mul_inv]
  ring

end Weights

variable [Algebra K L]

def jet (B H z : L) (n : ℕ) : K[X] →ₗ[K] L :=
  scale B H n • ((aeval z).toLinearMap.comp (derivative ^ n))

theorem jet_apply (B H z : L) (n : ℕ) (p : K[X]) :
    jet B H z n p = scale B H n * aeval z (derivative^[n] p) := by
  simp only [jet, LinearMap.smul_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    pow_apply_eq_iterate, smul_eq_mul]

theorem jet_zero (B H z : L) (p : K[X]) : jet B H z 0 p = B * aeval z p := by
  rw [jet_apply, scale_zero, Function.iterate_zero_apply]

theorem jet_zero_ne_zero {B z : L} (H : L) (hb : B ≠ 0) (ht : Transcendental K z)
    {p : K[X]} (hp : p ≠ 0) : jet B H z 0 p ≠ 0 := by
  rw [jet_zero]
  exact mul_ne_zero hb (fun he => hp ((transcendental_iff_injective.mp ht)
    (he.trans (map_zero _).symm)))

def evaluate (B H z : L) : degreeLT K 9 →ₗ[K] (Fin 9 → L) :=
  LinearMap.pi fun i => (jet B H z i.val).comp (degreeLT K 9).subtype

theorem evaluate_apply (B H z : L) (p : degreeLT K 9) (i : Fin 9) :
    evaluate B H z p i = jet B H z i.val p.val := rfl

variable [Differential K] [Differential L] [DifferentialAlgebra K L]
  {B H z : L} {a c : K}

theorem jet_act_zero (hz : z′ = algebraMap K L c + algebraMap K L a * z - z^2)
    (hb : B′ = 8 * z * B) (H : L) (p : K[X]) :
    jet B H z 0 (act a c p) = (jet B H z 0 p)′ := by
  rw [jet_zero, jet_zero, eval_act hz, Derivation.leibniz, hb, smul_eq_mul, smul_eq_mul]
  ring

theorem jet_act_succ [CharZero L]
    (hz : z′ = algebraMap K L c + algebraMap K L a * z - z^2)
    (hb : B′ = 8 * z * B) (hh : H′ = (algebraMap K L a - 2*z) * H)
    (p : K[X]) {n : ℕ} (hn : n < 8) :
    jet B H z (n+1) (act a c p) = (jet B H z (n+1) p)′ + H * jet B H z n p := by
  simp only [jet_apply]
  rw [eval_iterate_act hz, Derivation.leibniz, deriv_scale hb hh, smul_eq_mul, smul_eq_mul,
    Nat.cast_succ, ← mul_assoc H, ← scale_succ B H hn]
  ring

theorem step_evaluate [CharZero L]
    (hz : z′ = algebraMap K L c + algebraMap K L a * z - z^2)
    (hb : B′ = 8 * z * B) (hh : H′ = (algebraMap K L a - 2*z) * H)
    (θ : Derivation ℤ L L) (hδ : ∀ x : L, x′ = H * θ x) (p : degreeLT K 9) :
    evaluate B H z (onJets a c p) = H • JetSpan.step θ (evaluate B H z p) := by
  ext i
  rw [Pi.smul_apply, smul_eq_mul, JetSpan.step, JetSpan.shift]
  simp only [evaluate_apply, onJets]
  rcases i with ⟨_ | n, hi⟩
  · simp only [jet_act_zero hz hb, hδ, dite_eq_right (Nat.not_lt_zero 0), add_zero]
  · simp only [jet_act_succ hz hb hh _ (show n < 8 by omega), hδ,
      dite_eq_left (Nat.succ_pos n), Nat.add_sub_cancel, mul_add]

/-- The polynomial connection has no proper nonzero differential subspace. -/
theorem simple [CharZero L]
    (hz : z′ = algebraMap K L c + algebraMap K L a * z - z^2)
    (hb : B′ = 8 * z * B) (hh : H′ = (algebraMap K L a - 2*z) * H)
    (θ : Derivation ℤ L L) (hδ : ∀ x : L, x′ = H * θ x) (hn : ∀ x, θ x ≠ 1)
    (ht : Transcendental K z) (hb0 : B ≠ 0) (hh0 : H ≠ 0)
    (U : Submodule K (degreeLT K 9)) (hu : ∀ p ∈ U, onJets a c p ∈ U)
    (hu0 : ∃ p ∈ U, p ≠ 0) : U = ⊤ := by
  let e := degreeLTEquiv K 9
  let Q := (evaluate B H z).comp e.symm.toLinearMap
  have he (p : degreeLT K 9) : Q (e p) = evaluate B H z p := by
    change evaluate _ _ _ (e.symm (e p)) = _
    rw [e.symm_apply_apply]
  have hm : U.map e.toLinearMap = ⊤ := by
    apply JetSpan.full_projection θ hn (by decide : 0 < 9) Q
    · rintro _ ⟨p, hp, rfl⟩
      refine ⟨H⁻¹, e (onJets a c p), ⟨_, hu p hp, rfl⟩, ?_⟩
      change JetSpan.step θ (Q (e p)) = _
      rw [he, he, step_evaluate hz hb hh θ hδ, inv_smul_smul₀ hh0]
    · obtain ⟨p, hp, hp0⟩ := hu0
      refine ⟨e p, ⟨p, hp, rfl⟩, ?_⟩
      rw [he, evaluate_apply]
      exact jet_zero_ne_zero H hb0 ht (fun h => hp0 (Subtype.ext h))
  apply eq_top_iff.mpr
  intro p _
  have hp : e p ∈ U.map e.toLinearMap := by rw [hm]; exact Submodule.mem_top
  obtain ⟨q, hq, heq⟩ := hp
  exact (e.injective heq) ▸ hq

#print axioms denom_pos
#print axioms scale_zero
#print axioms scale_succ
#print axioms deriv_pow
#print axioms deriv_scale
#print axioms jet_apply
#print axioms jet_zero
#print axioms jet_zero_ne_zero
#print axioms evaluate_apply
#print axioms jet_act_zero
#print axioms jet_act_succ
#print axioms step_evaluate
#print axioms simple

end DyadicNine.JetConnection
end
