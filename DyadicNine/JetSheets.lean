module

public import DyadicNine.JetRealize
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Three forcing equations give both projected obstructions and
the differential evaluation on the difference of the companion sheets.
-/

@[expose] public noncomputable section
open Module Polynomial Differential

namespace DyadicNine.JetSheets

variable {K E L : Type*} [Field K] [Field E] [Field L]
  [Algebra K E] [Algebra K L]

theorem half_deriv (θ : Derivation ℤ L L) (t : L) :
    θ (t/2) = θ t / 2 := by
  rw [Derivation.leibniz_div_const _ _ _ (show θ 2 = 0 from θ.map_natCast 2),
    smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem half_difference (θ : Derivation ℤ L L) (p m : L) (n : ℕ) :
    θ^[n] ((p - m) / 2) = (θ^[n] p - θ^[n] m) / 2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, half_deriv, map_sub,
      Function.iterate_succ_apply', Function.iterate_succ_apply']

variable {σ₀ σ₁ σ₂ : E →ₐ[K] L} {θ : Derivation ℤ L L}
  {B H S P M R : L} {g : E}

/-- The first, plus and minus sheets in this order. -/
structure Equations (σ₀ σ₁ σ₂ : E →ₐ[K] L) (θ : Derivation ℤ L L)
    (B H S P M R : L) (g : E) : Prop where
  first : σ₀ g = B * H^9 / (Nat.factorial 8) * θ^[9] S
  plus : σ₁ g = B * H^9 / (Nat.factorial 8) * ((R - θ^[9] P) / 2)
  minus : σ₂ g = B * H^9 / (Nat.factorial 8) * ((R - θ^[9] M) / 2)

theorem Equations.companion (h : Equations σ₀ σ₁ σ₂ θ B H S P M R g) :
    (σ₂.toLinearMap - σ₁.toLinearMap) g =
      B * H^9 / (Nat.factorial 8) * θ^[9] ((P-M)/2) := by
  change σ₂ g - σ₁ g = _
  rw [h.minus, h.plus, half_difference]
  ring

variable [CharZero K] [CharZero L] [FiniteDimensional K E]

omit [CharZero L] in
theorem normalized_trace (hdim : finrank K E = 3)
    (hi : Function.Injective ![σ₀, σ₁, σ₂]) (g : E) :
    σ₀ (algebraMap K E (Algebra.normalizedTrace K E g)) = (σ₀ g + σ₁ g + σ₂ g) / 3 := by
  have h := TraceRank.trace_eq_sum_three hdim hi g
  rw [Fin.sum_univ_three] at h
  change algebraMap K L (Algebra.trace K E g) = σ₀ g + σ₁ g + σ₂ g at h
  rw [σ₀.commutes, Algebra.normalizedTrace_eq_of_finiteDimensional_apply, smul_eq_mul,
    hdim, map_mul, map_inv₀, map_natCast, h, Nat.cast_ofNat, div_eq_mul_inv, mul_comm]

theorem Equations.trace_identity (h : Equations σ₀ σ₁ σ₂ θ B H S P M R g)
    (hdim : finrank K E = 3) (hi : Function.Injective ![σ₀, σ₁, σ₂])
    (hb : B ≠ 0) (hh : H ≠ 0) :
    3 * (Nat.factorial 8 : L) *
        (σ₀ (algebraMap K E (Algebra.normalizedTrace K E g)) / (B * H^9)) -
      θ^[9] S + (θ^[9] P + θ^[9] M)/2 = R := by
  have hn : (Nat.factorial 8 : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 8)
  rw [normalized_trace hdim hi, h.first, h.plus, h.minus]
  field_simp
  ring

theorem Equations.obstructions (h : Equations σ₀ σ₁ σ₂ θ B H S P M R g)
    (hdim : finrank K E = 3) (hi : Function.Injective ![σ₀, σ₁, σ₂])
    (hb : B ≠ 0) (hh : H ≠ 0) (hn : ∀ t, θ t ≠ R) :
    (∀ t, θ t ≠ σ₀ (algebraMap K E (Algebra.normalizedTrace K E g)) / (B * H^9)) ∧
    (∀ t, θ t ≠ σ₀ (g - algebraMap K E (Algebra.normalizedTrace K E g)) / (B * H^9)) := by
  let D : L := 3 * (Nat.factorial 8 : L)
  have hd : θ D = 0 := by
    unfold D
    rw [Derivation.leibniz, θ.map_natCast, show θ 3 = 0 from θ.map_natCast 3,
      smul_zero, smul_zero, add_zero]
  have he (x : L) : θ (θ^[8] x) = θ^[9] x := (Function.iterate_succ_apply' θ 8 x).symm
  have h₀ : ∀ t, θ t ≠ σ₀ (algebraMap K E (Algebra.normalizedTrace K E g)) / (B * H^9) := by
    intro t ht
    apply hn (D*t - θ^[8] S + (θ^[8] P + θ^[8] M)/2)
    rw [map_add, map_sub, Derivation.leibniz, ht, hd, smul_zero, add_zero, smul_eq_mul,
      he, half_deriv, map_add, he, he]
    exact h.trace_identity hdim hi hb hh
  refine ⟨h₀, fun t ht => ?_⟩
  apply h₀ (θ^[8] S / (Nat.factorial 8 : L) - t)
  rw [map_sub, Derivation.leibniz_div_const _ _ _ (θ.map_natCast _),
    smul_eq_mul, he, ht, map_sub, h.first]
  have hf : (Nat.factorial 8 : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 8)
  field_simp
  ring

#print axioms half_deriv
#print axioms half_difference
#print axioms Equations.companion
#print axioms normalized_trace
#print axioms Equations.trace_identity
#print axioms Equations.obstructions

end DyadicNine.JetSheets
end
