module

public import Mathlib.FieldTheory.NormalizedTrace
public import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
A cubic differential extension is generated as a differential vector space
by any element outside the base field with nonzero trace, provided there is
no nontrivial logarithmic derivative descending to the base field.
Two companion embeddings interchanged by a symmetry give this rigidity.
-/

open Module Differential

@[expose] public noncomputable section
namespace DyadicNine.TraceRank

variable {K E L : Type*} [Field K] [Field E] [Field L] [Algebra K E]

section Rank

/-- The functional separates the first vector, and the quotient separates the other two. -/
theorem independent_three (τ : E →ₗ[K] K) {y w v : E}
    (hy : τ y = 1) (hw : τ w = 0) (hv : τ v = 0) (hw0 : w ≠ 0)
    (hvw : v / w ∉ (algebraMap K E).range) :
    LinearIndependent K ![y, w, v] := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro g hg i
  rw [Fin.sum_univ_three] at hg
  change g 0 • y + g 1 • w + g 2 • v = 0 at hg
  have h₀ : g 0 = 0 := by
    have h := congrArg τ hg
    simpa only [map_add, map_smul, hy, hw, hv, smul_eq_mul, mul_one, mul_zero,
      add_zero, map_zero] using h
  rw [h₀, zero_smul, zero_add] at hg
  have h₂ : g 2 = 0 := by
    by_contra hc
    have hc' : algebraMap K E (g 2) ≠ 0 :=
      (map_eq_zero_iff _ (algebraMap K E).injective).not.mpr hc
    apply hvw
    refine ⟨-(g 1) / g 2, ?_⟩
    rw [map_div₀, map_neg, div_eq_div_iff hc' hw0]
    simp only [Algebra.smul_def] at hg
    linear_combination -hg
  rw [h₂, zero_smul, add_zero] at hg
  have h₁ := (smul_eq_zero_iff_left hw0).mp hg
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

variable [Differential K] [Differential E]

/-- A stable subspace containing an element with both projections nonzero is full.
The functional may be any nonzero scalar normalization of the trace that commutes
with differentiation. Rigidity already implies that all constants descend. -/
theorem eq_top_of_rigidity (hdim : finrank K E = 3)
    (τ : E →ₗ[K] K) (h₁ : τ 1 ≠ 0) (hτ : ∀ z : E, τ z′ = (τ z)′)
    (hrig : ∀ w : E, w ≠ 0 → w′ / w ∈ (algebraMap K E).range →
      w ∈ (algebraMap K E).range)
    (U : Submodule K E) (hs : ∀ z : E, z ∈ U → z′ ∈ U)
    {e : E} (he : e ∈ U) (hte : τ e ≠ 0) (hne : e ∉ (algebraMap K E).range) :
    U = ⊤ := by
  let y := (τ e)⁻¹ • e
  have hy : y ∈ U := U.smul_mem _ he
  have hty : τ y = 1 := by
    rw [show y = (τ e)⁻¹ • e from rfl, map_smul, smul_eq_mul, inv_mul_cancel₀ hte]
  have hyn : y ∉ (algebraMap K E).range := by
    rintro ⟨k, hk⟩
    apply hne
    refine ⟨τ e * k, ?_⟩
    rw [map_mul, hk, ← Algebra.smul_def]
    exact smul_inv_smul₀ hte e
  have hy0 : y ≠ 0 := fun h => hyn ⟨0, by rw [h, map_zero]⟩
  have hw0 : y′ ≠ 0 := by
    intro h
    exact hyn (hrig y hy0 ⟨0, by rw [h, zero_div, map_zero]⟩)
  have htw : τ y′ = 0 := by rw [hτ, hty, Derivation.map_one_eq_zero]
  have htv : τ (y′)′ = 0 := by rw [hτ, htw, map_zero]
  have hlog : (y′)′ / y′ ∉ (algebraMap K E).range := by
    intro h
    obtain ⟨k, hk⟩ := hrig y′ hw0 h
    have hz : k * τ 1 = 0 := by
      rw [← smul_eq_mul, ← map_smul, Algebra.smul_def, mul_one, hk, htw]
    have hk0 := (mul_eq_zero.mp hz).resolve_right h₁
    exact hw0 (by rw [← hk, hk0, map_zero])
  have hli := independent_three τ hty htw htv hw0 hlog
  have hcard : Fintype.card (Fin 3) = finrank K E := by rw [Fintype.card_fin, hdim]
  apply top_unique
  rw [← hli.span_eq_top_of_card_eq_finrank hcard]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact hy
  · exact hs y hy
  · exact hs _ (hs y hy)

end Rank

section Companions

variable [Algebra K L]

/-- A proper equalizer in a prime-degree field extension is the base field. -/
theorem mem_range_of_equal_embeddings (hp : (finrank K E).Prime)
    {σ ρ : E →ₐ[K] L} (hne : σ ≠ ρ) {w : E} (hw : σ w = ρ w) :
    w ∈ (algebraMap K E).range := by
  have h := (Subalgebra.isSimpleOrder_of_finrank_prime K E hp).eq_bot_or_eq_top
    (AlgHom.equalizer σ ρ)
  have hb := h.resolve_right (fun ht => hne (AlgHom.equalizer_eq_top.mp ht))
  have hm := (AlgHom.mem_equalizer σ ρ w).mpr hw
  rw [hb] at hm
  exact hm

/-- It suffices for the symmetry to fix the first image and send the second to the third. -/
theorem companions_injective {σ₀ σ₁ σ₂ : E →ₐ[K] L} (h₁₂ : σ₁ ≠ σ₂)
    (s : L →+* L) (hfix : ∀ x : E, s (σ₀ x) = σ₀ x)
    (hswap : ∀ x : E, s (σ₁ x) = σ₂ x) :
    Function.Injective ![σ₀, σ₁, σ₂] := by
  have h₀₁ : σ₀ ≠ σ₁ := by
    intro h
    apply h₁₂
    ext x
    rw [← hswap, ← h, hfix]
  have h₀₂ : σ₀ ≠ σ₂ := by
    intro h
    apply h₀₁
    ext x
    apply s.injective
    rw [hfix, hswap, h]
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact (h₀₁ hij).elim
  · exact (h₀₂ hij).elim
  · exact (h₀₁ hij.symm).elim
  · rfl
  · exact (h₁₂ hij).elim
  · exact (h₀₂ hij.symm).elim
  · exact (h₁₂ hij.symm).elim
  · rfl

variable [CharZero K]

/-- Three distinct embeddings exhaust the conjugates after passing to an algebraic closure. -/
theorem trace_eq_sum_three (hdim : finrank K E = 3) {σ : Fin 3 → E →ₐ[K] L}
    (hi : Function.Injective σ) (x : E) :
    algebraMap K L (Algebra.trace K E x) = ∑ i, σ i x := by
  have : FiniteDimensional K E := .of_finrank_pos (by rw [hdim]; decide)
  let f := IsScalarTower.toAlgHom K L (AlgebraicClosure L)
  let g : Fin 3 → (E →ₐ[K] AlgebraicClosure L) := fun i => f.comp (σ i)
  have hg : Function.Bijective g := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun _ _ h => hi ((AlgHom.cancel_left f.injective).mp h), ?_⟩
    rw [Fintype.card_fin, AlgHom.card, hdim]
  apply (show Function.Injective f from f.injective)
  rw [f.commutes, trace_eq_sum_embeddings, map_sum]
  exact (Fintype.sum_equiv (Equiv.ofBijective g hg)
    (fun i => f (σ i x)) (fun ρ => ρ x) (fun _ => rfl)).symm

variable [Differential K] [Differential E] [Differential L]
  [DifferentialAlgebra K E] [DifferentialAlgebra K L]

/-- Logarithmic rigidity follows because the companion ratio is fixed by the symmetry. -/
theorem rigidity_of_companions (hp : (finrank K E).Prime)
    {σ₀ σ₁ σ₂ : E →ₐ[K] L} (h₁₂ : σ₁ ≠ σ₂)
    (s : L →+* L) (hfix : ∀ x : E, s (σ₀ x) = σ₀ x)
    (hswap : ∀ x : E, s (σ₁ x) = σ₂ x)
    (hc : ∀ z : L, z′ = 0 → s z = z)
    (w : E) (hw : w ≠ 0) (hlog : w′ / w ∈ (algebraMap K E).range) :
    w ∈ (algebraMap K E).range := by
  have : FiniteDimensional K E := .of_finrank_pos hp.pos
  obtain ⟨a, ha⟩ := hlog
  have hder (σ : E →ₐ[K] L) : (σ w)′ = algebraMap K L a * σ w := by
    rw [← algHom_deriv' σ σ.injective, ← σ.commutes, ← map_mul, ha, div_mul_cancel₀ _ hw]
  have hr : (σ₁ w / σ₀ w)′ = 0 := by
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, hder, hder]
    ring
  have hs := hc _ hr
  rw [map_div₀, hswap, hfix] at hs
  have h₀ : σ₀ w ≠ 0 := (map_eq_zero_iff _ σ₀.injective).not.mpr hw
  exact mem_range_of_equal_embeddings hp h₁₂ ((div_left_inj₀ h₀).mp hs.symm)

theorem trace_deriv (hdim : finrank K E = 3) {σ : Fin 3 → E →ₐ[K] L}
    (hi : Function.Injective σ) (x : E) :
    Algebra.trace K E x′ = (Algebra.trace K E x)′ := by
  have : FiniteDimensional K E := .of_finrank_pos (by rw [hdim]; decide)
  apply (algebraMap K L).injective
  rw [← deriv_algebraMap, trace_eq_sum_three hdim hi, trace_eq_sum_three hdim hi, map_sum]
  exact Finset.sum_congr rfl fun i _ => algHom_deriv' (σ i) (σ i).injective x

variable [FiniteDimensional K E]

theorem normalizedTrace_deriv (hdim : finrank K E = 3) {σ : Fin 3 → E →ₐ[K] L}
    (hi : Function.Injective σ) (x : E) :
    Algebra.normalizedTrace K E x′ = (Algebra.normalizedTrace K E x)′ := by
  rw [Algebra.normalizedTrace_eq_of_finiteDimensional_apply,
    Algebra.normalizedTrace_eq_of_finiteDimensional_apply, smul_eq_mul, smul_eq_mul,
    Derivation.leibniz, Derivation.leibniz_inv, Derivation.map_natCast, smul_zero,
    smul_zero, add_zero, smul_eq_mul, trace_deriv hdim hi]

/-- The cubic trace-rank conclusion for the three formal branches. -/
theorem eq_top_of_companions (hdim : finrank K E = 3)
    {σ₀ σ₁ σ₂ : E →ₐ[K] L} (h₁₂ : σ₁ ≠ σ₂)
    (s : L →+* L) (hfix : ∀ x : E, s (σ₀ x) = σ₀ x)
    (hswap : ∀ x : E, s (σ₁ x) = σ₂ x)
    (hc : ∀ z : L, z′ = 0 → s z = z)
    (U : Submodule K E) (hs : ∀ z : E, z ∈ U → z′ ∈ U)
    {e : E} (he : e ∈ U) (hte : Algebra.normalizedTrace K E e ≠ 0)
    (hne : e ∉ (algebraMap K E).range) : U = ⊤ := by
  have hp : (finrank K E).Prime := by rw [hdim]; decide
  have h₁ : Algebra.normalizedTrace K E 1 = 1 := by
    simpa only [map_one] using Algebra.normalizedTrace_algebraMap_apply_eq_self K E 1
  exact eq_top_of_rigidity hdim (Algebra.normalizedTrace K E) (h₁ ▸ one_ne_zero)
    (normalizedTrace_deriv hdim (companions_injective h₁₂ s hfix hswap))
    (rigidity_of_companions hp h₁₂ s hfix hswap hc) U hs he hte hne

end Companions

#print axioms independent_three
#print axioms eq_top_of_rigidity
#print axioms mem_range_of_equal_embeddings
#print axioms companions_injective
#print axioms trace_eq_sum_three
#print axioms rigidity_of_companions
#print axioms trace_deriv
#print axioms normalizedTrace_deriv
#print axioms eq_top_of_companions

end DyadicNine.TraceRank
end
