module

public import DyadicNine.TraceRank
public import Mathlib.LinearAlgebra.Prod
import Mathlib.FieldTheory.Perfect

/-!
If one of the two projected maps on E vanishes on the fiber over zero in
a stable subspace of E × V, it gives a differential graph on V.
Excluding both graphs gives full rank without a choice of cyclic operator.
-/

open Module Differential

@[expose] public noncomputable section
namespace DyadicNine.TraceGraph

variable {K E L V : Type*} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]
  [AddCommGroup V] [Module K V]

section Linear

variable (U : Submodule K (E × V))

theorem map_snd_eq_top_iff :
    U.map (LinearMap.snd K E V) = ⊤ ↔ ∀ p : V, ∃ e : E, (e, p) ∈ U := by
  constructor
  · intro h p
    have hp : p ∈ U.map (LinearMap.snd K E V) := by rw [h]; exact Submodule.mem_top
    obtain ⟨⟨e, q⟩, he, heq⟩ := hp
    change q = p at heq
    exact ⟨e, heq ▸ he⟩
  · intro h
    apply top_unique
    intro p _
    obtain ⟨e, he⟩ := h p
    exact ⟨(e, p), he, rfl⟩

/-- A linear map that kills the fiber at zero has a well-defined value on every lift. -/
theorem descends (hproj : ∀ p : V, ∃ e : E, (e, p) ∈ U) (φ : E →ₗ[K] L)
    (hz : ∀ e : E, (e, (0 : V)) ∈ U → φ e = 0) :
    ∃ ℓ : V →ₗ[K] L, ∀ (e : E) (p : V), (e, p) ∈ U → ℓ p = φ e := by
  choose t ht using hproj
  have h (e : E) (p : V) (he : (e, p) ∈ U) : φ (t p) = φ e := by
    have hd := U.sub_mem (ht p) he
    change (t p - e, p - p) ∈ U at hd
    rw [sub_self] at hd
    rw [← sub_eq_zero, ← map_sub]
    exact hz _ hd
  let ℓ : V →ₗ[K] L := {
    toFun := fun p => φ (t p)
    map_add' := fun p q => by
      rw [← map_add]
      exact h _ _ (U.add_mem (ht p) (ht q))
    map_smul' := fun c p => by
      change φ (t (c • p)) = c • φ (t p)
      rw [← map_smul]
      exact h _ _ (U.smul_mem c (ht p)) }
  exact ⟨ℓ, h⟩

theorem eq_top_of_fiber (hproj : ∀ p : V, ∃ e : E, (e, p) ∈ U)
    (hfull : U.comap (LinearMap.inl K E V) = ⊤) : U = ⊤ := by
  apply top_unique
  rintro ⟨e, p⟩ _
  obtain ⟨a, ha⟩ := hproj p
  have hd : e - a ∈ U.comap (LinearMap.inl K E V) := by
    rw [hfull]
    exact Submodule.mem_top
  have he := U.add_mem (show (e - a, (0 : V)) ∈ U from hd) ha
  change (e - a + a, (0 : V) + p) ∈ U at he
  rwa [sub_add_cancel, zero_add] at he

/-- Two nonvanishing witnesses can be replaced by one. -/
theorem exists_both (W : Submodule K E) (P Q : E →ₗ[K] L)
    (hp : ∃ x ∈ W, P x ≠ 0) (hq : ∃ y ∈ W, Q y ≠ 0) :
    ∃ z ∈ W, P z ≠ 0 ∧ Q z ≠ 0 := by
  obtain ⟨x, hx, hpx⟩ := hp
  obtain ⟨y, hy, hqy⟩ := hq
  by_cases hqx : Q x = 0
  · by_cases hpy : P y = 0
    · refine ⟨x + y, W.add_mem hx hy, ?_, ?_⟩
      · rwa [map_add, hpy, add_zero]
      · rwa [map_add, hqx, zero_add]
    · exact ⟨y, hy, hpy, hqy⟩
  · exact ⟨x, hx, hpx, hqx⟩

end Linear

section DifferentialGraph

variable [Differential E] {C : V → V} {α : V →ₗ[K] K} {g : E}
  {U : Submodule K (E × V)}
  (hs : ∀ (e : E) (p : V), (e, p) ∈ U → (e′ + α p • g, C p) ∈ U)
  (hproj : ∀ p : V, ∃ e : E, (e, p) ∈ U)

include hs in
theorem stable_snd (p : V) (hp : p ∈ U.map (LinearMap.snd K E V)) :
    C p ∈ U.map (LinearMap.snd K E V) := by
  obtain ⟨⟨e, q⟩, he, hq⟩ := hp
  change q = p at hq
  subst q
  exact ⟨_, hs e p he, rfl⟩

include hs in
/-- Subtraction of the image of zero avoids any hypothesis on C at zero. -/
theorem stable_fiber (e : E) (he : e ∈ U.comap (LinearMap.inl K E V)) :
    e′ ∈ U.comap (LinearMap.inl K E V) := by
  have hd := U.sub_mem (hs e 0 he) (hs 0 0 U.zero_mem)
  change (e′ + α 0 • g - ((0 : E)′ + α 0 • g), C 0 - C 0) ∈ U at hd
  change (e′, (0 : V)) ∈ U
  simpa only [map_zero, zero_smul, add_zero, sub_zero, sub_self] using hd

variable [Differential L]

include hs hproj in
theorem exists_graph (φ : E →ₗ[K] L) (hd : ∀ z : E, φ z′ = (φ z)′)
    (hz : ∀ e : E, (e, (0 : V)) ∈ U → φ e = 0) :
    ∃ ℓ : V →ₗ[K] L, ∀ p : V, ℓ (C p) = (ℓ p)′ + α p • φ g := by
  obtain ⟨ℓ, hℓ⟩ := descends U hproj φ hz
  refine ⟨ℓ, fun p => ?_⟩
  obtain ⟨e, he⟩ := hproj p
  rw [hℓ _ _ (hs e p he), hℓ _ _ he, map_add, hd, map_smul]

include hs hproj in
theorem witness_of_no_graph (φ : E →ₗ[K] L) (hd : ∀ z : E, φ z′ = (φ z)′)
    (hn : ¬ ∃ ℓ : V →ₗ[K] L, ∀ p : V, ℓ (C p) = (ℓ p)′ + α p • φ g) :
    ∃ e ∈ U.comap (LinearMap.inl K E V), φ e ≠ 0 := by
  by_contra h
  apply hn
  exact exists_graph hs hproj φ hd fun e he =>
    Classical.byContradiction fun hne => h ⟨e, he, hne⟩

end DifferentialGraph

section Cubic

variable [CharZero K] [FiniteDimensional K E] [Differential K] [Differential E]
  [Differential L] [DifferentialAlgebra K E] [DifferentialAlgebra K L]

/-- Two projected graph obstructions force a stable subspace surjecting onto V to be full. -/
theorem eq_top_of_no_graphs (hdim : finrank K E = 3)
    {σ₀ σ₁ σ₂ : E →ₐ[K] L} (h₁₂ : σ₁ ≠ σ₂)
    (s : L →+* L) (hfix : ∀ x : E, s (σ₀ x) = σ₀ x)
    (hswap : ∀ x : E, s (σ₁ x) = σ₂ x)
    (hc : ∀ z : L, z′ = 0 → s z = z)
    {C : V → V} {α : V →ₗ[K] K} {g : E} (U : Submodule K (E × V))
    (hs : ∀ (e : E) (p : V), (e, p) ∈ U → (e′ + α p • g, C p) ∈ U)
    (hproj : ∀ p : V, ∃ e : E, (e, p) ∈ U)
    (hP : ¬ ∃ ℓ : V →ₗ[K] L, ∀ p : V,
      ℓ (C p) = (ℓ p)′ + α p • σ₀ (algebraMap K E (Algebra.normalizedTrace K E g)))
    (hQ : ¬ ∃ ℓ : V →ₗ[K] L, ∀ p : V,
      ℓ (C p) = (ℓ p)′ + α p • σ₀ (g - algebraMap K E (Algebra.normalizedTrace K E g))) :
    U = ⊤ := by
  let A := (Algebra.linearMap K E).comp (Algebra.normalizedTrace K E)
  let P := σ₀.toLinearMap.comp A
  let Q := σ₀.toLinearMap.comp (LinearMap.id - A)
  have hi := TraceRank.companions_injective h₁₂ s hfix hswap
  have hA (z : E) : A z′ = (A z)′ := by
    change algebraMap K E (Algebra.normalizedTrace K E z′) =
      (algebraMap K E (Algebra.normalizedTrace K E z))′
    rw [TraceRank.normalizedTrace_deriv hdim hi, deriv_algebraMap]
  have hdP (z : E) : P z′ = (P z)′ := by
    change σ₀ (A z′) = (σ₀ (A z))′
    rw [hA, algHom_deriv' σ₀ σ₀.injective]
  have hdQ (z : E) : Q z′ = (Q z)′ := by
    change σ₀ (z′ - A z′) = (σ₀ (z - A z))′
    rw [hA, ← map_sub (Differential.deriv : Derivation ℤ E E),
      algHom_deriv' σ₀ σ₀.injective]
  obtain ⟨e, he, hpe, hqe⟩ := exists_both (U.comap (LinearMap.inl K E V)) P Q
    (witness_of_no_graph hs hproj P hdP hP) (witness_of_no_graph hs hproj Q hdQ hQ)
  have ht : Algebra.normalizedTrace K E e ≠ 0 := by
    intro h
    apply hpe
    change σ₀ (algebraMap K E (Algebra.normalizedTrace K E e)) = 0
    rw [h, map_zero, map_zero]
  have hn : e ∉ (algebraMap K E).range := by
    rintro ⟨k, hk⟩
    apply hqe
    change σ₀ (e - algebraMap K E (Algebra.normalizedTrace K E e)) = 0
    rw [← hk, Algebra.normalizedTrace_algebraMap_apply_eq_self, sub_self, map_zero]
  exact eq_top_of_fiber U hproj
    (TraceRank.eq_top_of_companions hdim h₁₂ s hfix hswap hc _ (stable_fiber hs) he ht hn)

end Cubic

#print axioms map_snd_eq_top_iff
#print axioms descends
#print axioms eq_top_of_fiber
#print axioms exists_both
#print axioms stable_snd
#print axioms stable_fiber
#print axioms exists_graph
#print axioms witness_of_no_graph
#print axioms eq_top_of_no_graphs

end DyadicNine.TraceGraph
end
