module

public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.Algebra.Module.Cardinality
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Push
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
A separation criterion for an open invariant map to the complex plane.
The argument uses compact representatives over bounded discs. Neither
surjectivity nor the multiplicities at the exceptional values are needed.
-/

@[expose] public noncomputable section
namespace DyadicNine.OrbitCriterion

open Set Filter Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]

def Good (p : X → Y) (f : X → ℂ) : Set ℂ :=
  {v | ∀ x y, f x = v → f y = v → p x = p y}

structure Hyp (p : X → Y) (f : X → ℂ) : Prop where
  continuous : Continuous f
  openMap : IsOpenMap f
  projection : Continuous p
  projOpen : IsOpenMap p
  invariant : ∀ x y, p x = p y → f x = f y
  reps : ∀ R : ℝ, ∃ K : Set X, IsCompact K ∧
    ∀ x, ‖f x‖ ≤ R → ∃ z ∈ K, p z = p x

variable {p : X → Y} {f : X → ℂ}

theorem good_closed (h : Hyp p f) : IsClosed (Good p f) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro v hv
  change ¬ ∀ x y, f x = v → f y = v → p x = p y at hv
  push Not at hv
  obtain ⟨x,y,hx,hy,hne⟩ := hv
  obtain ⟨U,V,hU,hV,hxU,hyV,hd⟩ := t2_separation hne
  have hu := (h.openMap _ (hU.preimage h.projection)).mem_nhds
    (show v ∈ f '' (p ⁻¹' U) from ⟨x,hxU,hx⟩)
  have hw := (h.openMap _ (hV.preimage h.projection)).mem_nhds
    (show v ∈ f '' (p ⁻¹' V) from ⟨y,hyV,hy⟩)
  refine mem_of_superset (inter_mem hu hw) ?_
  rintro w ⟨⟨a,ha,ea⟩,b,hb,eb⟩ (hg : w ∈ Good p f)
  exact disjoint_left.mp hd (hg a b ea eb ▸ (show p a ∈ U from ha) : p b ∈ U) hb

omit [T2Space Y] in
theorem regular_open (h : Hyp p f) {v : ℂ} (hv : v ∈ Good p f)
    (hr : ∀ x, f x = v → ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ InjOn f U) :
    v ∈ interior (Good p f) := by
  obtain ⟨U,hu,hi,hs⟩ : ∃ U : Set X, IsOpen U ∧ InjOn f U ∧
      ∀ x, f x = v → p x ∈ p '' U := by
    by_cases he : ∃ z, f z = v
    · obtain ⟨z,hz⟩ := he
      obtain ⟨U,hu,hzU,hi⟩ := hr z hz
      exact ⟨U,hu,hi,fun x hx => ⟨z,hzU,hv z x hz hx⟩⟩
    · exact ⟨∅, isOpen_empty, injOn_empty _, fun x hx => (he ⟨x,hx⟩).elim⟩
  obtain ⟨K,hK,hk⟩ := h.reps (‖v‖+1)
  let T := K ∩ (p ⁻¹' (p '' U))ᶜ
  have ht : IsCompact T :=
    hK.inter_right ((h.projOpen U hu).preimage h.projection).isClosed_compl
  have hn : v ∉ f '' T := by
    rintro ⟨x,hx,he⟩
    exact hx.2 (hs x he)
  have hb : ∀ᶠ w : ℂ in 𝓝 v, ‖w‖ < ‖v‖+1 :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
  rw [mem_interior_iff_mem_nhds]
  have ha := (ht.image h.continuous).isClosed.isOpen_compl.mem_nhds hn
  filter_upwards [hb, ha] with w hw hnw
  have lift (x : X) (hx : f x = w) : ∃ a ∈ U, p a = p x := by
    obtain ⟨z,hz,ez⟩ := hk x (hx.symm ▸ hw.le)
    by_contra he
    exact hnw ⟨z, ⟨hz, show p z ∉ p '' U by rwa [ez]⟩, (h.invariant z x ez).trans hx⟩
  intro x y hx hy
  obtain ⟨a,ha,ea⟩ := lift x hx
  obtain ⟨b,hb,eb⟩ := lift y hy
  have he := hi ha hb (((h.invariant _ _ ea).trans hx).trans
    ((h.invariant _ _ eb).trans hy).symm)
  exact ea.symm.trans ((congrArg p he).trans eb)

theorem separate (h : Hyp p f) {C : Set ℂ} (hc : C.Countable)
    (hr : ∀ x, f x ∉ C → ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ InjOn f U)
    (h₀ : (interior (Good p f)).Nonempty) (x y : X) (he : f x = f y) : p x = p y := by
  by_contra hxy
  have hn : (Good p f)ᶜ.Nonempty := ⟨f y, fun hg => hxy (hg x y he rfl)⟩
  have hu := (good_closed h).isOpen_compl
  have cover : Cᶜ ⊆ (Good p f)ᶜ ∪ interior (Good p f) := by
    intro v hv
    by_cases hg : v ∈ Good p f
    · exact Or.inr (regular_open h hg fun z hz => hr z (hz.symm ▸ hv))
    · exact Or.inl hg
  have hd := hc.dense_compl ℝ
  obtain ⟨a,ha,ha'⟩ := hd.exists_mem_open hu hn
  obtain ⟨b,hb,hb'⟩ := hd.exists_mem_open isOpen_interior h₀
  have hc' := hc.isConnected_compl_of_one_lt_rank
    (show 1 < Module.rank ℝ ℂ by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat)
  obtain ⟨w,_,hw,hw'⟩ := hc'.2 _ _ hu isOpen_interior cover ⟨a,ha,ha'⟩ ⟨b,hb,hb'⟩
  exact hw (interior_subset hw')

#print axioms good_closed
#print axioms regular_open
#print axioms separate

end DyadicNine.OrbitCriterion
end
