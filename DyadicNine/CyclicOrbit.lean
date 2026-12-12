module

public import Mathlib.RingTheory.Derivation.DifferentialRing
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
A differential cyclic vector gives a basis from its first d iterates.
No differential field extension or change of basis is needed.
-/

@[expose] public noncomputable section

namespace DyadicNine.CyclicOrbit

open Module Submodule Differential

variable (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
  (C : V → V) (v : V)

def orbit (n : ℕ) : Fin n → V := fun i => C^[i.val] v

def block (n : ℕ) : Submodule K V := span K (Set.range (orbit C v n))

theorem mem_block {i n : ℕ} (h : i < n) : C^[i] v ∈ block K C v n :=
  subset_span ⟨⟨i, h⟩, rfl⟩

theorem block_mono : Monotone (block K C v) := by
  intro n m h
  apply span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact mem_block K C v (i.isLt.trans_le h)

variable [Differential K] (hadd : ∀ x y, C (x+y) = C x + C y)
  (hsmul : ∀ (k : K) (x : V), C (k • x) = k′ • x + k • C x)

include hadd hsmul in
theorem next_block {n : ℕ} {x : V} (hx : x ∈ block K C v n) :
    C x ∈ block K C v (n+1) := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨i, rfl⟩ := h
    rw [orbit, ← Function.iterate_succ_apply' C i.val v]
    exact mem_block K C v (Nat.succ_lt_succ i.isLt)
  | zero =>
    have h := hadd 0 0
    rw [zero_add] at h
    have hz : C 0 = 0 := by
      exact add_left_cancel ((h.symm).trans (add_zero _).symm)
    rw [hz]
    exact zero_mem _
  | add x y _ _ hx hy => rw [hadd]; exact add_mem hx hy
  | smul k x hx ih =>
    rw [hsmul]
    exact add_mem (smul_mem _ _ (block_mono K C v (Nat.le_succ n) hx)) (smul_mem _ _ ih)

include hadd hsmul in
theorem span_top [FiniteDimensional K V]
    (hfull : ∀ U : Submodule K V, v ∈ U → (∀ x ∈ U, C x ∈ U) → U = ⊤)
    (n : ℕ) (hn : finrank K V ≤ n) : block K C v n = ⊤ := by
  by_contra hne
  have hg (k : ℕ) (hk : k ≤ n) : k ≤ finrank K (block K C v k) := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hlt : block K C v k < block K C v (k+1) := by
        refine lt_of_le_of_ne (block_mono K C v (Nat.le_succ k)) ?_
        intro he
        have hv : v ∈ block K C v k := by
          rw [he]
          exact mem_block K C v (Nat.succ_pos k)
        have hs : ∀ x ∈ block K C v k, C x ∈ block K C v k := by
          intro x hx
          rw [he]
          exact next_block K C v hadd hsmul hx
        have ht := block_mono K C v (show k ≤ n by omega)
        rw [hfull _ hv hs] at ht
        exact hne (top_unique ht)
      exact (ih (by omega)).trans_lt (finrank_lt_finrank_of_lt hlt)
  exact hne (eq_top_of_finrank_eq ((block K C v n).finrank_le.antisymm (hn.trans (hg n le_rfl))))

include hadd hsmul in
theorem independent [FiniteDimensional K V]
    (hfull : ∀ U : Submodule K V, v ∈ U → (∀ x ∈ U, C x ∈ U) → U = ⊤)
    (n : ℕ) (hn : finrank K V = n) : LinearIndependent K (orbit C v n) := by
  apply linearIndependent_of_top_le_span_of_card_le_finrank
  · exact (span_top K C v hadd hsmul hfull n hn.le).ge
  · rw [Fintype.card_fin, hn]

#print axioms mem_block
#print axioms block_mono
#print axioms next_block
#print axioms span_top
#print axioms independent

end DyadicNine.CyclicOrbit
end
