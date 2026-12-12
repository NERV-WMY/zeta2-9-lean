module

public import DyadicNine.CubicCover
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.FieldTheory.Differential.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
The field of the cover, evaluation at a root, and the forcing
normalization under evaluation.
-/

@[expose] public noncomputable section
namespace DyadicNine.CubicCover

open Polynomial LevelTwo

variable {K L : Type*} [Field K] [Field L]

abbrev Fiber (J : K) := AdjoinRoot (cover J)

theorem dim [CharZero K] (J : K) : Module.finrank K (Fiber J) = 3 :=
  (finrank_quotient_span_eq_natDegree (f := cover J)).trans (cover_degree J)

theorem finite [CharZero K] (J : K) : FiniteDimensional K (Fiber J) :=
  Module.finite_of_finrank_pos (by rw [dim]; decide)

theorem map_Z (ρ : K →+* L) (x : K) : ρ (Z x) = Z (ρ x) := by
  simp only [Z, map_div₀, map_pow, map_add, map_mul, map_one, map_ofNat]

theorem map_force (ρ : K →+* L) (x : K) : ρ (force x) = force (ρ x) := by
  simp only [force, source, DZ, map_div₀, map_pow, map_add, map_sub, map_mul, map_one,
    map_ofNat]

variable [Algebra K L] {J : K}

theorem aeval_cover {x : L} (hx : x ≠ 0) (hz : Z x = algebraMap K L J) :
    aeval x (cover J) = 0 := by
  rw [cover, map_sub, map_pow, map_add, map_one, map_mul, aeval_C, aeval_X, map_mul,
    aeval_C, aeval_X, map_ofNat, sub_eq_zero]
  exact (div_eq_iff hx).mp hz

def sheet (J : K) (x : L) (hx : x ≠ 0) (hz : Z x = algebraMap K L J) :
    Fiber J →ₐ[K] L :=
  AdjoinRoot.liftAlgHom (cover J) (Algebra.ofId K L) x (aeval_cover hx hz)

theorem sheet_root (J : K) (x : L) (hx : x ≠ 0) (hz : Z x = algebraMap K L J) :
    sheet J x hx hz (AdjoinRoot.root (cover J)) = x :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

theorem fixed (σ : Fiber J →ₐ[K] L) (s : L →ₐ[K] L)
    (h : s (σ (AdjoinRoot.root (cover J))) = σ (AdjoinRoot.root (cover J))) :
    ∀ t, s (σ t) = σ t := by
  have he : s.comp σ = σ := AdjoinRoot.algHom_ext h
  exact fun t => DFunLike.congr_fun he t

theorem distinct (σ : Fiber J →ₐ[K] L) (s : L →ₐ[K] L)
    (h : s (σ (AdjoinRoot.root (cover J))) ≠ σ (AdjoinRoot.root (cover J))) :
    σ ≠ s.comp σ := fun he => h (DFunLike.congr_fun he.symm _)

variable [Fact (Irreducible (cover J))]

def forcing (J : K) [Fact (Irreducible (cover J))] (T : K) : Fiber J :=
  (algebraMap K (Fiber J) T)^9 * force (AdjoinRoot.root (cover J)) / (Nat.factorial 8)

theorem map_forcing (σ : Fiber J →ₐ[K] L) (T : K) :
    σ (forcing J T) =
      (algebraMap K L T)^9 * force (σ (AdjoinRoot.root (cover J))) / (Nat.factorial 8) := by
  rw [forcing, map_div₀, map_mul, map_pow, σ.commutes, map_natCast]
  rw [show σ (force (AdjoinRoot.root (cover J))) = _ from
    map_force σ.toRingHom (AdjoinRoot.root (cover J))]
  rfl

theorem normalized (σ : Fiber J →ₐ[K] L) (T : K) {m y : L} (hm : m ≠ 0)
    (he : m^5 * force (σ (AdjoinRoot.root (cover J))) = y) :
    σ (forcing J T) = m^4 * (algebraMap K L T / m)^9 / (Nat.factorial 8) * y := by
  rw [map_forcing, ← he, div_mul_eq_mul_div]
  congr 1
  field_simp

#print axioms dim
#print axioms finite
#print axioms map_Z
#print axioms map_force
#print axioms aeval_cover
#print axioms sheet_root
#print axioms fixed
#print axioms distinct
#print axioms map_forcing
#print axioms normalized

end DyadicNine.CubicCover
end
