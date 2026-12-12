module

public import DyadicNine.CoverSheets
public import DyadicNine.ConnectionSeries
import Mathlib.FieldTheory.Perfect

/-!
Unconditional cyclicity for the twelve-dimensional connection over
the rational function field, and the eleven Laurent row functions.
-/

@[expose] public noncomputable section
namespace DyadicNine.DoubleParameter

open LevelTwo LaurentSign Polynomial Differential JetConnection
local notation "L" => LaurentSeries ℚ
attribute [local instance] LevelTwo.charL diffL diffK diffKL
set_option synthInstance.maxHeartbeats 175000
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

@[instance_reducible] def diffE : Differential E :=
  Differential.differentialFiniteDimensional base E

attribute [local instance] diffE

theorem diffKE : DifferentialAlgebra base E :=
  Differential.differentialAlgebraFiniteDimensional

attribute [local instance] diffKE

abbrev V := E × degreeLT base 9

def nabla : V → V := Cyclicity.connection a c g

def data : Cyclicity.Data a c g L where
  dim := cubic_dim
  σ₀ := σ₀
  σ₁ := σ₁
  σ₂ := σ₂
  distinct := distinct₁₂
  s := signRing
  fixed := fixed₀
  swap := swap
  fixes_kernel := kernel
  z := z
  B := b₄
  H := H
  θ := Θ
  dz := dz
  db := db
  dh := dh
  b_ne := b₄_ne
  h_ne := H_ne
  scaled := scaled
  no_one := half_ne_one
  trans := trans_z
  obstruction₁ := obstructions.1
  obstruction₂ := obstructions.2

theorem independent (v : V) (hv : v.2 ≠ 0) :
    LinearIndependent base (CyclicOrbit.orbit nabla v 12) :=
  Cyclicity.independent data hv

theorem nabla_smul (t : base) (v : V) : nabla (t • v) = t′ • v + t • nabla v :=
  Cyclicity.connection_smul a c g t v

theorem nabla_add (v w : V) : nabla (v+w) = nabla v + nabla w :=
  Cyclicity.connection_add a c g v w

def row₀ (s : ℚ) : V →ₗ[base] L :=
  realization σ₀.toLinearMap b₄ H z Θ (dbl (shift s))

def companion : E →ₗ[base] L := σ₂.toLinearMap - σ₁.toLinearMap

def oddShift (s : ℚ) : L := (shift s - sign (shift s))/2

def row₁ (s : ℚ) : V →ₗ[base] L :=
  realization companion b₄ H z Θ (oddShift s)

def logs : V →ₗ[base] (Fin 9 → L) :=
  (evaluate b₄ H z).comp (LinearMap.snd base E (degreeLT base 9))

theorem row₀_step (s : ℚ) (v : V) : row₀ s (nabla v) = (row₀ s v)′ :=
  realize_connection dz db dh Θ scaled σ₀.toLinearMap
    (algHom_deriv' σ₀ σ₀.injective) _ _ (equations s).first v

theorem companion_step (e : E) : companion e′ = (companion e)′ := by
  change σ₂ e′ - σ₁ e′ = (σ₂ e - σ₁ e)′
  rw [algHom_deriv' σ₂ σ₂.injective, algHom_deriv' σ₁ σ₁.injective, map_sub]

theorem row₁_step (s : ℚ) (v : V) : row₁ s (nabla v) = (row₁ s v)′ :=
  realize_connection dz db dh Θ scaled companion companion_step (oddShift s) g
    (equations s).companion v

theorem logs_step (v : V) : logs (nabla v) = H • JetSpan.step Θ (logs v) :=
  step_evaluate dz db dh Θ scaled v.2

#print axioms diffKE
#print axioms data
#print axioms independent
#print axioms nabla_smul
#print axioms nabla_add
#print axioms row₀_step
#print axioms companion_step
#print axioms row₁_step
#print axioms logs_step

end DyadicNine.DoubleParameter
end
