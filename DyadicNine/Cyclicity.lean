module

public import DyadicNine.CyclicOrbit
public import DyadicNine.TraceGraph
public import DyadicNine.JetGraph

/-!
Cyclicity for the connection on a differential cubic extension
and the polynomial module of degree less than nine.
-/

@[expose] public noncomputable section

namespace DyadicNine.Cyclicity

open Module Differential Polynomial JetConnection

variable {K E L : Type*} [Field K] [Field E] [Field L]
  [Algebra K E] [Algebra K L] [Differential K] [Differential E] [Differential L]

/-- Form the coupled connection. The application takes g = T⁹ f / 8!. -/
def connection (a c : K) (g : E) (v : E × degreeLT K 9) : E × degreeLT K 9 :=
  (v.1′ + topCoeff K v.2 • g, onJets a c v.2)

theorem connection_add (a c : K) (g : E) (v w : E × degreeLT K 9) :
    connection a c g (v+w) = connection a c g v + connection a c g w := by
  apply Prod.ext
  · simp only [connection, Prod.fst_add, Prod.snd_add, map_add, add_smul]
    exact add_add_add_comm _ _ _ _
  · apply Subtype.ext
    exact act_add a c v.2.val w.2.val

theorem connection_smul [DifferentialAlgebra K E] (a c : K) (g : E)
    (k : K) (v : E × degreeLT K 9) :
    connection a c g (k • v) = k′ • v + k • connection a c g v := by
  apply Prod.ext
  · change (k • v.1)′ + topCoeff K (k • v.2) • g =
      k′ • v.1 + k • (v.1′ + topCoeff K v.2 • g)
    rw [map_smul (topCoeff K), smul_eq_mul, mul_smul, smul_add, Algebra.smul_def k v.1,
      Derivation.leibniz, deriv_algebraMap, smul_eq_mul, smul_eq_mul,
      Algebra.smul_def k′ v.1, Algebra.smul_def k v.1′]
    rw [mul_comm v.1, add_comm (_ * v.1′), add_assoc]
  · apply Subtype.ext
    exact act_smul a c k v.2.val

variable [CharZero K] [CharZero L] [FiniteDimensional K E]
  [DifferentialAlgebra K E] [DifferentialAlgebra K L]

/-- Data sufficient for the rank-twelve cyclicity argument. -/
structure Data (a c : K) (g : E) (L : Type*) [Field L] [Algebra K L] [Differential L] where
  dim : finrank K E = 3
  σ₀ : E →ₐ[K] L
  σ₁ : E →ₐ[K] L
  σ₂ : E →ₐ[K] L
  distinct : σ₁ ≠ σ₂
  s : L →+* L
  fixed : ∀ x, s (σ₀ x) = σ₀ x
  swap : ∀ x, s (σ₁ x) = σ₂ x
  fixes_kernel : ∀ x : L, x′ = 0 → s x = x
  z : L
  B : L
  H : L
  θ : Derivation ℤ L L
  dz : z′ = algebraMap K L c + algebraMap K L a * z - z^2
  db : B′ = 8 * z * B
  dh : H′ = (algebraMap K L a - 2*z) * H
  b_ne : B ≠ 0
  h_ne : H ≠ 0
  scaled : ∀ x : L, x′ = H * θ x
  no_one : ∀ x : L, θ x ≠ 1
  trans : Transcendental K z
  obstruction₁ : ∀ t, θ t ≠ σ₀ (algebraMap K E (Algebra.normalizedTrace K E g)) / (B * H^9)
  obstruction₂ : ∀ t, θ t ≠ σ₀ (g - algebraMap K E (Algebra.normalizedTrace K E g)) / (B * H^9)

variable {a c : K} {g : E}

theorem full_of_stable (d : Data a c g L)
    {v : E × degreeLT K 9} (hv : v.2 ≠ 0)
    (U : Submodule K (E × degreeLT K 9)) (hu : v ∈ U)
    (hs : ∀ w ∈ U, connection a c g w ∈ U) : U = ⊤ := by
  have hc : ∀ e p, (e, p) ∈ U → (e′ + topCoeff K p • g, onJets a c p) ∈ U :=
    fun e p he => hs (e,p) he
  have hp := simple d.dz d.db d.dh d.θ d.scaled d.no_one d.trans d.b_ne d.h_ne
    (U.map (LinearMap.snd K E _)) (TraceGraph.stable_snd hc) ⟨v.2, ⟨v, hu, rfl⟩, hv⟩
  exact TraceGraph.eq_top_of_no_graphs (σ₀ := d.σ₀) d.dim d.distinct d.s d.fixed d.swap
    d.fixes_kernel U hc ((TraceGraph.map_snd_eq_top_iff U).mp hp)
    (no_graph d.dz d.db d.dh d.b_ne d.h_ne d.θ d.scaled d.obstruction₁)
    (no_graph d.dz d.db d.dh d.b_ne d.h_ne d.θ d.scaled d.obstruction₂)

theorem independent (d : Data a c g L)
    {v : E × degreeLT K 9} (hv : v.2 ≠ 0) :
    LinearIndependent K (CyclicOrbit.orbit (connection a c g) v 12) := by
  let e := degreeLTEquiv K 9
  have : Module.Finite K (degreeLT K 9) := Module.Finite.equiv e.symm
  apply CyclicOrbit.independent K _ v (connection_add a c g) (connection_smul a c g)
    (full_of_stable d hv)
  rw [finrank_prod, d.dim, e.finrank_eq, finrank_pi, Fintype.card_fin]

#print axioms connection_add
#print axioms connection_smul
#print axioms full_of_stable
#print axioms independent

end DyadicNine.Cyclicity
end
