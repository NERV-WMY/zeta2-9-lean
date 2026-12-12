module

public import DyadicNine.Cyclicity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Realization on the two inhomogeneous rows. A telescoping identity
accounts for the sign and exact factorial of the forcing.
-/

@[expose] public noncomputable section
open Polynomial Differential Finset

namespace DyadicNine.JetConnection

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

theorem derivative_eight (p : degreeLT K 9) :
    derivative^[8] p.val = C (((Nat.factorial 8) : K) * topCoeff K p) := by
  have hp := p.property
  rw [mem_degreeLT, degree_lt_iff_coeff_zero] at hp
  have h : p.val.natDegree ≤ 8 :=
    natDegree_le_iff_coeff_eq_zero.mpr fun j hj => hp j hj
  have he := natDegree_iterate_derivative p.val 8
  rw [Nat.sub_eq_zero_of_le h] at he
  rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero he),
    coeff_iterate_derivative, Nat.zero_add, Nat.descFactorial_self,
    nsmul_eq_mul, topCoeff_apply]

theorem final_term [CharZero L] (B H z t : L) (p : degreeLT K 9) :
    H * jet B H z 8 p.val * t = topCoeff K p • (B * H^9 / (Nat.factorial 8) * t) := by
  rw [jet_apply, derivative_eight, aeval_C, map_mul, map_natCast, Algebra.smul_def,
    scale, denom, Nat.descFactorial_self, Nat.cast_mul]
  have hn : ((Nat.factorial 8) : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 8)
  field_simp

def pairing (B H z : L) (θ : Derivation ℤ L L) (S : L) (m : ℕ) :
    K[X] →ₗ[K] L := ∑ i ∈ range m, θ^[i] S • jet B H z i

theorem pairing_succ (B H z : L) (θ : Derivation ℤ L L) (S : L) (m : ℕ) (p : K[X]) :
    pairing B H z θ S (m+1) p =
      pairing B H z θ S m p + jet B H z m p * θ^[m] S := by
  rw [pairing, sum_range_succ, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, mul_comm (θ^[m] S)]
  rfl

theorem pairing_one (B H z : L) (θ : Derivation ℤ L L) (S : L) (p : K[X]) :
    pairing B H z θ S 1 p = jet B H z 0 p * S := by
  rw [pairing_succ _ _ _ _ _ 0, pairing, range_zero, sum_empty, LinearMap.zero_apply,
    zero_add, Function.iterate_zero_apply]

variable [Differential K] [Differential L] [DifferentialAlgebra K L] [CharZero L]
  {a c : K} {B H z : L}

theorem telescope
    (hz : z′ = algebraMap K L c + algebraMap K L a * z - z^2)
    (hb : B′ = 8 * z * B) (hh : H′ = (algebraMap K L a - 2*z) * H)
    (θ : Derivation ℤ L L) (hδ : ∀ x : L, x′ = H * θ x)
    (S : L) (p : K[X]) (n : ℕ) (hn : n ≤ 8) :
    (pairing B H z θ S (n+1) p)′ =
      pairing B H z θ S (n+1) (act a c p) + H * jet B H z n p * θ^[n+1] S := by
  induction n with
  | zero =>
    rw [pairing_one, pairing_one, jet_act_zero hz hb, Derivation.leibniz, hδ S,
      smul_eq_mul, smul_eq_mul, Function.iterate_one]
    ring
  | succ n ih =>
    rw [pairing_succ _ _ _ _ _ (n+1), pairing_succ _ _ _ _ _ (n+1),
      map_add, ih (by omega), jet_act_succ hz hb hh p (show n < 8 from hn),
      Derivation.leibniz, smul_eq_mul, smul_eq_mul, hδ (θ^[n+1] S),
      Function.iterate_succ_apply' θ (n+1)]
    ring

theorem forced
    (hz : z′ = algebraMap K L c + algebraMap K L a * z - z^2)
    (hb : B′ = 8 * z * B) (hh : H′ = (algebraMap K L a - 2*z) * H)
    (θ : Derivation ℤ L L) (hδ : ∀ x : L, x′ = H * θ x)
    (S : L) (p : degreeLT K 9) :
    (pairing B H z θ S 9 p.val)′ =
      pairing B H z θ S 9 (act a c p.val) + topCoeff K p • (B * H^9 / (Nat.factorial 8) * θ^[9] S) := by
  exact (telescope hz hb hh θ hδ S p.val 8 le_rfl).trans
    (congrArg (_ + ·) (final_term B H z (θ^[9] S) p))

variable {E : Type*} [Field E] [Algebra K E]

def realization (φ : E →ₗ[K] L) (B H z : L) (θ : Derivation ℤ L L) (S : L) :
    (E × degreeLT K 9) →ₗ[K] L :=
  φ.coprod ((pairing B H z θ S 9).comp (degreeLT K 9).subtype)

omit [Differential K] [Differential L] [DifferentialAlgebra K L] [CharZero L] in
theorem realization_apply (φ : E →ₗ[K] L) (B H z : L)
    (θ : Derivation ℤ L L) (S : L) (v : E × degreeLT K 9) :
    realization φ B H z θ S v = φ v.1 + pairing B H z θ S 9 v.2.val := rfl

theorem realize_connection [Differential E]
    (hz : z′ = algebraMap K L c + algebraMap K L a * z - z^2)
    (hb : B′ = 8 * z * B) (hh : H′ = (algebraMap K L a - 2*z) * H)
    (θ : Derivation ℤ L L) (hδ : ∀ x : L, x′ = H * θ x)
    (φ : E →ₗ[K] L) (hφ : ∀ e, φ e′ = (φ e)′)
    (S : L) (g : E) (hg : φ g = B * H^9 / (Nat.factorial 8) * θ^[9] S)
    (v : E × degreeLT K 9) :
    realization φ B H z θ S (Cyclicity.connection a c g v) =
      (realization φ B H z θ S v)′ := by
  simp only [realization_apply, Cyclicity.connection, map_add, map_smul φ, hg, hφ, onJets,
    forced hz hb hh θ hδ]
  rw [add_assoc, add_comm (_ • _)]

#print axioms derivative_eight
#print axioms final_term
#print axioms pairing_succ
#print axioms pairing_one
#print axioms telescope
#print axioms forced
#print axioms realization_apply
#print axioms realize_connection

end DyadicNine.JetConnection
end
