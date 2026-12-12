module

public import DyadicNine.JetEvaluate
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
A horizontal test polynomial detects a projected forcing.
It suffices to rule out one primitive in the coefficient field.
-/

@[expose] public noncomputable section
open Polynomial Differential

namespace DyadicNine.JetConnection

variable {K L : Type*} [Field K] [Field L]

def topCoeff (K : Type*) [Field K] : degreeLT K 9 →ₗ[K] K :=
  (lcoeff K 8).comp (degreeLT K 9).subtype

theorem topCoeff_apply (p : degreeLT K 9) : topCoeff K p = p.val.coeff 8 := rfl

variable [Differential K]

theorem act_X_pow (a c : K) (i : ℕ) :
    act a c (X^i) =
      (8 - (i:K)) • (X^(i+1) : K[X]) + ((i:K)*a) • (X^i : K[X]) +
      ((i:K)*c) • (X^(i-1) : K[X]) := by
  unfold act
  have hd : mapCoeffs (X^i : K[X]) = 0 := by
    rw [Derivation.leibniz_pow, mapCoeffs_X, smul_zero, smul_zero]
  rw [hd, derivative_X_pow, smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul,
    map_sub, map_mul, map_mul]
  cases i with
  | zero => simp
  | succ i =>
    rw [Nat.add_sub_cancel, pow_succ X i, pow_succ X (i+1), pow_succ X i, map_ofNat]
    ring

/-- Value of the linear functional on (X-z)^8 after extending scalars. -/
def probe (z : L) (w : ℕ → L) : L :=
  w 8 - 8*z*w 7 + 28*z^2*w 6 - 56*z^3*w 5 + 70*z^4*w 4 -
  56*z^5*w 3 + 28*z^6*w 2 - 8*z^7*w 1 + z^8*w 0

variable [Differential L]

set_option maxHeartbeats 1500000 in
theorem probe_deriv {z a c g : L} (hz : z′ = c + a*z - z^2)
    (w : ℕ → L) (hw : ∀ i : ℕ, i ≤ 8 → (w i)′ =
      (8 - (i:L)) * w (i+1) + (i:L)*a*w i + (i:L)*c*w (i-1) -
      if i = 8 then g else 0) :
    (probe z w)′ = 8*(a-z) * probe z w - g := by
  have h8 : (8 : L)′ = 0 := Derivation.map_natCast _ 8
  have h28 : (28 : L)′ = 0 := Derivation.map_natCast _ 28
  have h56 : (56 : L)′ = 0 := Derivation.map_natCast _ 56
  have h70 : (70 : L)′ = 0 := Derivation.map_natCast _ 70
  unfold probe
  simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow,
    smul_eq_mul, nsmul_eq_mul, h8, h28, h56, h70, hz,
    hw 0 (by decide), hw 1 (by decide), hw 2 (by decide), hw 3 (by decide),
    hw 4 (by decide), hw 5 (by decide), hw 6 (by decide), hw 7 (by decide), hw 8 (by decide)]
  norm_num
  ring

variable [Algebra K L] {a c : K} {g z B H : L}

/-- The coefficient at X^8 is the only inhomogeneous coordinate. -/
theorem probe_of_graph (hz : z′ = algebraMap K L c + algebraMap K L a * z - z^2)
    (f : degreeLT K 9 →ₗ[K] L)
    (hf : ∀ p, f (onJets a c p) = (f p)′ + topCoeff K p • g) :
    ∃ y : L, y′ = 8*(algebraMap K L a-z) * y - g := by
  obtain ⟨l, hl⟩ := f.exists_extend
  let w : ℕ → L := fun i => l (X^i)
  refine ⟨probe z w, probe_deriv hz w ?_⟩
  intro i hi
  have hmem : (X^i : K[X]) ∈ degreeLT K 9 := by
    rw [mem_degreeLT, degree_X_pow]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hi)
  have h := hf ⟨_, hmem⟩
  rw [← hl, topCoeff_apply] at h
  change l (act a c (X^i)) = (l (X^i))′ + (X^i : K[X]).coeff 8 • g at h
  rw [act_X_pow, map_add, map_add, map_smul, map_smul, map_smul, coeff_X_pow] at h
  simp only [Algebra.smul_def, map_sub, map_mul, map_ofNat, map_natCast] at h
  unfold w
  by_cases he : i = 8
  · simpa [he] using (eq_sub_of_add_eq h.symm)
  · simpa [he, Ne.symm he] using (eq_sub_of_add_eq h.symm)

theorem quotient_deriv {r y g b : L} (hr : r ≠ 0)
    (hr' : r′ = b * r) (hy : y′ = b * y - g) :
    (-(y/r))′ = g / r := by
  rw [map_neg, Derivation.leibniz_div, hr', hy, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem no_graph (hz : z′ = algebraMap K L c + algebraMap K L a * z - z^2)
    (hb : B′ = 8 * z * B) (hh : H′ = (algebraMap K L a - 2*z) * H)
    (hb0 : B ≠ 0) (hh0 : H ≠ 0)
    (θ : Derivation ℤ L L) (hδ : ∀ x : L, x′ = H * θ x)
    (hn : ∀ t, θ t ≠ g / (B * H^9)) :
    ¬ ∃ f : degreeLT K 9 →ₗ[K] L, ∀ p, f (onJets a c p) = (f p)′ + topCoeff K p • g := by
  rintro ⟨f, hf⟩
  obtain ⟨y, hy⟩ := probe_of_graph hz f hf
  have hr : (B * H^8)′ = 8*(algebraMap K L a-z) * (B * H^8) := by
    rw [Derivation.leibniz, hb, deriv_pow hh, smul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
    ring
  have h := quotient_deriv (mul_ne_zero hb0 (pow_ne_zero 8 hh0)) hr hy
  rw [hδ] at h
  apply hn (-(y / (B * H^8)))
  apply mul_left_cancel₀ hh0
  rw [h, show (9:ℕ) = 8 + 1 from rfl, pow_succ]
  field_simp

#print axioms topCoeff_apply
#print axioms act_X_pow
#print axioms probe_deriv
#print axioms probe_of_graph
#print axioms quotient_deriv
#print axioms no_graph

end DyadicNine.JetConnection
end
