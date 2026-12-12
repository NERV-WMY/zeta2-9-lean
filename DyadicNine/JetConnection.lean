module

public import DyadicNine.Darboux
public import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Ring

/-!
The eighth symmetric power in one polynomial variable Z. In the application
Z = T u / 2, a = T', c = T² P and the differential is δ = T ∂.
-/

@[expose] public noncomputable section
open Polynomial Differential

namespace DyadicNine.JetConnection

variable {K : Type*} [Field K] [Differential K]

/-- The operator representing differentiation modulo the algebraic part. -/
def act (a c : K) (p : K[X]) : K[X] :=
  mapCoeffs p + (C c + C a * X - X^2) * derivative p + C 8 * X * p

theorem act_add (a c : K) (p q : K[X]) :
    act a c (p + q) = act a c p + act a c q := by
  unfold act
  rw [map_add, derivative_add]
  ring

theorem act_smul (a c k : K) (p : K[X]) :
    act a c (k • p) = k′ • p + k • act a c p := by
  simp only [act, smul_eq_C_mul, Derivation.leibniz, mapCoeffs_C, smul_eq_mul,
    derivative_C_mul]
  ring

theorem degree_act (a c : K) {p : K[X]} (hp : p.natDegree ≤ 8) :
    (act a c p).natDegree ≤ 8 := by
  rw [show act a c p = mapCoeffs p + C c * derivative p +
      C a * (X * derivative p) + X * (C 8 * p - X * derivative p) by unfold act; ring]
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  cases j with
  | zero => omega
  | succ i =>
    have hd := (natDegree_derivative_le p).trans (Nat.sub_le _ 1)
    rw [coeff_add, coeff_add, coeff_add, coeff_mapCoeffs,
      coeff_eq_zero_of_natDegree_lt (hp.trans_lt hj), map_zero,
      coeff_C_mul, coeff_eq_zero_of_natDegree_lt ((hd.trans hp).trans_lt hj),
      coeff_C_mul, Darboux.coeff_euler, coeff_eq_zero_of_natDegree_lt (hp.trans_lt hj),
      coeff_X_mul, coeff_sub, coeff_C_mul, Darboux.coeff_euler]
    rcases (Nat.le_of_lt_succ hj).eq_or_lt with h | h
    · rw [← h]
      simp
    · rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt h)]
      simp

theorem act_mem (a c : K) {p : K[X]} (hp : p ∈ degreeLT K 9) :
    act a c p ∈ degreeLT K 9 := by
  rw [mem_degreeLT, degree_lt_iff_coeff_zero] at hp ⊢
  have h := degree_act a c (natDegree_le_iff_coeff_eq_zero.mpr
    (show ∀ j, 8 < j → p.coeff j = 0 from fun j hj => hp j hj))
  exact fun j hj => coeff_eq_zero_of_natDegree_lt (h.trans_lt hj)

def onJets (a c : K) (p : degreeLT K 9) : degreeLT K 9 :=
  ⟨act a c p.val, act_mem a c p.property⟩

theorem act_one (a c : K) : act a c 1 = C 8 * X := by
  simp [act]

theorem derivative_act (a c : K) (p : K[X]) :
    derivative (act a c p) = act a c (derivative p) +
      (C a - C 2 * X) * derivative p + C 8 * p := by
  unfold act
  simp only [derivative_add, derivative_sub, derivative_mul,
    Darboux.derivative_mapCoeffs, derivative_C, derivative_X, derivative_X_sq]
  ring

/-- Commuting n+1 formal derivatives across the connection. -/
theorem iterate_act (a c : K) (p : K[X]) (n : ℕ) :
    derivative^[n+1] (act a c p) =
      act a c (derivative^[n+1] p) +
      C ((n:K) + 1) * (C a - C 2 * X) * derivative^[n+1] p +
      C (((n:K) + 1) * (8 - n)) * derivative^[n] p := by
  induction n with
  | zero => simpa using derivative_act a c p
  | succ n ih =>
    rw [Function.iterate_succ_apply' _ (n+1), ih, derivative_add, derivative_add,
      derivative_act, derivative_mul, derivative_C_mul, derivative_sub, derivative_C,
      derivative_C_mul, derivative_X, derivative_C_mul]
    simp only [Function.iterate_succ_apply', Nat.cast_succ, map_add, map_one, map_mul,
      map_sub, map_natCast, map_ofNat]
    ring

variable {L : Type*} [Field L] [Algebra K L] [Differential L] [DifferentialAlgebra K L]
  {a c : K} {z : L}

theorem eval_act (hz : z′ = algebraMap K L c + algebraMap K L a * z - z^2) (p : K[X]) :
    aeval z (act a c p) = (aeval z p)′ + 8 * z * aeval z p := by
  simp only [act, map_add, map_mul, map_sub, map_pow, aeval_X, aeval_C, map_ofNat,
    deriv_aeval_eq, hz]
  ring

theorem eval_iterate_act (hz : z′ = algebraMap K L c + algebraMap K L a * z - z^2)
    (p : K[X]) (n : ℕ) :
    aeval z (derivative^[n+1] (act a c p)) =
      (aeval z (derivative^[n+1] p))′ +
      (8 * z + ((n:L)+1) * (algebraMap K L a - 2*z)) * aeval z (derivative^[n+1] p) +
      ((n:L)+1) * (8 - n) * aeval z (derivative^[n] p) := by
  rw [iterate_act]
  simp only [map_add, map_sub, map_mul, eval_act hz, aeval_C, aeval_X,
    map_ofNat, map_natCast, map_one]
  ring

#print axioms act_add
#print axioms act_smul
#print axioms degree_act
#print axioms act_mem
#print axioms onJets
#print axioms act_one
#print axioms derivative_act
#print axioms iterate_act
#print axioms eval_act
#print axioms eval_iterate_act

end DyadicNine.JetConnection
end
