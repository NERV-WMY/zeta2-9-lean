module

public import DyadicNine.TraceScales
public import DyadicNine.TracePolynomials
public import DyadicNine.TraceAverage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
An entirely finite proof of the coefficient recurrence. Approximation
of the inverse germ is controlled on the two actual Laurent sheets.
-/

@[expose] public noncomputable section
namespace DyadicNine.DoubleParameter

open LevelTwo Ramanujan LaurentSign NewtonTrace Polynomial TraceExpansion FiniteTrace
local notation "L" => LaurentSeries ℚ
local instance fixedRat : Algebra ℚ L := inferInstance
attribute [local instance] LevelTwo.charL
attribute [local instance 2000] fixedRat
set_option synthInstance.maxHeartbeats 175000
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {c' : ℚ} {b : ℕ → ℚ}

theorem eval_inv₁ (b : ℕ → ℚ) (N : ℕ) :
    piece b N (dbl j) inv₁ = frame inv₁ * aeval x (cut b N) := by
  rw [piece, frame, inv₁_val, eval_cut, mul_assoc _ ((1+16*x)^2)]
  apply congrArg (_ * ·)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [BinaryTrace.term, TraceTail.mass, map_div₀, map_pow, map_ofNat, mul_pow]
  field_simp

theorem sign_piece (b : ℕ → ℚ) (N : ℕ) :
    sign (piece b N (dbl j) inv₁) = piece b N (dbl j) inv₂ := by
  simp only [piece, BinaryTrace.term, map_mul, map_add, map_sub, map_pow, map_one,
    map_ofNat, map_sum, sign_inv₁, sign_dbl, AlgHom.commutes]

theorem plus_error (h : Expansion c' b) (N : ℕ) :
    AtLeast ((N:ℤ)-7) (b₄ * shift c' - piece b N (dbl j) inv₁) := by
  rw [eval_inv₁]
  exact single_approx h N

theorem minus_error (h : Expansion c' b) (N : ℕ) :
    AtLeast ((N:ℤ)-7) (b₄ * sign (shift c') - piece b N (dbl j) inv₂) := by
  have hh := (plus_error h N).sign
  rw [map_sub, map_mul, sign_piece, b₄, map_pow, sign_dbl] at hh
  exact hh

theorem pair_id (b : ℕ → ℚ) (N : ℕ) :
    piece b N (dbl j) inv₁ + piece b N (dbl j) inv₂ =
      2 * (frame scaledX * aeval (dbl x) (pos b N)) :=
  eval_pair b N (z := dbl x) actual_triple scaledX_ne scaledJ

theorem trace_id (b : ℕ → ℚ) (N : ℕ) :
    aeval (dbl j) (FiniteTrace.source b N) =
      2 * (frame scaledX * aeval (dbl x) (pos b N)) + piece b N (dbl j) scaledX⁻¹ := by
  rw [eval_triple b N actual_triple, add_assoc, pair_id, add_comm]

theorem pos_error (h : Expansion c' b) (N : ℕ) :
    AtLeast ((N:ℤ)-7) (b₄ * dbl (shift c') - frame scaledX * aeval (dbl x) (pos b N)) := by
  have hh := (plus_error h N).add (minus_error h N)
  rw [sub_add_sub_comm, ← mul_add, avg_shift, pair_id, mul_left_comm b₄,
    ← mul_sub] at hh
  have ht : ExactOrder 0 (2:L) := exactOrder_nat (n := 2) (by decide)
  exact (hh.remove_left ht).mono (by omega)

theorem finite_equation (h : Expansion c' b) : TraceTail.Equation b := by
  intro n
  have h₁ := pos_error h (2*n)
  have h₂ := double_approx h (2*n)
  have hh := h₁.sub (h₂.mono (by omega))
  rw [sub_sub_sub_cancel_left, ← mul_sub] at hh
  have hc := TraceExpansion.compare ord_x₀ (cut b (2*n)) (pos b (2*n)) n
    ((hh.remove_left ord_frame₀).mono (by omega))
  rw [cut_coeff _ (by omega), pos_coeff] at hc
  exact hc

theorem trace_mass_bound (h : Expansion c' b) (hf : TraceTail.Fades b)
    (hb : b 0 = c') (hc : (c' : ℚ_[2]) = zetaTwoNine / 2) (i : ℕ) :
    TraceTail.V2 (8*(i:ℤ)+4-JetTail.loss i) (TraceTail.mass b i) :=
  TraceTail.mass_bound hf (finite_equation h) (TraceTail.initial (by rw [hb, hc])) i

#print axioms eval_inv₁
#print axioms sign_piece
#print axioms plus_error
#print axioms minus_error
#print axioms pair_id
#print axioms trace_id
#print axioms pos_error
#print axioms finite_equation
#print axioms trace_mass_bound

end DyadicNine.DoubleParameter
end
