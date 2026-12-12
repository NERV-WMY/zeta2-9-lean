module

public import DyadicNine.TraceEquation
public import DyadicNine.TraceLoss
public import DyadicNine.UnitDisc
public import DyadicNine.WindowParity
public import DyadicNine.WindowPropagation
public import DyadicNine.CubicLattice
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
The finite trace gives simultaneous approximations on both cusps.
The same polynomial and the same truncation are used on every column.
-/

@[expose] public noncomputable section
namespace DyadicNine.DoubleParameter

open LevelTwo Ramanujan LaurentSign Polynomial TraceExpansion FiniteTrace Differential
local notation "L" => LaurentSeries ℚ
local notation "δ" => (fun w : L => w′)
attribute [local instance] diffL diffK diffKL diffE diffKE
set_option synthInstance.maxHeartbeats 175000
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

def cutoff (d : ℕ) := 20*(d+12)

def approxColumn (i k : ℕ) (f : L) : L := (dbl j)^k * δ^[i] f

theorem eval_delta (p : ℚ[X]) :
    (aeval (dbl j) p)′ = aeval (dbl j) (FiniteTrace.delta p) := by
  have he (P : ℚ[X]) : aeval (dbl j) P = algebraMap base L (aeval J P) := by
    induction P using Polynomial.induction_on with
    | C t => rw [aeval_C, aeval_C, RingHom.map_rat_algebraMap]
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | monomial n t ih =>
      rw [pow_succ, ← mul_assoc, map_mul, aeval_X, ih]
      conv_rhs => rw [map_mul, aeval_X, map_mul, map_J]
  rw [he, deriv_algebraMap, delta_aeval, map_mul, map_T, FiniteTrace.delta,
    map_mul, map_mul, map_sub, aeval_X, map_ofNat, he p.derivative]

theorem eval_jetSource (b : ℕ → ℚ) (N i k : ℕ) :
    approxColumn i k (aeval (dbl j) (FiniteTrace.source b N)) =
      aeval (dbl j) (jetSource b N i k) := by
  rw [approxColumn, jetSource, map_mul, map_pow, aeval_X]
  apply congrArg (_ * ·)
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, eval_delta]

theorem deriv_linear (a b t : L) (i : ℕ) :
    δ^[i] (2*a-(b-t)) = 2*δ^[i] a-(δ^[i] b-δ^[i] t) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [Function.iterate_succ_apply']
    rw [ih, two_mul, two_mul, map_sub, map_sub, map_add]

theorem approx_error (R : V →ₗ[base] L) (hr : ∀ w, R (nabla w) = (R w)′)
    {p q : L} {m : ℤ} (he : AtLeast m (2*R Y - (p-q))) (i k : ℕ) :
    AtLeast (m-2*i-2*k) (2*R (J^k • nabla^[i] Y) -
      (approxColumn i k p - approxColumn i k q)) := by
  have h : AtLeast (m-2*i) (δ^[i] (2*R Y - (p-q))) := by
    induction i with
    | zero => simpa using he
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact (deriv_bound ih).mono (by omega)
  have hy : δ^[i] (R Y) = R (nabla^[i] Y) := by
    clear h
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hr, ih]
  rw [deriv_linear, hy] at h
  have hh := (ord_J.pow k).lower.mul h
  rw [map_smul, Algebra.smul_def, map_pow, map_J, approxColumn, approxColumn,
    ← mul_sub, mul_left_comm (2:L), ← mul_sub]
  exact hh.mono (by omega)

variable {b : ℕ → ℚ} {c' : ℚ}

theorem seed_first (h : Expansion c' b) (N : ℕ) : AtLeast ((N:ℤ)-7)
    (2*row₀ c' Y - (aeval (dbl j) (FiniteTrace.source b N) - piece b N (dbl j) scaledX⁻¹)) := by
  rw [Y, DeltaIntegral.row₀_seed, map_mul, map_pow, trace_id, add_sub_cancel_right, ← mul_sub]
  have h₂ : ExactOrder 0 (2:L) := exactOrder_nat (n := 2) (by decide)
  exact (h₂.lower.mul (pos_error h N)).mono (by omega)

theorem seed_second (h : Expansion c' b) (N : ℕ) : AtLeast ((N:ℤ)-7)
    (2*row₁ c' Y - (piece b N (dbl j) inv₁ - piece b N (dbl j) inv₂)) := by
  rw [Y, DeltaIntegral.row₁_seed, oddShift, mul_left_comm (2:L),
    mul_div_cancel₀ _ (show (2:L) ≠ 0 from (exactOrder_nat (n := 2) (by decide)).ne),
    mul_sub, sub_sub_sub_comm]
  exact (plus_error h N).sub (minus_error h N)

theorem first_error (h : Expansion c' b) (d : ℕ) (i : Fin 9) (k : Fin d) :
    AtLeast (18*(d:ℤ)+218) (2*row₀ c' (column d (.inr (i,k))) -
      (aeval (dbl j) (jetSource b (cutoff d) i.val k.val) -
       approxColumn i.val k.val (piece b (cutoff d) (dbl j) scaledX⁻¹))) := by
  rw [← eval_jetSource, column]
  apply (approx_error _ (row₀_step c') (seed_first h (cutoff d)) i.val k.val).mono
  unfold cutoff
  omega

theorem second_error (h : Expansion c' b) (d : ℕ) (i : Fin 9) (k : Fin d) :
    AtLeast (18*(d:ℤ)+218) (2*row₁ c' (column d (.inr (i,k))) -
      (approxColumn i.val k.val (piece b (cutoff d) (dbl j) inv₁) -
       approxColumn i.val k.val (piece b (cutoff d) (dbl j) inv₂))) := by
  rw [column]
  apply (approx_error _ (row₁_step c') (seed_second h (cutoff d)) i.val k.val).mono
  unfold cutoff
  omega

theorem exists_bounded_source (c : ℚ) (hc : (c : ℚ_[2]) = zetaTwoNine / 2) :
    ∃ b : ℕ → ℚ, Expansion c b ∧ ∀ N i k : ℕ, CoeffBound (cost N) (jetSource b N i k) := by
  obtain ⟨b,hb,he,hf⟩ := UnitDisc.exists_expansion c hc
  exact ⟨b,he,jet_bound (trace_mass_bound he hf hb hc)⟩

#print axioms eval_delta
#print axioms eval_jetSource
#print axioms deriv_linear
#print axioms approx_error
#print axioms seed_first
#print axioms seed_second
#print axioms first_error
#print axioms second_error
#print axioms exists_bounded_source

end DyadicNine.DoubleParameter
end
