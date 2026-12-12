module

public import DyadicNine.ArchExtractColumns
public import DyadicNine.DiscOperations

/-!
The two cusp evaluations and the divided logarithm evaluations remain
summable at every derivative step. The hypotheses are convergence
of five fixed Laurent series on the punctured unit disc.
-/

@[expose] public noncomputable section
namespace DyadicNine.Arch

open DoubleParameter LevelTwo Retention DiscLaurent
local notation "L" => LaurentSeries ℚ
attribute [local instance] LevelTwo.charL DoubleParameter.diffL
set_option synthInstance.maxHeartbeats 175000
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

theorem odd_shift_conv {s : ℚ} (hs : Conv (shift s)) : Conv (oddShift s) := by
  have ht := Conv.rat ((2 : ℚ)⁻¹)
  rw [map_inv₀, map_ofNat] at ht
  rw [oddShift, div_eq_mul_inv]
  exact (hs.sub hs.sign).mul ht

theorem first_orbit_conv {s : ℚ} (hb : Conv b₄) (hH : Conv H) (hs : Conv (shift s)) (i : ℕ) :
    Conv (row₀ s (nabla^[i] Y)) := by
  induction i with
  | zero =>
    rw [Function.iterate_zero_apply, Y, DeltaIntegral.row₀_seed, map_mul, map_pow]
    exact hb.mul hs.doubled
  | succ i ih =>
    rw [Function.iterate_succ_apply', row₀_step, scaled]
    exact hH.mul ih.half

theorem second_orbit_conv {s : ℚ} (hb : Conv b₄) (hH : Conv H) (hs : Conv (shift s)) (i : ℕ) :
    Conv (row₁ s (nabla^[i] Y)) := by
  induction i with
  | zero =>
    rw [Function.iterate_zero_apply, Y, DeltaIntegral.row₁_seed]
    exact hb.mul (odd_shift_conv hs)
  | succ i ih =>
    rw [Function.iterate_succ_apply', row₁_step, scaled]
    exact hH.mul ih.half

theorem logs_orbit_conv (hb : Conv b₄) (hH : Conv H) (i : ℕ) (u : Fin 9) :
    Conv (logs (nabla^[i] Y) u) := by
  induction i generalizing u with
  | zero =>
    change Conv (JetConnection.jet b₄ H z u.val (1 : Polynomial base))
    cases u.val with
    | zero =>
      rw [JetConnection.jet_zero, map_one, mul_one]
      exact hb
    | succ m =>
      rw [DeltaIntegral.jet_one_zero]
      exact Conv.zero
  | succ i ih =>
    rw [Function.iterate_succ_apply', logs_step, Pi.smul_apply, smul_eq_mul, JetSpan.step, Θ_half]
    refine hH.mul ((ih u).half.add ?_)
    unfold JetSpan.shift
    split
    · exact ih _
    exact Conv.zero

theorem raw_conv (s : ℚ) (hx : Conv LevelTwo.x) (hd : Conv (dual LevelTwo.x))
    (hb : Conv b₄) (hH : Conv H) (hs : Conv (shift s)) :
    ∀ b a, Conv (rawRow s b a) := by
  intro b a
  rcases a with a | i
  · rcases b with (_|_) | u
    · change Conv (row₀ s (DeltaIntegral.algebraicColumn a.val 0))
      rw [DeltaIntegral.row₀_algebraic, pow_zero, one_mul]
      exact (hx.pow _).doubled
    · change Conv (row₁ s (DeltaIntegral.algebraicColumn a.val 0))
      rw [DeltaIntegral.row₁_algebraic, pow_zero, one_mul]
      exact (hd.pow _).sign.sub (hd.pow _)
    · change Conv (logs (DeltaIntegral.algebraicColumn a.val 0) u)
      rw [DeltaIntegral.logs_algebraic, Pi.zero_apply]
      exact Conv.zero
  rw [raw_right]
  rcases b with (_|_) | u
  · exact first_orbit_conv hb hH hs i
  · exact second_orbit_conv hb hH hs i
  · exact logs_orbit_conv hb hH i u

#print axioms odd_shift_conv
#print axioms first_orbit_conv
#print axioms second_orbit_conv
#print axioms logs_orbit_conv
#print axioms raw_conv

end DyadicNine.Arch
end

