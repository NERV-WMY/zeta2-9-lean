module

public import DyadicNine.UnitDiscDigits
public import DyadicNine.UnitDiscLimit
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring

/-!
The unit-disc estimate. Finite geometric sums approximate each rational
function in the fixed-weight family with uniform precision. The Laurent
coefficient bounds pass to the extracted x-coefficients.
-/

@[expose] public noncomputable section
namespace DyadicNine.UnitDisc

open LevelTwo DeltaIntegral Polynomial
open DoubleParameter (shift_order)
local notation "L" => LaurentSeries ℚ

def geom (n : ℕ) : ℚ[X] := ∑ i ∈ Finset.range n, (1-(1+64*X))^i

theorem geom_eval (n : ℕ) : D * aeval x (geom n) = 1-(1-D)^n := by
  have h := mul_neg_geom_sum (1-D) n
  rw [sub_sub_cancel] at h
  simpa only [geom, map_sum, map_pow, map_sub, map_one, map_add, map_mul, map_ofNat, aeval_X,
    D] using h

theorem geom_near (n N : ℕ) : Bound n ((D * aeval x (geom n))^N-1) := by
  apply Bound.pow_near _ (Int.natCast_nonneg n)
  rw [geom_eval, sub_right_comm, sub_self, zero_sub]
  exact (D_near.pow n).neg.mono (by omega)

theorem geometric_approximation {f : L} {s : ℤ} (hf : Bound s f)
    (p : ℚ[X]) (N : ℕ) (h : f = aeval x p / D^N) : Approximable f := by
  intro t
  let n := (t-s).toNat
  have hp : f * D^N = aeval x p := (eq_div_iff (D_unit.pow N).ne_zero).mp h
  refine ⟨p * geom n ^ N, ?_⟩
  rw [map_mul, map_pow, ← hp, mul_assoc, ← mul_pow]
  have hm : t ≤ s + (n:ℤ) := by unfold n; omega
  convert (hf.mul (geom_near n N)).neg.mono hm using 1
  ring

theorem target_approximable {c : ℚ} (hc : (c : ℚ_[2]) = zetaTwoNine / 2) :
    Approximable (target c) := by
  intro t
  obtain ⟨a,ha⟩ := (uniform hc (max t (-5))).exists
  have hb : Bound (-5) (approximant a) := by
    simpa only [sub_sub_cancel] using
      (target_bound hc).sub (ha.mono (le_max_right _ _))
  obtain ⟨p,hp⟩ := EisensteinWeight.T_div_representation a
  obtain ⟨q,hq⟩ := geometric_approximation hb p (weight a/2+2) hp t
  exact ⟨q, by simpa only [sub_add_sub_cancel] using (ha.mono (le_max_left _ _)).add hq⟩

theorem power_order {f : L} (hf : f ∈ power) : AtLeast 0 f :=
  atLeast_iff.mpr (mem_power.mp hf).2

theorem target_order (c : ℚ) : AtLeast 0 (target c) := by
  rw [target, div_eq_mul_inv]
  exact (((power_order (B_unit.pow 4).mem).mul (shift_order c)).mul
    (power_order (D_unit.pow 2).inv_mem)).mono (by decide)

theorem target_mul (c : ℚ) : target c * D^2 = B^4 * shift c :=
  div_mul_cancel₀ _ (D_unit.pow 2).ne_zero

theorem B_head : B.coeff 0 = 1 := by
  change (Duplication.b : L).coeff ((0 : ℕ) : ℤ) = 1
  rw [LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact Duplication.init_b.1

theorem shift_head (c : ℚ) : (shift c).coeff 0 = c := by
  have h : Lambert.G.coeff 0 = 0 := by
    simpa using Lambert.coeff_G 0
  rw [shift, HahnSeries.coeff_add, LaurentSeries.algebraMap_apply, HahnSeries.C_apply,
    HahnSeries.coeff_single_same, h, add_zero]

theorem target_head (c : ℚ) : digits (target c) 0 = c := by
  have h := congrArg (fun f : L => f.coeff 0) (target_mul c)
  change (target c * D^2).coeff 0 = (B^4 * shift c).coeff 0 at h
  rw [head_mul (target_order c) (power_order (D_unit.pow 2).mem),
    head_mul (power_order (B_unit.pow 4).mem) (shift_order c),
    head_pow D_unit.mem, head_pow B_unit.mem, D_head, B_head, shift_head,
    one_pow, one_pow, mul_one, one_mul] at h
  exact h

theorem target_expansion (c : ℚ) : TraceExpansion.Expansion c (digits (target c)) := by
  intro N
  have h := (power_order (D_unit.pow 2).mem).mul (cut_order (target_order c) N)
  rw [mul_sub, mul_comm (D^2) (target c), target_mul] at h
  exact h.mono (by omega)

theorem exists_expansion (c : ℚ) (hc : (c : ℚ_[2]) = zetaTwoNine / 2) :
    ∃ b : ℕ → ℚ, b 0 = c ∧ TraceExpansion.Expansion c b ∧ TraceTail.Fades b :=
  ⟨digits (target c), target_head c, target_expansion c, (target_approximable hc).fades⟩

#print axioms geom_eval
#print axioms geom_near
#print axioms geometric_approximation
#print axioms target_approximable
#print axioms power_order
#print axioms target_order
#print axioms target_mul
#print axioms B_head
#print axioms shift_head
#print axioms target_head
#print axioms target_expansion
#print axioms exists_expansion

end DyadicNine.UnitDisc
end
