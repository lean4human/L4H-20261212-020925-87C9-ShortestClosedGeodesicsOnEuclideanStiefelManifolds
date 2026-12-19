import LowerBound
import Witness

open Matrix MeasureTheory
open scoped Matrix.Norms.Frobenius Interval

namespace StiefelGeodesic

theorem lower {n p : ℕ} (c v : ℝ → Matrix (Fin n) (Fin p) ℝ)
    (hper : Function.Periodic c 1) (hnc : ∃ s t : ℝ, c s ≠ c t)
    (hc : ∀ t, (c t)ᵀ * c t = 1) (hd : ∀ t, HasDerivAt c (v t) t)
    (hv : ∀ t, HasDerivAt v (-(c t * ((v t)ᵀ * v t))) t) :
    2 * Real.pi ≤ ∫ t in (0 : ℝ)..1, ‖v t‖ := by
  let a := fun t => -(c t * ((v t)ᵀ * v t))
  have hcc : Continuous c := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun t => (hv t).continuousAt
  have ha : Continuous a := (hcc.matrix_mul (hvc.matrix_transpose.matrix_mul hvc)).neg
  have hspeed := speed_constant c v hc hd hv
  have hpos : 0 < ‖v 0‖ := by
    by_contra! h
    have hz : ‖v 0‖ = 0 := le_antisymm h (norm_nonneg _)
    have hvz (t : ℝ) : v t = 0 := norm_eq_zero.mp ((hspeed t).trans hz)
    obtain ⟨s,t,hst⟩ := hnc
    apply hst
    exact is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
      (fun x => (hd x).deriv.trans (hvz x)) s t
  have hw := matrix_wirtinger c v a hper hd hv ha
  simp_rw [hspeed] at hw
  have hac (t : ℝ) : ‖a t‖ ^ 2 ≤ ‖v 0‖ ^ 4 := by
    rw [← hspeed t]
    exact acceleration_sq_le (c t) (v t) (hc t)
  have hi := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0:ℝ) ≤ 1)
    (ha.norm.pow 2 |>.intervalIntegrable 0 1)
    (continuous_const.intervalIntegrable 0 1) (fun t _ => hac t)
  simp only [intervalIntegral.integral_const, sub_zero, one_smul] at hi hw
  have hsq : (2 * Real.pi)^2 * ‖v 0‖^2 ≤ ‖v 0‖^4 := hw.trans hi
  have hsq' : (2 * Real.pi)^2 ≤ ‖v 0‖^2 := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hpos)
    nlinarith only [hsq]
  simp_rw [hspeed]
  simp only [intervalIntegral.integral_const, sub_zero, one_smul]
  nlinarith [Real.pi_pos]

end StiefelGeodesic
