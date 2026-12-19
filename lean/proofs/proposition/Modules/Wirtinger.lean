import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

open MeasureTheory Set Complex
open scoped Interval

namespace StiefelGeodesic

private theorem memLp_Ioc_of_continuous (f : ℝ → ℂ) (hf : Continuous f) :
    MemLp f 2 (volume.restrict (Ioc (0 : ℝ) 1)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1) hf.continuousOn
  apply MemLp.of_bound hf.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
  exact hC x (Ioc_subset_Icc_self hx)

theorem wirtinger_complex (f f' : ℝ → ℂ)
    (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : Continuous f')
    (hper : f 1 = f 0) (hmean : (∫ t in (0 : ℝ)..1, f t) = 0) :
    (2 * Real.pi)^2 * (∫ t in (0 : ℝ)..1, ‖f t‖^2) ≤
      ∫ t in (0 : ℝ)..1, ‖f' t‖^2 := by
  let hab : (0 : ℝ) < 1 := zero_lt_one
  have hfc : Continuous f := continuous_iff_continuousAt.mpr (fun t => (hf t).continuousAt)
  have hfL := hasSum_sq_fourierCoeffOn hab (memLp_Ioc_of_continuous f hfc)
  have hgL := hasSum_sq_fourierCoeffOn hab (memLp_Ioc_of_continuous f' hf')
  simp only [sub_zero, inv_one, one_smul] at hfL hgL
  have hzero : fourierCoeffOn hab f 0 = 0 := by
    rw [fourierCoeffOn_eq_integral]
    simp [hmean]
  have hterm (n : ℤ) : (2 * Real.pi)^2 * ‖fourierCoeffOn hab f n‖^2 ≤
      ‖fourierCoeffOn hab f' n‖^2 := by
    by_cases hn : n = 0
    · subst n
      simp [hzero]
    have heq := fourierCoeffOn_of_hasDerivAt hab (f := f) (f' := f') hn
      (fun x _ => hf x) (hf'.intervalIntegrable 0 1)
    simp [hper] at heq
    have hden : (-2 * (Real.pi : ℂ) * I * (n : ℂ)) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero) (Int.cast_ne_zero.mpr hn)
    have heq' : fourierCoeffOn hab f' n =
        (2 * (Real.pi : ℂ) * I * (n : ℂ)) * fourierCoeffOn hab f n := by
      have h := (eq_div_iff hden).mp (by simpa [div_eq_mul_inv, mul_comm] using heq :
        fourierCoeffOn hab f n = -fourierCoeffOn hab f' n / (-2 * (Real.pi : ℂ) * I * (n : ℂ)))
      linear_combination h
    rw [heq', norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg Real.pi_pos.le, Complex.norm_ofNat]
    have hn1 : 1 ≤ |(n : ℝ)| := by
      exact_mod_cast Int.one_le_abs hn
    rw [Complex.norm_intCast]
    have hmul := mul_le_mul_of_nonneg_right hn1 (norm_nonneg (fourierCoeffOn hab f n))
    have hmul2 := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 2 * Real.pi)
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    simpa [mul_assoc] using hmul2
  have hsum := (hfL.mul_left ((2 * Real.pi)^2)).summable.tsum_le_tsum hterm hgL.summable
  rwa [(hfL.mul_left ((2 * Real.pi)^2)).tsum_eq, hgL.tsum_eq] at hsum

end StiefelGeodesic
