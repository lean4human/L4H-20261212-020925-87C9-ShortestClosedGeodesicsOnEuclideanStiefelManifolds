import Wirtinger
import Kinematics
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Matrix MeasureTheory
open scoped Matrix.Norms.Frobenius Interval

namespace StiefelGeodesic

variable {m n : Type*} [Fintype m] [Fintype n]

private theorem entry_deriv_complex {f : ℝ → Matrix m n ℝ} {v : Matrix m n ℝ} {t : ℝ}
    (h : HasDerivAt f v t) (i : m) (j : n) :
    HasDerivAt (fun s => (f s i j : ℂ)) (v i j : ℂ) t := by
  exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (entry_deriv h i j)

theorem matrix_wirtinger (c v a : ℝ → Matrix m n ℝ)
    (hc : Function.Periodic c 1)
    (hd : ∀ t, HasDerivAt c (v t) t)
    (hv : ∀ t, HasDerivAt v (a t) t) (ha : Continuous a) :
    (2 * Real.pi)^2 * (∫ t in (0 : ℝ)..1, ‖v t‖^2) ≤
      ∫ t in (0 : ℝ)..1, ‖a t‖^2 := by
  have hper (t : ℝ) : v (t + 1) = v t := by
    have hshift : HasDerivAt (fun s : ℝ => s+1) 1 t := (hasDerivAt_id t).add_const 1
    have h := (hd (t+1)).scomp t hshift
    have heq : c ∘ (fun t : ℝ => t+1) = c := funext hc
    rw [heq, one_smul] at h
    exact h.unique (hd t)
  have hvc : Continuous v := continuous_iff_continuousAt.mpr (fun t => (hv t).continuousAt)
  have hterm (i : m) (j : n) :
      (2 * Real.pi)^2 * (∫ t in (0 : ℝ)..1, (v t i j)^2) ≤
        ∫ t in (0 : ℝ)..1, (a t i j)^2 := by
    let f := fun t => (v t i j : ℂ)
    let g := fun t => (a t i j : ℂ)
    have hf (t : ℝ) : HasDerivAt f (g t) t := entry_deriv_complex (hv t) i j
    have hg : Continuous g := by
      exact Complex.continuous_ofReal.comp ((Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.continuous.comp ha)
    have hfp : f 1 = f 0 := by simpa [f] using congrArg (fun M : Matrix m n ℝ => (M i j : ℂ)) (hper 0)
    have hfcont : Continuous f := continuous_iff_continuousAt.mpr (fun t => (hf t).continuousAt)
    have hmean : (∫ t in (0 : ℝ)..1, f t) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => entry_deriv_complex (hd t) i j) (hfcont.intervalIntegrable 0 1)]
      have hp := hc 0
      simp only [zero_add] at hp
      rw [hp, sub_self]
    simpa [f,g,Complex.norm_real,Real.norm_eq_abs,sq_abs] using wirtinger_complex f g hf hg hfp hmean
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset m)) =>
    Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset n)) => hterm i j))
  have hi_v (i : m) (j : n) :
      IntervalIntegrable (fun t => (v t i j)^2) volume 0 1 :=
    (((Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.continuous.comp hvc).pow 2).intervalIntegrable 0 1
  have hi_a (i : m) (j : n) :
      IntervalIntegrable (fun t => (a t i j)^2) volume 0 1 :=
    (((Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.continuous.comp ha).pow 2).intervalIntegrable 0 1
  simp_rw [frob_sq]
  rw [intervalIntegral.integral_finsetSum, intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_finsetSum (fun j _ => hi_v _ j),
      intervalIntegral.integral_finsetSum (fun j _ => hi_a _ j), Finset.mul_sum]
    exact hsum
  · intro i _
    convert IntervalIntegrable.sum Finset.univ (fun j _ => hi_a i j) using 1
    funext t
    simp [Finset.sum_apply]
  · intro i _
    convert IntervalIntegrable.sum Finset.univ (fun j _ => hi_v i j) using 1
    funext t
    simp [Finset.sum_apply]

end StiefelGeodesic
