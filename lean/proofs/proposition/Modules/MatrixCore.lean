import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Matrix
open scoped Matrix.Norms.Frobenius

namespace StiefelGeodesic

variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]

theorem frob_sq (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · simp [Real.norm_eq_abs, sq_abs]
  · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Real.rpow_nonneg (norm_nonneg _) _

theorem frob_sq_trace (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [frob_sq]
  unfold Matrix.trace
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
  exact Finset.sum_comm

theorem frob_mul_isometric [DecidableEq n] (A : Matrix m n ℝ)
    (hA : Aᵀ * A = 1) (B : Matrix n p ℝ) :
    ‖A * B‖ ^ 2 = ‖B‖ ^ 2 := by
  rw [frob_sq_trace, frob_sq_trace, Matrix.transpose_mul]
  congr 1
  calc
    (Bᵀ * Aᵀ) * (A * B) = Bᵀ * ((Aᵀ * A) * B) := by simp [Matrix.mul_assoc]
    _ = Bᵀ * B := by rw [hA, Matrix.one_mul]

theorem trace_skew_symm (S T : Matrix n n ℝ)
    (hS : Sᵀ = -S) (hT : Tᵀ = T) : (S * T).trace = 0 := by
  have h : (S * T).trace = -(S * T).trace := by
    calc
      (S * T).trace = ((S * T)ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = -(S * T).trace := by rw [Matrix.transpose_mul, hS, hT, Matrix.mul_neg, Matrix.trace_neg, Matrix.trace_mul_comm T S]
  linarith

theorem entry_deriv {f : ℝ → Matrix m n ℝ} {v : Matrix m n ℝ} {t : ℝ}
    (h : HasDerivAt f v t) (i : m) (j : n) :
    HasDerivAt (fun s => f s i j) (v i j) t := by
  let L := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
  exact L.hasFDerivAt.comp_hasDerivAt t h

end StiefelGeodesic
