import MatrixCore
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue

open Matrix
open scoped Matrix.Norms.Frobenius

namespace StiefelGeodesic

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

theorem tangent_skew (c v : ℝ → Matrix m n ℝ)
    (hc : ∀ t, (c t)ᵀ * c t = 1) (hd : ∀ t, HasDerivAt c (v t) t)
    (t : ℝ) : ((v t)ᵀ * c t)ᵀ = -((v t)ᵀ * c t) := by
  ext i j
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ =>
    (entry_deriv (hd t) k i).mul (entry_deriv (hd t) k j))
  have heq : (fun s => ∑ k, c s k i * c s k j) =
      fun _ => (1 : Matrix n n ℝ) i j := by
    funext s
    simpa [Matrix.mul_apply] using congrFun (congrFun (hc s) i) j
  change HasDerivAt (fun s => ∑ k, c s k i * c s k j) _ t at h
  rw [heq] at h
  have hz := h.unique (hasDerivAt_const t ((1 : Matrix n n ℝ) i j))
  simp only [Matrix.transpose_apply, Matrix.mul_apply, Matrix.neg_apply]
  rw [Finset.sum_add_distrib] at hz
  have he : (∑ k, c t k i * v t k j) = ∑ k, v t k j * c t k i := by
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [he] at hz
  linarith

theorem energy_deriv (c v : ℝ → Matrix m n ℝ)
    (hc : ∀ t, (c t)ᵀ * c t = 1) (hd : ∀ t, HasDerivAt c (v t) t)
    (hv : ∀ t, HasDerivAt v (-(c t * ((v t)ᵀ * v t))) t) (t : ℝ) :
    HasDerivAt (fun s => ‖v s‖ ^ 2) 0 t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
      (entry_deriv (hv t) i j).pow 2))
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at h
  change HasDerivAt (fun s => ∑ i, ∑ j, v s i j ^ 2) _ t at h
  simp_rw [← frob_sq] at h
  convert h using 1
  have htrace := trace_skew_symm ((v t)ᵀ * c t) ((v t)ᵀ * v t)
    (tangent_skew c v hc hd t) (by simp [Matrix.transpose_mul])
  have hsum : (∑ i, ∑ j, 2 * v t i j * (-(c t * ((v t)ᵀ * v t))) i j) =
      -2 * (((v t)ᵀ * c t) * ((v t)ᵀ * v t)).trace := by
    rw [Matrix.mul_assoc, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.neg_apply]
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsum, htrace, mul_zero]

theorem speed_constant (c v : ℝ → Matrix m n ℝ)
    (hc : ∀ t, (c t)ᵀ * c t = 1) (hd : ∀ t, HasDerivAt c (v t) t)
    (hv : ∀ t, HasDerivAt v (-(c t * ((v t)ᵀ * v t))) t) :
    ∀ t, ‖v t‖ = ‖v 0‖ := by
  have hconst : ∀ t, ‖v t‖ ^ 2 = ‖v 0‖ ^ 2 := by
    intro t
    exact is_const_of_deriv_eq_zero
      (fun x => (energy_deriv c v hc hd hv x).differentiableAt)
      (fun x => (energy_deriv c v hc hd hv x).deriv) t 0
  intro t
  nlinarith [hconst t, norm_nonneg (v t), norm_nonneg (v 0)]

theorem acceleration_sq_le (C V : Matrix m n ℝ) (hc : Cᵀ * C = 1) :
    ‖-(C * (Vᵀ * V))‖^2 ≤ ‖V‖^4 := by
  rw [norm_neg, frob_mul_isometric C hc]
  have h := Matrix.frobenius_norm_mul Vᵀ V
  rw [Matrix.frobenius_norm_transpose] at h
  calc
    ‖Vᵀ * V‖^2 ≤ (‖V‖ * ‖V‖)^2 := pow_le_pow_left₀ (norm_nonneg _) h _
    _ = ‖V‖^4 := by ring

end StiefelGeodesic
