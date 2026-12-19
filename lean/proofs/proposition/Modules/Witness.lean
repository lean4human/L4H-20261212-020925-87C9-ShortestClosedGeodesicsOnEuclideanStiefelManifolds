import MatrixCore
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Matrix MeasureTheory
open scoped Matrix.Norms.Frobenius Interval

namespace StiefelGeodesic

private def rotateFrame (n p : ℕ) (a b d : ℝ) : Matrix (Fin n) (Fin p) ℝ :=
  fun i j => if j.val = 0 then
    (if i.val = 0 then a else 0) + (if i.val = p then b else 0)
  else if i.val = j.val then d else 0

private theorem frame_decomp (n p : ℕ) (a b d : ℝ) :
    rotateFrame n p a b d =
      a • rotateFrame n p 1 0 0 + b • rotateFrame n p 0 1 0 + d • rotateFrame n p 0 0 1 := by
  ext i j
  by_cases hj : j.val = 0 <;> by_cases hi : i.val = 0 <;>
    by_cases hp : i.val = p <;> by_cases he : i.val = j.val <;>
      simp [rotateFrame,hj,hi,hp,he]

private theorem frame_gram (n p : ℕ) (hp : 0 < p) (hn : p < n) (a b d : ℝ) :
    (rotateFrame n p a b d)ᵀ * rotateFrame n p a b d =
      diagonal (fun j : Fin p => if j.val = 0 then a^2+b^2 else d^2) := by
  let z : Fin n := ⟨0,by omega⟩
  let q : Fin n := ⟨p,hn⟩
  let e : Fin p → Fin n := Fin.castLE (by omega)
  have hzq : z ≠ q := by intro h; have := congrArg Fin.val h; simp [z,q] at this; omega
  have hze (j : Fin p) (hj : j.val ≠ 0) : z ≠ e j := by
    intro h
    have := congrArg Fin.val h
    simp [z,e] at this
    omega
  have hqe (j : Fin p) : q ≠ e j := by
    intro h
    have := congrArg Fin.val h
    simp [q,e] at this
    omega
  have hentry (i : Fin n) (j : Fin p) :
      rotateFrame n p a b d i j =
        if j.val = 0 then (if i = z then a else 0) + (if i = q then b else 0)
        else if i = e j then d else 0 := by
    have hz : i = z ↔ i.val = 0 := Fin.ext_iff
    have hq : i = q ↔ i.val = p := Fin.ext_iff
    have he : i = e j ↔ i.val = j.val := Fin.ext_iff
    simp [rotateFrame,hz,hq,he]
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply,hentry,Matrix.diagonal_apply]
  by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
  · have he : i = j := Fin.ext (by omega)
    simp [hj,he,mul_add,add_mul,Finset.sum_add_distrib,ite_mul,mul_ite,hzq,Ne.symm hzq,pow_two]
  · have he : i ≠ j := by intro h; subst j; exact hj hi
    simp [hi,hj,he,add_mul,ite_mul,mul_ite,
      Ne.symm (hze j hj),Ne.symm (hqe j)]
  · have he : i ≠ j := by intro h; subst i; exact hi hj
    simp [hi,hj,he,mul_add,Finset.sum_add_distrib,ite_mul,mul_ite,
      hze i hi,hqe i]
  · by_cases he : i = j
    · subst j
      simp [hi,ite_mul,pow_two]
    · have hei : e i ≠ e j := fun h => he (Fin.ext (congrArg (fun x : Fin n => x.val) h))
      simp [hi,hj,he,ite_mul,mul_ite,Ne.symm hei]

private noncomputable def loop (n p : ℕ) (t : ℝ) : Matrix (Fin n) (Fin p) ℝ :=
  rotateFrame n p (Real.cos (2*Real.pi*t)) (Real.sin (2*Real.pi*t)) 1

private noncomputable def velocity (n p : ℕ) (t : ℝ) : Matrix (Fin n) (Fin p) ℝ :=
  rotateFrame n p (-(2*Real.pi)*Real.sin (2*Real.pi*t))
    ((2*Real.pi)*Real.cos (2*Real.pi*t)) 0

private theorem loop_periodic (n p : ℕ) : Function.Periodic (loop n p) 1 := by
  intro t
  unfold loop
  rw [show 2*Real.pi*(t+1) = 2*Real.pi*t+2*Real.pi by ring,
    Real.cos_add_two_pi,Real.sin_add_two_pi]

private theorem loop_nonconstant (n p : ℕ) (hp : 0 < p) (hn : p < n) :
    ∃ s t : ℝ, loop n p s ≠ loop n p t := by
  refine ⟨0,1/2,?_⟩
  intro h
  have he := congrArg (fun A : Matrix (Fin n) (Fin p) ℝ =>
    A ⟨0,by omega⟩ ⟨0,hp⟩) h
  have hzero : ¬ 0 = p := by omega
  simp [loop,rotateFrame,hzero] at he
  rw [show 2*Real.pi * (2:ℝ)⁻¹ = Real.pi by ring, Real.cos_pi] at he
  norm_num at he

private theorem loop_gram (n p : ℕ) (hp : 0 < p) (hn : p < n) (t : ℝ) :
    (loop n p t)ᵀ * loop n p t = 1 := by
  unfold loop
  rw [frame_gram n p hp hn]
  have h := Real.sin_sq_add_cos_sq (2*Real.pi*t)
  rw [show Real.cos (2*Real.pi*t)^2 + Real.sin (2*Real.pi*t)^2 = 1 by linarith]
  simp

private theorem velocity_gram (n p : ℕ) (hp : 0 < p) (hn : p < n) (t : ℝ) :
    (velocity n p t)ᵀ * velocity n p t =
      diagonal (fun j : Fin p => if j.val = 0 then (2*Real.pi)^2 else 0) := by
  unfold velocity
  rw [frame_gram n p hp hn]
  congr 1
  ext j
  have h := Real.sin_sq_add_cos_sq (2*Real.pi*t)
  have he : (-(2*Real.pi)*Real.sin (2*Real.pi*t))^2 +
      ((2*Real.pi)*Real.cos (2*Real.pi*t))^2 = (2*Real.pi)^2 := by
    rw [mul_pow,mul_pow,neg_sq,← mul_add,h,mul_one]
  rw [he]
  simp

private theorem loop_derivative (n p : ℕ) (t : ℝ) :
    HasDerivAt (loop n p) (velocity n p t) t := by
  have hlin : HasDerivAt (fun s : ℝ => 2*Real.pi*s) (2*Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2*Real.pi)
  have hcos := (Real.hasDerivAt_cos (2*Real.pi*t)).comp t hlin
  have hsin := (Real.hasDerivAt_sin (2*Real.pi*t)).comp t hlin
  have h := ((hcos.smul_const (rotateFrame n p 1 0 0)).add
    (hsin.smul_const (rotateFrame n p 0 1 0))).add_const (rotateFrame n p 0 0 1)
  have hf : loop n p = fun s => Real.cos (2*Real.pi*s) • rotateFrame n p 1 0 0 +
      Real.sin (2*Real.pi*s) • rotateFrame n p 0 1 0 + rotateFrame n p 0 0 1 := by
    funext s
    rw [loop,frame_decomp n p,one_smul]
  have hv : velocity n p t = (-Real.sin (2*Real.pi*t)*(2*Real.pi)) • rotateFrame n p 1 0 0 +
      (Real.cos (2*Real.pi*t)*(2*Real.pi)) • rotateFrame n p 0 1 0 := by
    unfold velocity
    rw [frame_decomp n p,zero_smul,add_zero]
    congr 1 <;> congr 1 <;> ring
  rw [hf,hv]
  exact h

private theorem accel_eq (n p : ℕ) (hp : 0 < p) (hn : p < n) (t : ℝ) :
    -(loop n p t * ((velocity n p t)ᵀ * velocity n p t)) =
      rotateFrame n p (-(2*Real.pi)^2 * Real.cos (2*Real.pi*t))
        (-(2*Real.pi)^2 * Real.sin (2*Real.pi*t)) 0 := by
  rw [velocity_gram n p hp hn t]
  ext i j
  rw [Matrix.neg_apply,Matrix.mul_diagonal]
  unfold loop rotateFrame
  by_cases hj : j.val = 0 <;> by_cases hi : i.val = 0 <;> by_cases hq : i.val = p <;>
    simp [hj,hi,hq,hp.ne',Ne.symm hp.ne'] <;> ring

private theorem velocity_derivative (n p : ℕ) (hp : 0 < p) (hn : p < n) (t : ℝ) :
    HasDerivAt (velocity n p) (-(loop n p t * ((velocity n p t)ᵀ * velocity n p t))) t := by
  have hlin : HasDerivAt (fun s : ℝ => 2*Real.pi*s) (2*Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2*Real.pi)
  have hcos := ((Real.hasDerivAt_cos (2*Real.pi*t)).comp t hlin).const_mul (2*Real.pi)
  have hsin := ((Real.hasDerivAt_sin (2*Real.pi*t)).comp t hlin).const_mul (-(2*Real.pi))
  have h := (hsin.smul_const (rotateFrame n p 1 0 0)).add
    (hcos.smul_const (rotateFrame n p 0 1 0))
  have hf : velocity n p = fun s => (-(2*Real.pi)*Real.sin (2*Real.pi*s)) • rotateFrame n p 1 0 0 +
      ((2*Real.pi)*Real.cos (2*Real.pi*s)) • rotateFrame n p 0 1 0 := by
    funext s
    rw [velocity,frame_decomp n p,zero_smul,add_zero]
  have hv : -(loop n p t * ((velocity n p t)ᵀ * velocity n p t)) =
      (-(2*Real.pi)*(Real.cos (2*Real.pi*t)*(2*Real.pi))) • rotateFrame n p 1 0 0 +
      ((2*Real.pi)*(-Real.sin (2*Real.pi*t)*(2*Real.pi))) • rotateFrame n p 0 1 0 := by
    rw [accel_eq n p hp hn t,frame_decomp n p,zero_smul,add_zero]
    congr 1 <;> congr 1 <;> ring
  rw [hv,hf]
  exact h

private theorem velocity_norm (n p : ℕ) (hp : 0 < p) (hn : p < n) (t : ℝ) :
    ‖velocity n p t‖ = 2*Real.pi := by
  have h := frob_sq_trace (velocity n p t)
  rw [velocity_gram n p hp hn t, Matrix.trace_diagonal] at h
  have hzero : (∑ j : Fin p, if j.val = 0 then (2*Real.pi)^2 else 0) = (2*Real.pi)^2 := by
    let z : Fin p := ⟨0,hp⟩
    have he (j : Fin p) : j.val = 0 ↔ j = z := by
      change j.val = z.val ↔ _
      exact Fin.ext_iff.symm
    simp_rw [he]
    simp
  rw [hzero] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 h

theorem witness (n p : ℕ) (hp : 2 ≤ p) (hn : p+2 ≤ n) :
    ∃ c v : ℝ → Matrix (Fin n) (Fin p) ℝ,
      (Function.Periodic c 1 ∧ (∃ s t : ℝ, c s ≠ c t) ∧
       ∀ t : ℝ, (c t)ᵀ * c t = 1 ∧ HasDerivAt c (v t) t ∧
        HasDerivAt v (-(c t * ((v t)ᵀ * v t))) t) ∧
      (∫ t in (0:ℝ)..(1:ℝ), ‖v t‖) = 2*Real.pi := by
  refine ⟨loop n p,velocity n p,⟨loop_periodic n p,loop_nonconstant n p (by omega) (by omega),?_⟩,?_⟩
  · intro t
    exact ⟨loop_gram n p (by omega) (by omega) t,loop_derivative n p t,
      velocity_derivative n p (by omega) (by omega) t⟩
  · simp_rw [velocity_norm n p (by omega) (by omega)]
    simp

end StiefelGeodesic
