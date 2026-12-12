import Mathlib

open MeasureTheory
open scoped Matrix.Norms.Frobenius

def wishpool_target_prop : Prop :=
  ∀ (n p : ℕ), 2 ≤ p → p + 2 ≤ n →
    let isNonconstantClosedGeodesic (c v : ℝ → Matrix (Fin n) (Fin p) ℝ) : Prop :=
      Function.Periodic c 1 ∧
      (∃ s t : ℝ, c s ≠ c t) ∧
      ∀ t : ℝ,
        (c t).transpose * c t = 1 ∧
        HasDerivAt c (v t) t ∧
        HasDerivAt v (-(c t * ((v t).transpose * v t))) t
    let length (v : ℝ → Matrix (Fin n) (Fin p) ℝ) : ℝ :=
      ∫ t in (0 : ℝ)..(1 : ℝ), ‖v t‖
    (∀ c v, isNonconstantClosedGeodesic c v → 2 * Real.pi ≤ length v) ∧
    (∃ c v, isNonconstantClosedGeodesic c v ∧ length v = 2 * Real.pi)
