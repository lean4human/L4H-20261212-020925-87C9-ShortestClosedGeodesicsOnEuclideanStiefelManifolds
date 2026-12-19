import Target
import Final

open Matrix MeasureTheory
open scoped Matrix.Norms.Frobenius Interval

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro n p hp hn
  dsimp only
  constructor
  · intro c v h
    exact StiefelGeodesic.lower c v h.1 h.2.1
      (fun t => (h.2.2 t).1)
      (fun t => (h.2.2 t).2.1)
      (fun t => (h.2.2 t).2.2)
  · exact StiefelGeodesic.witness n p hp hn
