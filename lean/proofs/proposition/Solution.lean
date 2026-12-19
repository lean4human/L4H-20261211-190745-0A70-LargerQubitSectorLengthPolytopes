import Target
import SectorRangeBridge

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  unfold wishpool_target_prop at h
  obtain ⟨vertices, heq⟩ := h 6 (Nat.le_refl 6)
  change ZeroA70.realSectorRangeWith ZeroA70.targetPauliEntry 6 =
    convexHull ℝ (vertices : Set (Fin 6 → ℝ)) at heq
  rw [ZeroA70.targetPauliEntry_eq] at heq
  change ZeroA70.realSectorRange 6 = convexHull ℝ (vertices : Set (Fin 6 → ℝ)) at heq
  exact ZeroA70.six_realSectorRange_not_convex (heq ▸ convex_convexHull ℝ _)
