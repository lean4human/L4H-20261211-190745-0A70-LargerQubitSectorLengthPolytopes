import Mathlib

open scoped BigOperators

def wishpool_target_prop : Prop :=
  let pauliEntry (a : Fin 4) (x y : Fin 2) : ℂ :=
    if a = 0 then
      if x = y then 1 else 0
    else if a = 1 then
      if x = y then 0 else 1
    else if a = 2 then
      if x = y then 0 else if x = 0 then -Complex.I else Complex.I
    else
      if x = y then (if x = 0 then 1 else -1) else 0
  ∀ n : ℕ, 6 ≤ n →
    let sectorLength (ψ : (Fin n → Fin 2) → ℂ) (m : ℕ) : ℝ :=
      Finset.sum
        (Finset.univ.filter fun word : Fin n → Fin 4 =>
          (Finset.univ.filter fun i : Fin n => word i ≠ 0).card = m)
        (fun word =>
          (Complex.re (∑ x : Fin n → Fin 2, ∑ y : Fin n → Fin 2,
            star (ψ x) * (∏ i : Fin n, pauliEntry (word i) (x i) (y i)) * ψ y)) ^ 2)
    let sectorRange : Set (Fin n → ℝ) :=
      {s | ∃ ψ : (Fin n → Fin 2) → ℂ,
        (∑ x : Fin n → Fin 2, ‖ψ x‖ ^ 2) = 1 ∧
          ∀ m : Fin n, s m = sectorLength ψ (m.val + 1)}
    ∃ vertices : Finset (Fin n → ℝ),
      sectorRange = convexHull ℝ (vertices : Set (Fin n → ℝ))
