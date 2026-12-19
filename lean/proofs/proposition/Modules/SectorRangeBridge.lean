import EndpointStates
import MidpointPhysical

open scoped BigOperators

namespace ZeroA70

def targetPauliEntry (a : Fin 4) (x y : Fin 2) : ℂ :=
  if a = 0 then
    if x = y then 1 else 0
  else if a = 1 then
    if x = y then 0 else 1
  else if a = 2 then
    if x = y then 0 else if x = 0 then -Complex.I else Complex.I
  else
    if x = y then (if x = 0 then 1 else -1) else 0

theorem targetPauliEntry_eq : targetPauliEntry = ShadowQuantum.pauliEntry := by
  funext a x y
  fin_cases a <;> fin_cases x <;> fin_cases y <;> simp [targetPauliEntry, ShadowQuantum.pauliEntry]

noncomputable def realSectorLengthWith {n : ℕ} (entry : Fin 4 → Fin 2 → Fin 2 → ℂ)
    (ψ : (Fin n → Fin 2) → ℂ) (m : ℕ) : ℝ :=
  ∑ word ∈ Finset.univ.filter
      (fun word : Fin n → Fin 4 => (Finset.univ.filter fun i : Fin n => word i ≠ 0).card = m),
    (Complex.re (∑ x : Fin n → Fin 2, ∑ y : Fin n → Fin 2,
      star (ψ x) * (∏ i : Fin n, entry (word i) (x i) (y i)) * ψ y)) ^ 2

noncomputable def realSectorLength {n : ℕ} (ψ : ShadowQuantum.Config n → ℂ) (m : ℕ) : ℝ :=
  realSectorLengthWith ShadowQuantum.pauliEntry ψ m

def realSectorRangeWith (entry : Fin 4 → Fin 2 → Fin 2 → ℂ) (n : ℕ) :
    Set (Fin n → ℝ) :=
  {s | ∃ ψ : (Fin n → Fin 2) → ℂ,
    (∑ x : Fin n → Fin 2, ‖ψ x‖ ^ 2) = 1 ∧
    ∀ m : Fin n, s m = realSectorLengthWith entry ψ (m.val + 1)}

def realSectorRange (n : ℕ) : Set (Fin n → ℝ) :=
  realSectorRangeWith ShadowQuantum.pauliEntry n

private theorem pauli_expectation_re_sq {n : ℕ} (ψ : ShadowQuantum.Config n → ℂ)
    (word : Fin n → Fin 4) :
    (ShadowQuantum.expectation ψ (ShadowQuantum.pauliWord word)).re ^ 2 =
      ‖ShadowQuantum.expectation ψ (ShadowQuantum.pauliWord word)‖ ^ 2 := by
  have him : (ShadowQuantum.expectation ψ (ShadowQuantum.pauliWord word)).im = 0 := by
    rw [ShadowQuantum.expectation_as_dot]
    exact (ShadowQuantum.pauliWord_hermitian word).im_star_dotProduct_mulVec_self ψ
  rw [Complex.sq_norm, Complex.normSq_apply, him]
  ring

theorem realSectorLength_eq (ψ : ShadowQuantum.Config 6 → ℂ) (m : ℕ) :
    realSectorLength ψ m = ShadowQuantum.sectorLength ψ m := by
  unfold realSectorLength realSectorLengthWith ShadowQuantum.sectorLength
  exact Finset.sum_congr rfl fun word _ => pauli_expectation_re_sq ψ word

private theorem endpoint_sector_eq (ψ : ShadowQuantum.Config 6 → ℂ) (m : ℕ) :
    TwoA27.sectorLength ψ m = ShadowQuantum.sectorLength ψ m := rfl

theorem six_realSectorRange_not_convex : ¬ Convex ℝ (realSectorRange 6) := by
  intro hconv
  obtain ⟨ψ, hψ, hψ₁, hψ₂, hψ₃⟩ := TwoA27.attainable_zero_product_sector_triple
  obtain ⟨φ, hφ, hφ₁, hφ₂, hφ₃⟩ := TwoA27.attainable_triple_bell_sector_triple
  rw [endpoint_sector_eq] at hψ₁ hψ₂ hψ₃ hφ₁ hφ₂ hφ₃
  let a : Fin 6 → ℝ := fun m => realSectorLength ψ (m.val + 1)
  let b : Fin 6 → ℝ := fun m => realSectorLength φ (m.val + 1)
  have ha : a ∈ realSectorRange 6 := ⟨ψ, hψ, fun _ => rfl⟩
  have hb : b ∈ realSectorRange 6 := ⟨φ, hφ, fun _ => rfl⟩
  obtain ⟨ω, hω, hmid⟩ :=
    hconv ha hb (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have hh (m : Fin 6) :
      (1 / 2 : ℝ) * ShadowQuantum.sectorLength ψ (m.val + 1) +
        (1 / 2 : ℝ) * ShadowQuantum.sectorLength φ (m.val + 1) =
        ShadowQuantum.sectorLength ω (m.val + 1) := by
    have hm : (1 / 2 : ℝ) * realSectorLength ψ (m.val + 1) +
        (1 / 2 : ℝ) * realSectorLength φ (m.val + 1) =
        realSectorLength ω (m.val + 1) := hmid m
    simpa only [realSectorLength_eq] using hm
  have h₁ := hh 0
  have h₂ := hh 1
  have h₃ := hh 2
  change 1/2 * ShadowQuantum.sectorLength ψ 1 + 1/2 * ShadowQuantum.sectorLength φ 1 =
    ShadowQuantum.sectorLength ω 1 at h₁
  change 1/2 * ShadowQuantum.sectorLength ψ 2 + 1/2 * ShadowQuantum.sectorLength φ 2 =
    ShadowQuantum.sectorLength ω 2 at h₂
  change 1/2 * ShadowQuantum.sectorLength ψ 3 + 1/2 * ShadowQuantum.sectorLength φ 3 =
    ShadowQuantum.sectorLength ω 3 at h₃
  rw [hψ₁, hφ₁] at h₁
  rw [hψ₂, hφ₂] at h₂
  rw [hψ₃, hφ₃] at h₃
  exact ShadowQuantum.no_midpoint ω hω
    (by linarith only [h₁]) (by linarith only [h₂]) (by linarith only [h₃])

end ZeroA70
