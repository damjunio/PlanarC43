import PlanarC43.Inputs

namespace PlanarC43

/-! Section 5: logical interface for the first-crossing construction and
    the two limit branches. The reduction is proved conditionally below.
    The fields deliberately expose, rather than admit, missing analysis. -/

structure BlowupData where
  v : ScalarField
  seq : ℕ → ScalarField
  q : ℕ → Plane
  harmonic : InfinityHarmonic (B 1) v
  zero : v 0 = 0
  growth : LowerGrowth v
  seqHarmonic : ∀ j, InfinityHarmonic (B 1) (seq j)
  seqOsc : ∀ j, OscLE (seq j) (B 1) 2
  qNonzero : ∀ j, q j ≠ 0
  qSmall : ∀ r : ℝ, 0 < r → ∃ N : ℕ, ∀ j ≥ N, q j ∈ B r
  -- Quantified local C¹ convergence, using uniform bounds on smaller disks.
  convergence : ∀ r ε : ℝ, 0 < r → r < 1 → 0 < ε →
    ∃ N : ℕ, ∀ j ≥ N, ∀ x ∈ B r,
      |seq j x - v x| ≤ ε ∧ ‖grad (seq j) x - grad v x‖ ≤ ε
  divergent : ∀ C : ℝ, 0 < C → ∃ N : ℕ, ∀ j ≥ N,
    C * dist (q j) 0 ^ third < dist (grad (seq j) (q j)) (grad (seq j) 0)

/-- The first-crossing selection, compactness and stability of viscosity
    solutions produce this data if the normalized endpoint estimate fails. -/
def FirstCrossingCompactness : Prop :=
  ¬ NormalizedEndpoint → Nonempty BlowupData

def EventuallyLocalEndpoint (D : BlowupData) : Prop :=
  ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∃ N : ℕ, ∀ j ≥ N,
    HolderBound (grad (D.seq j)) (B r) third C

/-- The d=2 branch: Xu's critical classification + the lower growth bound
    + the fixed rescaling into Proposition 4.1. -/
def CriticalTransfer : Prop :=
  ∀ D : BlowupData, grad D.v 0 = 0 → EventuallyLocalEndpoint D

/-- A diverging pair cannot coexist with a uniform local endpoint estimate. -/
theorem no_bad_pair (D : BlowupData) (h : EventuallyLocalEndpoint D) : False := by
  obtain ⟨r, C, hr, hC, N, hN⟩ := h
  obtain ⟨Nq, hq⟩ := D.qSmall r hr
  obtain ⟨Nb, hb⟩ := D.divergent C hC
  let j := max N (max Nq Nb)
  have hj : N ≤ j := le_max_left _ _
  have hjq : Nq ≤ j := le_trans (le_max_left _ _) (le_max_right _ _)
  have hjb : Nb ≤ j := le_trans (le_max_right _ _) (le_max_right _ _)
  have hz : (0 : Plane) ∈ B r := by simpa [B] using hr
  exact (not_lt_of_ge (hN j hj (D.q j) (hq j hjq) 0 hz)) (hb j hjb)

/-- Nonzero branch, directly using Lemma 2.1 and C¹ convergence. -/
theorem nonzero_branch (hlocal : NonzeroSlope) (D : BlowupData)
    (h : grad D.v 0 ≠ 0) : EventuallyLocalEndpoint D := by
  have ha : 0 < ‖grad D.v 0‖ := norm_pos_iff.mpr h
  let m : ℝ := ‖grad D.v 0‖ / 2
  have hm : 0 < m := by dsimp [m]; positivity
  obtain ⟨r, C, hr, _, hC, hlocal'⟩ := hlocal 2 m (by norm_num) hm
  obtain ⟨N, hN⟩ := D.convergence (1/2) m (by norm_num) (by norm_num) hm
  refine ⟨r, C, hr, hC, N, ?_⟩
  intro j hj
  have hz : (0 : Plane) ∈ B (1/2) := by norm_num [B, Metric.mem_ball]
  have herr := (hN j hj 0 hz).2
  have htri : ‖grad D.v 0‖ ≤ ‖grad (D.seq j) 0‖ +
      ‖grad (D.seq j) 0 - grad D.v 0‖ := by
    have h' := norm_sub_le (grad (D.seq j) 0) (grad (D.seq j) 0 - grad D.v 0)
    simpa only [sub_sub_cancel] using h'
  have hm' : m ≤ ‖grad (D.seq j) 0‖ := by dsimp [m] at *; linarith
  exact hlocal' (D.seq j) (D.seqHarmonic j) (D.seqOsc j) hm'

/-- Section 5 reduction. No axioms or sorry are used in this proof candidate;
    the three explicit hypotheses are not yet established by Lean. -/
theorem endpoint_of_compactness (hcross : FirstCrossingCompactness)
    (hlocal : NonzeroSlope) (hcritical : CriticalTransfer) : NormalizedEndpoint := by
  by_contra h
  obtain ⟨D⟩ := hcross h
  by_cases hz : grad D.v 0 = 0
  · exact no_bad_pair D (hcritical D hz)
  · exact no_bad_pair D (nonzero_branch hlocal D hz)

end PlanarC43
