import PlanarC43.ModelDegree

noncomputable section

open Set

namespace PlanarC43

/-- Specialization of Xu's critical-set finiteness
    result to a disk with boundary gradient gap.

    Literature input: Xu, Theorem 10.2. -/
def XuFiniteCriticalInput : Prop :=
  ∀ v : ScalarField,
    InfinityHarmonic (B 2) v →
    BoundaryGap v →
    {x : Plane | x ∈ B 1 ∧ Critical v x}.Finite


/-- Local index formula from Xu's angular covering
    and critical-point structure.

    The integer d is the degree of the critical
    profile. The local index is 1-d.

    Literature input: Xu, Theorems 1.2 and 10.1,
    together with Lemma 10.4. -/
def XuLocalIndexInput
    (D : PlanarDegreeTheory) : Prop :=
  ∀ v : ScalarField,
    InfinityHarmonic (B 2) v →
    BoundaryGap v →
    ∀ z ∈ B 1, Critical v z →
      ∃ d : ℕ, 2 ≤ d ∧
        ∃ r₀ : ℝ, 0 < r₀ ∧
          ∀ r : ℝ, 0 < r → r < r₀ →
            D.degree (grad v) z r =
              (1 : ℤ) - (d : ℤ)


/-- A finite set has positive separation
    from each of its points to the other points. -/
theorem finite_points_separated
    (S : Finset Plane)
    (z : Plane) :
    ∃ a : ℝ, 0 < a ∧
      ∀ w ∈ S, w ≠ z →
        a ≤ dist z w := by

  classical

  let A : Set Plane :=
    {w | w ∈ S ∧ w ≠ z}

  have hfinite : A.Finite :=
    S.finite_toSet.subset (by
      intro w hw
      exact hw.1)

  have hclosed : IsClosed A :=
    hfinite.isClosed

  have hz : z ∈ Aᶜ := by

    simp [A]

  obtain ⟨a, ha, hball⟩ :=
    Metric.isOpen_iff.mp hclosed.isOpen_compl
      z hz

  refine ⟨a, ha, ?_⟩

  intro w hw hwne

  by_contra! hlt

  have hwball : w ∈ Metric.ball z a := by

    change dist w z < a

    rwa [dist_comm]

  have hwc : w ∈ Aᶜ :=
    hball hwball

  exact hwc ⟨hw, hwne⟩


/-- Degree additivity and the negative local
    indices imply a unique critical point,
    with local index -1. -/
theorem single_critical_from_xu_indices
    (D : PlanarDegreeTheory)
    (es : EvansSavin)
    (xuFinite : XuFiniteCriticalInput)
    (xuIndex : XuLocalIndexInput D)
    (v : ScalarField)
    (ε : ℝ)
    (hε : ε ≤ 1 / 6)
    (hv : InfinityHarmonic (B 2) v)
    (hclose : GradClose v ε) :
    ∃ z : Plane,
      SingleCritical v z ∧
      BoundaryGap v ∧
      ∃ r : ℝ, 0 < r ∧
        Metric.closedBall z r ⊆ B (1 / 2) ∧
        D.degree (grad v) z r = -1 := by

  classical

  have hgap : BoundaryGap v :=
    boundary_gap_verified es v ε hε hv hclose

  have hfinite :
      {x : Plane | x ∈ B 1 ∧ Critical v x}.Finite :=
    xuFinite v hv hgap

  let S : Finset Plane :=
    hfinite.toFinset

  have hmem :
      ∀ x : Plane,
        x ∈ S ↔ x ∈ B 1 ∧ Critical v x := by

    intro x

    simp [S]

  -- All critical points lie in B_{1/2}.

  have hmemHalf :
      ∀ x : Plane,
        x ∈ S ↔
          x ∈ Metric.ball 0 (1 / 2) ∧
          grad v x = 0 := by

    intro x

    constructor

    · intro hxS

      obtain ⟨hx, hc⟩ := (hmem x).mp hxS

      exact ⟨
        critical_points_in_half_ball
          v ε hε hclose x hx hc,
        hc⟩

    · rintro ⟨hx, hc⟩

      apply (hmem x).mpr

      refine ⟨?_, hc⟩

      change dist x 0 < 1

      change dist x 0 < 1 / 2 at hx

      linarith

  -- Choose radii small enough to isolate each
  -- critical point, remain inside the half disk,
  -- and retain the local index formula.

  have hchoices :
      ∀ z : Plane,
        ∃ (d : ℕ) (ρ : ℝ),
          z ∈ S →
            2 ≤ d ∧
            0 < ρ ∧
            Metric.closedBall z ρ ⊆
              Metric.ball 0 (1 / 2) ∧
            (∀ x ∈ Metric.closedBall z ρ,
              grad v x = 0 → x = z) ∧
            (∀ w ∈ S, w ≠ z →
              3 * ρ ≤ dist z w) ∧
            D.degree (grad v) z ρ =
              (1 : ℤ) - (d : ℤ) := by

    intro z

    by_cases hz : z ∈ S

    · obtain ⟨hz1, hcrit⟩ :=
        (hmem z).mp hz

      have hzHalf :=
        critical_points_in_half_ball
          v ε hε hclose z hz1 hcrit

      have hzNorm : ‖z‖ < 1 / 2 := by

        simpa [B, Metric.mem_ball, dist_zero_right]
          using hzHalf

      obtain ⟨d, hd, r₀, hr₀, hidx⟩ :=
        xuIndex v hv hgap z hz1 hcrit

      obtain ⟨a, ha, hsep⟩ :=
        finite_points_separated S z

      let ρ : ℝ :=
        min (r₀ / 2)
          (min ((1 / 2 - ‖z‖) / 2) (a / 3))

      have hρ : 0 < ρ :=
        lt_min (by positivity)
          (lt_min (by linarith) (by positivity))

      have hρr : ρ < r₀ := by

        have hh : ρ ≤ r₀ / 2 :=
          min_le_left _ _

        linarith

      have hρmargin :
          ρ ≤ (1 / 2 - ‖z‖) / 2 :=
        (min_le_right _ _).trans
          (min_le_left _ _)

      have hρa : ρ ≤ a / 3 :=
        (min_le_right _ _).trans
          (min_le_right _ _)

      have hcontained :
          Metric.closedBall z ρ ⊆
            Metric.ball 0 (1 / 2) := by

        intro x hx

        change dist x z ≤ ρ at hx

        change dist x 0 < 1 / 2

        have ht := dist_triangle x z (0 : Plane)

        rw [dist_zero_right z] at ht

        linarith

      have hsep' :
          ∀ w ∈ S, w ≠ z →
            3 * ρ ≤ dist z w := by

        intro w hw hwne

        have hh := hsep w hw hwne

        linarith

      have hisolated :
          ∀ x ∈ Metric.closedBall z ρ,
            grad v x = 0 → x = z := by

        intro x hx hzero

        have hxHalf := hcontained hx

        have hxS : x ∈ S :=
          (hmemHalf x).mpr ⟨hxHalf, hzero⟩

        by_contra hne

        have hh := hsep' x hxS hne

        change dist x z ≤ ρ at hx

        rw [dist_comm x z] at hx

        linarith

      exact ⟨d, ρ, fun _ =>
        ⟨hd, hρ, hcontained,
          hisolated, hsep', hidx ρ hρ hρr⟩⟩

    · exact ⟨2, 1, fun h => False.elim (hz h)⟩

  choose d ρ hdata using hchoices

  -- The isolating closed disks are pairwise disjoint.

  have hdisjoint :
      ∀ z ∈ S, ∀ w ∈ S, z ≠ w →
        Disjoint
          (Metric.closedBall z (ρ z))
          (Metric.closedBall w (ρ w)) := by

    intro z hz w hw hne

    rw [Set.disjoint_left]

    intro x hxz hxw

    have hzρ := (hdata z hz).2.1

    have hwρ := (hdata w hw).2.1

    have hsepz :=
      (hdata z hz).2.2.2.2.1
        w hw hne.symm

    have hsepw :=
      (hdata w hw).2.2.2.2.1
        z hz hne

    change dist x z ≤ ρ z at hxz

    change dist x w ≤ ρ w at hxw

    have ht := dist_triangle z x w

    rw [dist_comm z x] at ht

    rw [dist_comm w z] at hsepw

    linarith

  have hlocal :
      ∀ z ∈ S,
        0 < ρ z ∧
        Metric.closedBall z (ρ z) ⊆
          Metric.ball 0 (1 / 2) ∧
        (∀ x ∈ Metric.closedBall z (ρ z),
          grad v x = 0 → x = z) := by

    intro z hz

    exact ⟨
      (hdata z hz).2.1,
      (hdata z hz).2.2.1,
      (hdata z hz).2.2.2.1⟩

  -- Continuity and boundary nonvanishing.

  have hcont :
      ContinuousOn (grad v)
        (Metric.closedBall (0 : Plane) (1 / 2)) := by

    apply
      (infinityHarmonic_gradient_continuousOn_two
        es v hv).mono

    intro x hx

    change dist x 0 ≤ 1 / 2 at hx

    change dist x 0 < 2

    linarith

  have hnonzero :
      ∀ x ∈ Metric.sphere (0 : Plane) (1 / 2),
        grad v x ≠ 0 := by

    intro x hx

    have hxnorm : ‖x‖ = 1 / 2 := by

      change dist x 0 = 1 / 2 at hx

      simpa [dist_zero_right] using hx

    have hn :=
      model_gradient_homotopy_nonzero
        v ε hε hclose 1
        (by norm_num) (by norm_num)
        x hxnorm

    rw [model_gradient_homotopy_one] at hn

    exact hn

  -- Apply the classical degree additivity theorem.

  have hdegree :=
    perturbed_gradient_degree_minus_one
      D es v ε hε hv hclose

  have hadd :=
    D.zero_index_additivity
      (grad v) 0 (1 / 2)
      (by norm_num)
      hcont hnonzero S hmemHalf
      ρ hlocal hdisjoint

  rw [hdegree] at hadd

  have heq :
      S.sum (fun z => D.degree (grad v) z (ρ z)) =
        S.sum (fun z => (1 : ℤ) - (d z : ℤ)) := by

    apply Finset.sum_congr rfl

    intro z hz

    exact (hdata z hz).2.2.2.2.2

  have hsum :
      S.sum (fun z => (1 : ℤ) - (d z : ℤ)) = -1 :=
    heq.symm.trans hadd.symm

  have hd : ∀ z ∈ S, 2 ≤ d z :=
    fun z hz => (hdata z hz).1

  -- A sum of negative integers equal to -1
  -- has exactly one summand.

  obtain ⟨z, hz, hd2⟩ :=
    singleCritical_of_index_sum
      v S d hmem hd hsum

  have hzS : z ∈ S :=
    (hmem z).mpr ⟨hz.1, hz.2.1⟩

  have hzidx :=
    (hdata z hzS).2.2.2.2.2

  rw [hd2] at hzidx

  norm_num at hzidx

  exact ⟨z, hz, hgap, ρ z,
    (hdata z hzS).2.1,
    (hdata z hzS).2.2.1,
    hzidx⟩


#print axioms finite_points_separated
#print axioms single_critical_from_xu_indices

end PlanarC43
