import PlanarC43.CompactnessEstimates

noncomputable section
open Set Filter Topology
open scoped Topology

namespace PlanarC43

/-- Sequential Arzela-Ascoli in the
    compact-open topology.

    This abstract result avoids an
    explicit diagonal construction. -/
theorem compact_open_subsequence
    {X E : Type*}
    [MetricSpace X]
    [LocallyCompactSpace X]
    [SecondCountableTopology X]
    [MetricSpace E]
    [CompleteSpace E]
    [SecondCountableTopology E]
    (F : ℕ → C(X, E))
    (hEq : Equicontinuous
      (fun j x => F j x))
    (hPoint :
      ∀ x : X, ∃ Q : Set E,
        IsCompact Q ∧
        ∀ j : ℕ, F j x ∈ Q) :
    ∃ (G : C(X, E)) (φ : ℕ → ℕ),
      StrictMono φ ∧
      ∀ K : Set X, IsCompact K →
        TendstoUniformlyOn
          (fun j x => F (φ j) x)
          G atTop K := by

  let S : Set C(X, E) :=
    Set.range F

  -- Equicontinuity of the range
  -- follows from that of the sequence.

  have hEqRange :
      Equicontinuous
        (fun g : S => fun x : X => g.val x) := by

    intro x U hU

    filter_upwards [hEq x U hU] with y hy

    intro g

    obtain ⟨j, hj⟩ := g.property

    change (g.val x, g.val y) ∈ U

    rw [← hj]

    exact hy j

  -- Continuous maps form a closed
  -- subspace of the space of maps
  -- equipped with compact convergence.

  -- Compact subsets cover the entire space.
  have hcover :
      ⋃₀ {K : Set X | IsCompact K} =
        (Set.univ : Set X) := by

    apply Set.eq_univ_of_forall

    intro x

    apply Set.mem_sUnion.mpr

    refine ⟨{x}, ?_, ?_⟩

    · exact isCompact_singleton

    · simp

  -- Compact convergence is Hausdorff.
  letI : T2Space
      (UniformOnFun X E
        {K : Set X | IsCompact K}) :=
    UniformOnFun.t2Space_of_covering hcover

  have hEmbedding :
      IsClosedEmbedding
        (ContinuousMap.toUniformOnFunIsCompact :
          C(X, E) →
            UniformOnFun X E
              {K : Set X | IsCompact K}) :=
    (ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact).isClosedEmbedding

  -- Arzela-Ascoli: compactness
  -- of the closure of the range.

  have hCompact :
      IsCompact (closure S) := by

    apply
      ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
        (F := fun g : C(X, E) =>
          (g : X → E))
        (𝔖 := {K : Set X | IsCompact K})

    · intro K hK

      exact hK

    · exact hEmbedding

    · intro K hK

      exact hEqRange.equicontinuousOn K

    · intro K hK x hx

      obtain ⟨Q, hQ, hmem⟩ :=
        hPoint x

      refine ⟨Q, hQ, ?_⟩

      intro g hg

      obtain ⟨j, hj⟩ := hg

      rw [← hj]

      exact hmem j

  have hmem (j : ℕ) :
      F j ∈ closure S :=
    subset_closure ⟨j, rfl⟩

  obtain ⟨G, hG, φ, hφ, hlim⟩ :=
    hCompact.tendsto_subseq hmem

  refine ⟨G, φ, hφ, ?_⟩

  exact
    (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn).mp hlim


/-- The unit ball, viewed as a
    metric topological space. -/
abbrev UnitDisk :=
  ↥(B 1)


/-- Bundle each solution and its
    gradient into a single map. -/
def solutionGradientPair
    (v : ℕ → ScalarField)
    (j : ℕ)
    (x : UnitDisk) :
    ℝ × Plane :=
  (v j x.val, grad (v j) x.val)


/-- Every point of the unit disk
    lies strictly inside a compact
    concentric sub-ball. -/
theorem disk_interior_radius
    (x : UnitDisk) :
    ∃ σ : ℝ,
      0 < σ ∧
      σ < 1 ∧
      ‖x.val‖ < σ := by

  have hx : ‖x.val‖ < 1 := by

    simpa only [B, Metric.mem_ball,
      dist_zero_right]
      using x.property

  let σ : ℝ :=
    (‖x.val‖+1)/2

  have hn := norm_nonneg x.val

  refine ⟨σ, ?_, ?_, ?_⟩ <;>
    dsimp [σ] <;>
    linarith only [hx, hn]


/-- Uniform compact-ball estimates
    imply equicontinuity of the
    solution-gradient pairs. -/
theorem solutionGradientPair_equicontinuous
    (es : EvansSavin)
    (v : ℕ → ScalarField)
    (hv : ∀ j, InfinityHarmonic
      (B 1) (v j))
    (hosc : ∀ j,
      OscLE (v j) (B 1) 2) :
    Equicontinuous
      (solutionGradientPair v) := by

  obtain ⟨α, hα, hest⟩ :=
    uniform_compact_ball_estimates es

  intro x

  obtain ⟨σ, hσ, hσ1, hxσ⟩ :=
    disk_interior_radius x

  obtain ⟨L, K, hL, hK, hbounds⟩ :=
    hest σ hσ hσ1

  -- Common local continuity modulus.

  let b : UnitDisk → ℝ :=
    fun y =>
      L*dist y x +
        K*(dist y x)^α

  have hdcont :
      Continuous
        (fun y : UnitDisk => dist y x) :=
    continuous_id.dist continuous_const

  have hpcont :
      Continuous
        (fun t : ℝ => t^α) :=
    Real.continuous_rpow_const hα.le

  have hbcont : Continuous b :=
    (continuous_const.mul hdcont).add
      (continuous_const.mul
        (hpcont.comp hdcont))

  have hbzero : b x = 0 := by

    simp [b, Real.zero_rpow
      (ne_of_gt hα)]

  have hblim :
      Tendsto b (𝓝 x) (𝓝 0) := by

    have hh :
        Tendsto b (𝓝 x) (𝓝 (b x)) :=
      hbcont.continuousAt

    rw [hbzero] at hh

    exact hh

  apply
    Metric.equicontinuousAt_of_continuity_modulus
      b hblim (solutionGradientPair v)

  -- Nearby points lie in the same
  -- compact concentric sub-ball.

  let d : ℝ :=
    σ - ‖x.val‖

  have hd : 0 < d := by

    dsimp [d]

    linarith only [hxσ]

  have hnear :
      ∀ᶠ y : UnitDisk in 𝓝 x,
        y ∈ Metric.ball x d :=
    Metric.ball_mem_nhds x hd

  filter_upwards [hnear] with y hy

  intro j

  have hydist :
      dist y.val x.val < d :=
    hy

  have hynorm :
      ‖y.val‖ ≤ σ := by

    have hh :=
      dist_triangle
        y.val x.val (0 : Plane)

    rw [dist_zero_right,
      dist_zero_right] at hh

    dsimp [d] at hydist

    linarith only [hh, hydist]

  have hxmem :
      x.val ∈ Metric.closedBall
        (0 : Plane) σ := by

    simpa only [Metric.mem_closedBall,
      dist_zero_right] using hxσ.le

  have hymem :
      y.val ∈ Metric.closedBall
        (0 : Plane) σ := by

    simpa only [Metric.mem_closedBall,
      dist_zero_right] using hynorm

  have hreg :=
    hbounds (v j) (hv j) (hosc j)

  have hfun :=
    hreg.2.1 x.val hxmem
      y.val hymem

  have hgrad :=
    hreg.2.2 x.val hxmem
      y.val hymem

  change
    dist
      (v j x.val, grad (v j) x.val)
      (v j y.val, grad (v j) y.val)
        ≤ b y

  rw [Prod.dist_eq]

  apply max_le

  · have hh :
        dist (v j x.val) (v j y.val) ≤
          L*dist y x := by

      change
        dist (v j x.val) (v j y.val) ≤
          L*dist y.val x.val

      rw [dist_comm y.val x.val]

      exact hfun

    have hn :
        0 ≤ K*(dist y x)^α :=
      mul_nonneg hK.le
        (Real.rpow_nonneg
          dist_nonneg _)

    dsimp [b]

    linarith only [hh, hn]

  · have hh :
        dist
          (grad (v j) x.val)
          (grad (v j) y.val) ≤
            K*(dist y x)^α := by

      change
        dist
          (grad (v j) x.val)
          (grad (v j) y.val) ≤
            K*(dist y.val x.val)^α

      rw [dist_comm y.val x.val]

      exact hgrad

    have hn :
        0 ≤ L*dist y x :=
      mul_nonneg hL.le dist_nonneg

    dsimp [b]

    linarith only [hh, hn]


/-- Pointwise relative compactness
    of the solution-gradient pairs. -/
theorem solutionGradientPair_pointwiseCompact
    (es : EvansSavin)
    (v : ℕ → ScalarField)
    (hv : ∀ j,
      InfinityHarmonic (B 1) (v j))
    (habs : ∀ j, ∀ x ∈ B 1,
      |v j x| ≤ 1) :
    ∀ x : UnitDisk,
      ∃ Q : Set (ℝ × Plane),
        IsCompact Q ∧
        ∀ j, solutionGradientPair v j x ∈ Q := by

  obtain ⟨α, hα, hest⟩ :=
    uniform_compact_ball_estimates es

  intro x

  obtain ⟨σ, hσ, hσ1, hxσ⟩ :=
    disk_interior_radius x

  obtain ⟨L, K, hL, hK, hbounds⟩ :=
    hest σ hσ hσ1

  have hxmem :
      x.val ∈ Metric.closedBall
        (0 : Plane) σ := by

    simpa only [Metric.mem_closedBall,
      dist_zero_right] using hxσ.le

  let Q : Set (ℝ × Plane) :=
    Metric.closedBall 0 (max 1 L)

  refine ⟨Q,
    isCompact_closedBall _ _, ?_⟩

  intro j

  have hosc :
      OscLE (v j) (B 1) 2 :=
    oscillation_of_unit_amplitude
      (v j) (habs j)

  have hg :
      ‖grad (v j) x.val‖ ≤ L :=
    ((hbounds (v j) (hv j) hosc).1
      x.val hxmem).2

  have hf :=
    habs j x.val x.property

  change
    dist
      (v j x.val, grad (v j) x.val)
      (0 : ℝ × Plane) ≤ max 1 L

  rw [Prod.dist_eq]

  change
    max
      (dist (v j x.val) 0)
      (dist (grad (v j) x.val) 0)
        ≤ max 1 L

  rw [Real.dist_eq, sub_zero,
    dist_zero_right]

  exact max_le
    (hf.trans (le_max_left _ _))
    (hg.trans (le_max_right _ _))


/-- Simultaneous local compactness
    of solutions and gradients.

    The limiting gradient is not
    identified yet. -/
theorem solutionGradientPair_subsequence
    (es : EvansSavin)
    (v : ℕ → ScalarField)
    (hv : ∀ j,
      InfinityHarmonic (B 1) (v j))
    (habs : ∀ j, ∀ x ∈ B 1,
      |v j x| ≤ 1) :
    ∃ (G : C(UnitDisk, ℝ × Plane))
      (φ : ℕ → ℕ),
      StrictMono φ ∧
      ∀ K : Set UnitDisk, IsCompact K →
        TendstoUniformlyOn
          (fun j x =>
            solutionGradientPair v (φ j) x)
          G atTop K := by

  have hopen : IsOpen (B 1) :=
    Metric.isOpen_ball

  letI : LocallyCompactSpace UnitDisk :=
    (hopen.isOpenEmbedding_subtypeVal).locallyCompactSpace

  have hosc (j : ℕ) :
      OscLE (v j) (B 1) 2 :=
    oscillation_of_unit_amplitude
      (v j) (habs j)

  have hEq :=
    solutionGradientPair_equicontinuous
      es v hv hosc

  -- Equicontinuity implies continuity
  -- of every individual member.

  have hcont (j : ℕ) :
      Continuous (solutionGradientPair v j) := by

    apply continuous_iff_continuousAt.mpr

    intro x

    exact (hEq x).continuousAt j

  let F : ℕ → C(UnitDisk, ℝ × Plane) :=
    fun j =>
      ⟨solutionGradientPair v j, hcont j⟩

  have hPoint :=
    solutionGradientPair_pointwiseCompact
      es v hv habs

  exact compact_open_subsequence
    F hEq hPoint


#print axioms compact_open_subsequence
#print axioms disk_interior_radius
#print axioms solutionGradientPair_equicontinuous
#print axioms solutionGradientPair_pointwiseCompact
#print axioms solutionGradientPair_subsequence

end PlanarC43
