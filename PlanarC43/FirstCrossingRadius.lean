import PlanarC43.FirstCrossingGrowth

noncomputable section
open Set Filter
open scoped Topology

namespace PlanarC43

/-- The centered supremum can be
    parametrized over the fixed unit ball. -/
theorem centeredGrowth_unit_ball
    (u : ScalarField)
    (x : Plane)
    (r : ℝ)
    (hr : 0 < r) :
    centeredGrowth u x r =
      sSup ((fun ξ : Plane =>
        |u (affinePoint x r ξ)-u x|) ''
          B 1) := by

  unfold centeredGrowth

  apply congrArg (sSup : Set ℝ → ℝ)

  apply Set.ext

  intro a

  constructor

  · intro ha

    obtain ⟨z, hz, rfl⟩ := ha

    let ξ : Plane :=
      affinePoint (-(r⁻¹ • x)) r⁻¹ z

    have hback :
        affinePoint x r ξ = z :=
      affinePoint_right_inverse
        x z r (ne_of_gt hr)

    have hξ :
        ξ ∈ (affinePoint x r) ⁻¹'
          Metric.ball x r := by

      change affinePoint x r ξ ∈
        Metric.ball x r

      rw [hback]

      exact hz

    rw [affinePoint_preimage_ball
      x r hr] at hξ

    refine ⟨ξ, hξ, ?_⟩

    change
      |u (affinePoint x r ξ)-u x| =
        |u z-u x|

    rw [hback]

  · intro ha

    obtain ⟨ξ, hξ, rfl⟩ := ha

    have hh :
        ξ ∈ (affinePoint x r) ⁻¹'
          Metric.ball x r := by

      rw [affinePoint_preimage_ball
        x r hr]

      exact hξ

    have hmem :
        affinePoint x r ξ ∈
          Metric.ball x r := hh

    exact ⟨affinePoint x r ξ,
      hmem, rfl⟩


/-- Distance between points on the
    same radial segment. -/
theorem affinePoint_radius_dist
    (x ξ : Plane)
    (r s : ℝ) :
    dist (affinePoint x r ξ)
      (affinePoint x s ξ) =
      |r-s| * ‖ξ‖ := by

  have hh :
      affinePoint x r ξ -
        affinePoint x s ξ =
      (r-s) • ξ := by

    calc
      affinePoint x r ξ -
          affinePoint x s ξ =
        r • ξ - s • ξ := by

        unfold affinePoint

        abel

      _ = (r-s) • ξ :=
        (sub_smul r s ξ).symm

  calc
    dist (affinePoint x r ξ)
        (affinePoint x s ξ) =
      ‖affinePoint x r ξ -
        affinePoint x s ξ‖ :=
      dist_eq_norm _ _

    _ = ‖(r-s) • ξ‖ :=
      congrArg (fun z : Plane => ‖z‖) hh

    _ = |r-s| * ‖ξ‖ := by

      rw [norm_smul, Real.norm_eq_abs]


/-- Centered growth is continuous
    for positive radii up to 1/4.

    Only continuity and the oscillation
    bound are needed. -/
theorem centeredGrowth_continuousOn
    (u : ScalarField)
    (x : Plane)
    (hu : Normalized u)
    (hx : x ∈ B (1/2)) :
    ContinuousOn
      (centeredGrowth u x)
      (Ioc 0 (1/4 : ℝ)) := by

  let S : Set Plane :=
    Metric.closedBall x (1/4)

  have hxn : dist x 0 < 1/2 := hx

  have hsub : S ⊆ B 1 := by

    intro z hz

    have hzx :
        dist z x ≤ 1/4 := hz

    have ht :=
      dist_triangle z x 0

    change dist z 0 < 1

    linarith only [hzx, ht, hxn]

  have hx1 : x ∈ B 1 := by

    change dist x 0 < 1

    linarith only [hxn]

  have hcompact : IsCompact S :=
    isCompact_closedBall x (1/4)

  have hcont : ContinuousOn u S :=
    hu.1.1.mono hsub

  have hUC : UniformContinuousOn u S :=
    hcompact.uniformContinuousOn_of_continuous
      hcont

  have hzero : (0 : Plane) ∈ B 1 := by
    simp [B]

  -- Every point used in the fixed-ball
  -- parametrization belongs to S.

  have hmaps
      (r : ℝ)
      (hr : r ∈ Ioc 0 (1/4 : ℝ))
      (ξ : Plane)
      (hξ : ξ ∈ B 1) :
      affinePoint x r ξ ∈ S := by

    have hmem :
        ξ ∈ (affinePoint x r) ⁻¹'
          Metric.ball x r := by

      rw [affinePoint_preimage_ball
        x r hr.1]

      exact hξ

    have hh :
        dist (affinePoint x r ξ) x < r :=
      hmem

    change
      dist (affinePoint x r ξ) x ≤ 1/4

    exact hh.le.trans hr.2

  -- All the suprema are bounded above.

  have hbdd
      (r : ℝ)
      (hr : r ∈ Ioc 0 (1/4 : ℝ)) :
      BddAbove ((fun ξ : Plane =>
        |u (affinePoint x r ξ)-u x|) ''
          B 1) := by

    refine ⟨1, ?_⟩

    intro a ha

    obtain ⟨ξ, hξ, rfl⟩ := ha

    exact hu.2
      (affinePoint x r ξ)
      (hsub (hmaps r hr ξ hξ))
      x hx1

  apply Metric.continuousOn_iff.mpr

  intro s hs ε hε

  obtain ⟨δ, hδ, hmod⟩ :=
    Metric.uniformContinuousOn_iff.mp
      hUC (ε/2) (by positivity)

  refine ⟨δ, hδ, ?_⟩

  intro r hr hrs

  -- Compare the suprema in either
  -- direction using the same ξ.

  have hcompare
      (a b : ℝ)
      (ha : a ∈ Ioc 0 (1/4 : ℝ))
      (hb : b ∈ Ioc 0 (1/4 : ℝ))
      (hab : dist a b < δ) :
      centeredGrowth u x a ≤
        centeredGrowth u x b + ε/2 := by

    rw [centeredGrowth_unit_ball
          u x a ha.1,
        centeredGrowth_unit_ball
          u x b hb.1]

    apply csSup_le

    · exact ⟨_,
        ⟨0, hzero, rfl⟩⟩

    · intro t ht

      obtain ⟨ξ, hξ, rfl⟩ := ht

      change
        |u (affinePoint x a ξ)-u x| ≤
          sSup ((fun z : Plane =>
            |u (affinePoint x b z)-u x|) ''
              B 1) + ε/2

      have hξn : ‖ξ‖ < 1 := by

        simpa only [B, Metric.mem_ball,
          dist_zero_right] using hξ

      have hab' : |a-b| < δ := by

        simpa only [Real.dist_eq]
          using hab

      have hmul :
          |a-b| * ‖ξ‖ ≤ |a-b| := by

        have hh :=
          mul_le_mul_of_nonneg_left
            hξn.le (abs_nonneg (a-b))

        simpa only [mul_one] using hh

      have hnear :
          dist (affinePoint x a ξ)
            (affinePoint x b ξ) < δ := by

        calc
          dist (affinePoint x a ξ)
              (affinePoint x b ξ) =
            |a-b| * ‖ξ‖ :=
            affinePoint_radius_dist
              x ξ a b

          _ ≤ |a-b| := hmul

          _ < δ := hab'

      have herr :
          |u (affinePoint x a ξ) -
            u (affinePoint x b ξ)| <
              ε/2 := by

        have hh :=
          hmod
            (affinePoint x a ξ)
            (hmaps a ha ξ hξ)
            (affinePoint x b ξ)
            (hmaps b hb ξ hξ)
            hnear

        simpa only [Real.dist_eq]
          using hh

      have hsup :
          |u (affinePoint x b ξ)-u x| ≤
            sSup ((fun z : Plane =>
              |u (affinePoint x b z)-u x|) ''
                B 1) := by

        apply le_csSup (hbdd b hb)

        exact ⟨ξ, hξ, rfl⟩

      have htri :
          |u (affinePoint x a ξ)-u x| ≤
            |u (affinePoint x a ξ) -
              u (affinePoint x b ξ)| +
            |u (affinePoint x b ξ)-u x| := by

        have hh :=
          dist_triangle
            (u (affinePoint x a ξ))
            (u (affinePoint x b ξ))
            (u x)

        simpa only [Real.dist_eq]
          using hh

      linarith only [htri, herr, hsup]

  have h₁ :=
    hcompare r s hr hs hrs

  have hsr : dist s r < δ := by

    rw [dist_comm s r]

    exact hrs

  have h₂ :=
    hcompare s r hs hr hsr

  rw [Real.dist_eq]

  apply abs_lt.mpr

  constructor <;>
    linarith only [h₁, h₂, hε]


/-- The oscillation normalization
    bounds the centered supremum by one. -/
theorem centeredGrowth_le_one
    (u : ScalarField)
    (x : Plane)
    (r : ℝ)
    (hu : Normalized u)
    (hx : x ∈ B (1/2))
    (hr : 0 < r)
    (hrsmall : r ≤ 1/4) :
    centeredGrowth u x r ≤ 1 := by

  have hxn : dist x 0 < 1/2 := hx

  have hx1 : x ∈ B 1 := by

    change dist x 0 < 1

    linarith only [hxn]

  unfold centeredGrowth

  apply csSup_le

  · have hmem :
        x ∈ Metric.ball x r := by

      simpa only [Metric.mem_ball,
        dist_self] using hr

    exact ⟨_, ⟨x, hmem, rfl⟩⟩

  · intro a ha

    obtain ⟨z, hz, rfl⟩ := ha

    have hzx : dist z x < r :=
      hz

    have htri :=
      dist_triangle z x 0

    have hz1 : z ∈ B 1 := by

      change dist z 0 < 1

      linarith only
        [htri, hzx, hrsmall, hxn]

    exact hu.2 z hz1 x hx1


/-- Abstract first-zero selection.

    No monotonicity assumption is made. -/
theorem exists_first_zero
    (F : ℝ → ℝ)
    (a b : ℝ)
    (hab : a ≤ b)
    (hF : ContinuousOn F (Icc a b))
    (ha : 0 < F a)
    (hb : F b < 0) :
    ∃ r : ℝ,
      a ≤ r ∧
      r ≤ b ∧
      F r = 0 ∧
      ∀ t : ℝ, a ≤ t → t ≤ r →
        0 ≤ F t := by

  let Z : Set ℝ :=
    Icc a b ∩ F ⁻¹' ({0} : Set ℝ)

  -- The intermediate value theorem
  -- supplies at least one zero.

  have hzmem : (0 : ℝ) ∈
      Icc (F b) (F a) :=
    ⟨hb.le, ha.le⟩

  obtain ⟨z, hz, hFz⟩ :=
    intermediate_value_Icc'
      hab hF hzmem

  have hZnonempty : Z.Nonempty :=
    ⟨z, hz, hFz⟩

  -- The zero set is closed and
  -- contained in a compact interval.

  have hZclosed : IsClosed Z := by

    dsimp only [Z]

    first
    | exact hF.preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_singleton
    | exact hF.preimage_closed_of_closed
        isClosed_Icc isClosed_singleton

  have hZcompact : IsCompact Z :=
    isCompact_Icc.of_isClosed_subset
      hZclosed (fun _ ht => ht.1)

  obtain ⟨r, hr⟩ :=
    hZcompact.exists_isLeast hZnonempty

  have hrI : r ∈ Icc a b :=
    hr.1.1

  have hFr : F r = 0 :=
    hr.1.2

  refine ⟨r, hrI.1, hrI.2,
    hFr, ?_⟩

  intro t hat htr

  by_contra! hn

  have htr' : t < r := by

    apply lt_of_le_of_ne htr

    intro he

    rw [he, hFr] at hn

    exact (lt_irrefl 0) hn

  have hFt :
      ContinuousOn F (Icc a t) := by

    apply hF.mono

    intro q hq

    exact ⟨hq.1,
      hq.2.trans (htr.trans hrI.2)⟩

  have hzero :
      (0 : ℝ) ∈ Icc (F t) (F a) :=
    ⟨hn.le, ha.le⟩

  obtain ⟨q, hq, hFq⟩ :=
    intermediate_value_Icc'
      hat hFt hzero

  have hqZ : q ∈ Z :=
    ⟨⟨hq.1,
      hq.2.trans (htr.trans hrI.2)⟩,
      hFq⟩

  have hrq : r ≤ q :=
    hr.2 hqZ

  linarith only [hrq, hq.2, htr']


/-- Eight is strictly larger than
    the normalized growth at radius 1/4. -/
theorem crossing_threshold_eight :
    1 < 8*(1/4 : ℝ)^fourThirds := by

  let q : ℝ := (1/4 : ℝ)^third

  have hcube : q^3 = 1/4 :=
    third_power_cube
      (1/4) (by norm_num)

  have hq : 1/2 < q := by

    by_contra! hn

    have hh :
        q^3 ≤ (1/2 : ℝ)^3 := by

      have hq0 : 0 ≤ q :=
        Real.rpow_nonneg
          (by norm_num) _

      gcongr

    norm_num at hh

    linarith only [hcube, hh]

  have hp :
      (1/4 : ℝ)^fourThirds =
        (1/4)*q :=
    (endpoint_power_cancellation
      (1/4) (by norm_num)).1

  rw [hp]

  linarith only [hq]


/-- Select the first crossing for a
    normalized infinity-harmonic function. -/
theorem first_crossing_radius
    (u : ScalarField)
    (x : Plane)
    (a : ℝ)
    (hu : Normalized u)
    (hx : x ∈ B (1/2))
    (ha : 0 < a)
    (hasmall : a < 1/4)
    (hlarge :
      8*a^fourThirds <
        centeredGrowth u x a) :
    ∃ r : ℝ,
      a ≤ r ∧
      r ≤ 1/4 ∧
      centeredGrowth u x r =
        8*r^fourThirds ∧
      ∀ t : ℝ, a ≤ t → t ≤ r →
        8*t^fourThirds ≤
          centeredGrowth u x t := by

  let F : ℝ → ℝ :=
    fun t => centeredGrowth u x t -
      8*t^fourThirds

  have hcont :
      ContinuousOn
        (centeredGrowth u x)
        (Icc a (1/4 : ℝ)) := by

    apply (centeredGrowth_continuousOn
      u x hu hx).mono

    intro t ht

    exact ⟨lt_of_lt_of_le ha ht.1,
      ht.2⟩

  have hpow :
      Continuous (fun t : ℝ =>
        t^fourThirds) :=
    Real.continuous_rpow_const
      (by norm_num [fourThirds])

  have hfactor :
      Continuous (fun t : ℝ =>
        8*t^fourThirds) :=
    continuous_const.mul hpow

  have hF :
      ContinuousOn F
        (Icc a (1/4 : ℝ)) :=
    hcont.sub hfactor.continuousOn

  have hFa : 0 < F a := by

    dsimp [F]

    linarith only [hlarge]

  have hG :=
    centeredGrowth_le_one
      u x (1/4) hu hx
      (by norm_num) le_rfl

  have hthreshold :=
    crossing_threshold_eight

  have hFb : F (1/4) < 0 := by

    dsimp [F]

    linarith only [hG, hthreshold]

  obtain ⟨r, har, hrb, hFr, hpositive⟩ :=
    exists_first_zero
      F a (1/4) hasmall.le
      hF hFa hFb

  refine ⟨r, har, hrb, ?_, ?_⟩

  · dsimp [F] at hFr

    linarith only [hFr]

  · intro t hat htr

    have hh :=
      hpositive t hat htr

    dsimp [F] at hh

    linarith only [hh]


/-- Simultaneous selection of a bad
    pair and its first-crossing radius. -/
theorem exists_first_crossing_data
    (es : EvansSavin)
    (hfail : ¬ NormalizedEndpoint)
    (H : ℝ)
    (hH : 0 < H) :
    ∃ (u : ScalarField) (x y : Plane)
      (r : ℝ),
      Normalized u ∧
      x ∈ B (1/2) ∧
      y ∈ B (1/2) ∧
      0 < dist x y ∧
      2*dist x y ≤ r ∧
      r ≤ 1/4 ∧
      H*(dist x y)^third <
        dist (grad u x) (grad u y) ∧
      centeredGrowth u x r =
        8*r^fourThirds ∧
      (∀ t : ℝ,
        2*dist x y ≤ t → t ≤ r →
        8*t^fourThirds ≤
          centeredGrowth u x t) := by

  obtain ⟨u, x, y, hu, hx, hy,
    hs, hsSmall, hbad, hlarge⟩ :=
    exists_initial_crossing_data
      es hfail H 8 hH (by norm_num)

  have ha : 0 < 2*dist x y := by
    positivity

  have hasmall :
      2*dist x y < 1/4 := by

    linarith only [hsSmall]

  obtain ⟨r, har, hrsmall,
    hcross, hlower⟩ :=
    first_crossing_radius
      u x (2*dist x y)
      hu hx ha hasmall hlarge

  exact ⟨u, x, y, r, hu, hx, hy,
    hs, har, hrsmall,
    hbad, hcross, hlower⟩


#print axioms centeredGrowth_unit_ball
#print axioms affinePoint_radius_dist
#print axioms centeredGrowth_continuousOn
#print axioms centeredGrowth_le_one
#print axioms exists_first_zero
#print axioms crossing_threshold_eight
#print axioms first_crossing_radius
#print axioms exists_first_crossing_data

end PlanarC43
