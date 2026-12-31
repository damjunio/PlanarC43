import PlanarC43.CriticalTransfer

noncomputable section
open Set Filter
open scoped Topology

namespace PlanarC43

/-- The Evans-Savin gradient estimate
    at the center of an arbitrary ball.

    This does not use endpoint regularity. -/
theorem evansSavin_center_estimate
    (es : EvansSavin) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (u : ScalarField)
        (a : Plane) (R M : ℝ),
        0 < R →
        0 ≤ M →
        InfinityHarmonic
          (Metric.ball a R) u →
        OscLE u (Metric.ball a R) M →
        R*‖grad u a‖ ≤ C*M := by

  obtain ⟨C, α, hC, hα, hES⟩ := es

  refine ⟨C, hC, ?_⟩

  intro u a R M hR hM hu hosc

  let w : ScalarField :=
    scaledField a R 1 0 u

  let a' : Plane :=
    -(R⁻¹ • a)

  have hw :
      InfinityHarmonic (B 1) w :=
    infinityHarmonic_rescale_ball
      u a R 1 0 hR
      (by norm_num) hu

  have hwosc :
      OscLE w (B 1) M := by

    have hh :=
      rescale_ball_oscLE
        u a R 1 0 M hR
        (by norm_num) hosc

    simpa only [w, one_mul] using hh

  have hreg :=
    hES w M hM hw hwosc

  have hz :
      (0 : Plane) ∈ B (1/2) := by
    norm_num [B, Metric.mem_ball]

  have hAt : ContDiffAt ℝ 1 w 0 :=
    hreg.1.contDiffAt
      (Metric.isOpen_ball.mem_nhds hz)

  have hd : DifferentiableAt ℝ w 0 :=
    hAt.differentiableAt (by norm_num)

  have hg :
      ‖grad w 0‖ ≤ C*M :=
    hreg.2.1 0 hz

  -- Recover the original function
  -- using inverse affine coordinates.

  have hinv :
      affinePoint a' R⁻¹ a = 0 := by

    have hh :=
      affinePoint_left_inverse
        a (0 : Plane) R (ne_of_gt hR)

    simpa only [a', affinePoint,
      smul_zero, add_zero] using hh

  have hback :
      scaledField a' R⁻¹ 1 0 w = u := by

    funext x

    simp only [w, scaledField,
      one_smul, add_zero]

    exact congrArg u
      (affinePoint_right_inverse
        a x R (ne_of_gt hR))

  have hd' :
      DifferentiableAt ℝ w
        (affinePoint a' R⁻¹ a) := by

    rw [hinv]

    exact hd

  have hgrad :=
    scaledField_gradient
      a' R⁻¹ 1 0 w a hd'

  rw [hback, hinv, one_mul]
    at hgrad

  rw [hgrad, norm_smul,
    Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hR)]

  calc
    R*(R⁻¹*‖grad w 0‖) =
        ‖grad w 0‖ := by

      rw [← mul_assoc,
        mul_inv_cancel₀ (ne_of_gt hR),
        one_mul]

    _ ≤ C*M := hg


/-- Failure of the normalized endpoint
    estimate produces a bad gradient
    pair for every prescribed constant. -/
theorem exists_bad_gradient_pair
    (hfail : ¬ NormalizedEndpoint)
    (K : ℝ)
    (hK : 0 < K) :
    ∃ (u : ScalarField) (x y : Plane),
      Normalized u ∧
      x ∈ B (1/2) ∧
      y ∈ B (1/2) ∧
      x ≠ y ∧
      K*(dist x y)^third <
        dist (grad u x) (grad u y) := by

  by_contra h

  apply hfail

  refine ⟨K, hK, ?_⟩

  intro u hu x hx y hy

  by_contra! hbad

  have hxy : x ≠ y := by

    intro he

    have hz :
        dist (grad u x) (grad u y) = 0 := by

      rw [he, dist_self]

    have hn :
        0 ≤ K*(dist x y)^third :=
      mul_nonneg hK.le
        (Real.rpow_nonneg dist_nonneg _)

    linarith only [hbad, hz, hn]

  exact h ⟨u, x, y, hu,
    hx, hy, hxy, hbad⟩


/-- Bad pairs can be selected with
    arbitrarily small separation. -/
theorem exists_small_bad_gradient_pair
    (es : EvansSavin)
    (hfail : ¬ NormalizedEndpoint)
    (K a : ℝ)
    (hK : 0 < K)
    (ha : 0 < a) :
    ∃ (u : ScalarField) (x y : Plane),
      Normalized u ∧
      x ∈ B (1/2) ∧
      y ∈ B (1/2) ∧
      0 < dist x y ∧
      dist x y < a ∧
      K*(dist x y)^third <
        dist (grad u x) (grad u y) := by

  obtain ⟨C, α, hC, hα, hES⟩ := es

  let L : ℝ :=
    max K (2*C/(a^third))

  have hL : 0 < L :=
    lt_of_lt_of_le hK
      (le_max_left _ _)

  obtain ⟨u, x, y, hu, hx,
    hy, hxy, hbad⟩ :=
    exists_bad_gradient_pair
      hfail L hL

  have hs : 0 < dist x y :=
    dist_pos.mpr hxy

  have hreg :=
    hES u 1 (by norm_num)
      hu.1 hu.2

  have hgx :
      ‖grad u x‖ ≤ C := by

    simpa only [mul_one]
      using hreg.2.1 x hx

  have hgy :
      ‖grad u y‖ ≤ C := by

    simpa only [mul_one]
      using hreg.2.1 y hy

  have hgrad :
      dist (grad u x) (grad u y) ≤
        2*C := by

    rw [dist_eq_norm]

    have hh :=
      norm_sub_le (grad u x) (grad u y)

    linarith only [hgx, hgy, hh]

  have hthird :
      0 < third := by
    norm_num [third]

  have hap :
      0 < a^third :=
    Real.rpow_pos_of_pos ha _

  have hsmall :
      dist x y < a := by

    by_contra! hn

    have hp :
        a^third ≤ (dist x y)^third :=
      Real.rpow_le_rpow
        ha.le hn hthird.le

    have hLa :
        2*C/(a^third) ≤ L :=
      le_max_right _ _

    have hh :
        2*C ≤ L*a^third :=
      (div_le_iff₀ hap).mp hLa

    have hh' :
        L*a^third ≤
          L*(dist x y)^third :=
      mul_le_mul_of_nonneg_left
        hp hL.le

    linarith only [hh, hh',
      hbad, hgrad]

  refine ⟨u, x, y, hu, hx,
    hy, hs, hsmall, ?_⟩

  exact lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right
      (le_max_left K
        (2*C/(a^third)))
      (Real.rpow_nonneg dist_nonneg _))
    hbad


/-- Centered supremum appearing in
    the first-crossing argument. -/
def centeredGrowth
    (u : ScalarField)
    (x : Plane)
    (r : ℝ) : ℝ :=
  sSup ((fun z => |u z-u x|) ''
    Metric.ball x r)


/-- Large gradient differences force
    large centered growth.

    This is the quantitative estimate
    used before selecting a crossing. -/
theorem bad_pair_forces_centered_growth
    (es : EvansSavin) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (u : ScalarField) (x y : Plane),
        Normalized u →
        x ∈ B (1/2) →
        y ∈ B (1/2) →
        0 < dist x y →
        dist x y < 1/8 →
        dist x y *
          dist (grad u x) (grad u y) ≤
        4*C*centeredGrowth
          u x (2*dist x y) := by

  obtain ⟨C, hC, hcenter⟩ :=
    evansSavin_center_estimate es

  refine ⟨C, hC, ?_⟩

  intro u x y hu hx hy hs hsSmall

  let s : ℝ := dist x y

  let G : ℝ :=
    centeredGrowth u x (2*s)

  have hxs : dist x 0 < 1/2 := hx

  -- All the balls under consideration
  -- lie in the original unit ball.

  have hsub :
      Metric.ball x (2*s) ⊆ B 1 := by

    intro z hz

    have hzx : dist z x < 2*s := hz

    have ht := dist_triangle z x 0

    change dist z 0 < 1

    linarith only
      [ht, hzx, hxs, hsSmall]

  have hx1 : x ∈ B 1 := by

    change dist x 0 < 1

    linarith only [hxs]

  have hsubx :
      Metric.ball x s ⊆
        Metric.ball x (2*s) := by

    intro z hz

    change dist z x < s at hz
    change dist z x < 2*s

    linarith only [hz, hs]

  have hsuby :
      Metric.ball y s ⊆
        Metric.ball x (2*s) := by

    intro z hz

    have hzy : dist z y < s := hz

    have ht := dist_triangle z y x

    have hyx : dist y x = s :=
      dist_comm y x

    change dist z x < 2*s

    linarith only [ht, hzy, hyx]

  -- Bounds for the conditional supremum.

  have hbounded :
      BddAbove ((fun z : Plane =>
        |u z-u x|) ''
          Metric.ball x (2*s)) := by

    refine ⟨1, ?_⟩

    intro a ha

    obtain ⟨z, hz, rfl⟩ := ha

    exact hu.2 z (hsub hz) x hx1

  have hGbound (z : Plane)
      (hz : z ∈ Metric.ball x (2*s)) :
      |u z-u x| ≤ G := by

    unfold G centeredGrowth

    exact le_csSup hbounded
      ⟨z, hz, rfl⟩

  have hxmem :
      x ∈ Metric.ball x (2*s) := by

    change dist x x < 2*s

    rw [dist_self]

    linarith only [hs]

  have hG : 0 ≤ G := by

    have hh := hGbound x hxmem

    simpa only [sub_self, abs_zero]
      using hh

  -- Oscillation on both small balls
  -- is bounded by 2*G.

  have hosc :
      OscLE u (Metric.ball x (2*s))
        (2*G) := by

    intro z hz t ht

    have hzG := hGbound z hz
    have htG := hGbound t ht

    have htri :=
      dist_triangle (u z) (u x) (u t)

    rw [dist_comm (u x) (u t)]
      at htri

    simp only [dist_eq_norm,
      Real.norm_eq_abs] at htri

    linarith only [hzG, htG, htri]

  have hoscx :
      OscLE u (Metric.ball x s)
        (2*G) := by

    intro z hz t ht

    exact hosc z (hsubx hz)
      t (hsubx ht)

  have hoscy :
      OscLE u (Metric.ball y s)
        (2*G) := by

    intro z hz t ht

    exact hosc z (hsuby hz)
      t (hsuby ht)

  have hhx :
      InfinityHarmonic
        (Metric.ball x s) u :=
    infinityHarmonic_restrict
      (B 1) (Metric.ball x s)
      u Metric.isOpen_ball
      (fun _ hz => hsub (hsubx hz))
      hu.1

  have hhy :
      InfinityHarmonic
        (Metric.ball y s) u :=
    infinityHarmonic_restrict
      (B 1) (Metric.ball y s)
      u Metric.isOpen_ball
      (fun _ hz => hsub (hsuby hz))
      hu.1

  have hxbound :=
    hcenter u x s (2*G)
      hs (by positivity)
      hhx hoscx

  have hybound :=
    hcenter u y s (2*G)
      hs (by positivity)
      hhy hoscy

  have htri :
      dist (grad u x) (grad u y) ≤
        ‖grad u x‖+‖grad u y‖ := by

    rw [dist_eq_norm]

    exact norm_sub_le _ _

  have hmul :=
    mul_le_mul_of_nonneg_left
      htri hs.le

  change
    s*dist (grad u x) (grad u y) ≤
      4*C*G

  nlinarith only
    [hxbound, hybound, hmul]


/-- The initial large-growth radius
    and the divergent gradient pair
    can be selected simultaneously.

    Both thresholds H and K are
    arbitrary positive constants. -/
theorem exists_initial_crossing_data
    (es : EvansSavin)
    (hfail : ¬ NormalizedEndpoint)
    (H K : ℝ)
    (hH : 0 < H)
    (hK : 0 < K) :
    ∃ (u : ScalarField) (x y : Plane),
      Normalized u ∧
      x ∈ B (1/2) ∧
      y ∈ B (1/2) ∧
      0 < dist x y ∧
      dist x y < 1/8 ∧
      H*(dist x y)^third <
        dist (grad u x) (grad u y) ∧
      K*(2*dist x y)^fourThirds <
        centeredGrowth
          u x (2*dist x y) := by

  obtain ⟨C, hC, hgrowth⟩ :=
    bad_pair_forces_centered_growth es

  let L : ℝ :=
    max H (4*C*K*(2 : ℝ)^fourThirds)

  have hL : 0 < L :=
    lt_of_lt_of_le hH
      (le_max_left _ _)

  obtain ⟨u, x, y, hu, hx,
    hy, hs, hsSmall, hbad⟩ :=
    exists_small_bad_gradient_pair
      es hfail L (1/8)
      hL (by norm_num)

  let s : ℝ := dist x y

  have hsp : 0 ≤ s^third :=
    Real.rpow_nonneg hs.le _

  have hbadH :
      H*s^third <
        dist (grad u x) (grad u y) :=

    lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right
        (le_max_left H
          (4*C*K*(2 : ℝ)^fourThirds))
        hsp)
      hbad

  have hbadK :
      (4*C*K*(2 : ℝ)^fourThirds) *
        s^third <
      dist (grad u x) (grad u y) :=

    lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right
        (le_max_right H
          (4*C*K*(2 : ℝ)^fourThirds))
        hsp)
      hbad

  have hprod :=
    mul_lt_mul_of_pos_left
      hbadK hs

  have hupper :=
    hgrowth u x y hu hx hy
      hs hsSmall

  have hpow :
      s^fourThirds = s*s^third :=
    (endpoint_power_cancellation
      s hs).1

  have hpow₂ :
      (2*s)^fourThirds =
        (2 : ℝ)^fourThirds *
          (s*s^third) := by

    rw [Real.mul_rpow
      (by norm_num : (0 : ℝ) ≤ 2)
      hs.le, hpow]

  refine ⟨u, x, y, hu, hx, hy,
    hs, hsSmall, hbadH, ?_⟩

  change
    K*(2*s)^fourThirds <
      centeredGrowth u x (2*s)

  have hfactor : 0 < 4*C := by
    positivity

  apply (mul_lt_mul_left hfactor).mp

  rw [hpow₂]

  change
    s*dist (grad u x) (grad u y) ≤
      4*C*centeredGrowth u x (2*s)
    at hupper

  nlinarith only [hprod, hupper]


#print axioms evansSavin_center_estimate
#print axioms exists_bad_gradient_pair
#print axioms exists_small_bad_gradient_pair
#print axioms bad_pair_forces_centered_growth
#print axioms exists_initial_crossing_data

end PlanarC43
