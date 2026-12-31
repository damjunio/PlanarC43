import PlanarC43.FirstCrossingRadius

noncomputable section
open Set Filter
open scoped Topology

namespace PlanarC43

/-- Exact normalization at the
    first-crossing radius. -/
def crossingField
    (u : ScalarField)
    (x : Plane)
    (r : ℝ) : ScalarField :=
  scaledField x r
    (8*r^fourThirds)⁻¹
    (-((8*r^fourThirds)⁻¹*u x)) u


/-- Algebraic representation of the
    normalized field. -/
theorem crossingField_value
    (u : ScalarField)
    (x ξ : Plane)
    (r : ℝ) :
    crossingField u x r ξ =
      (8*r^fourThirds)⁻¹ *
        (u (affinePoint x r ξ)-u x) := by

  simp only [crossingField, scaledField,
    smul_eq_mul]

  ring


/-- Uniformly bounded gradients on
    the closed half-ball.

    We use interior balls of radius 1/4
    to include the boundary of B(1/2). -/
theorem bounded_gradient_closed_half
    (es : EvansSavin) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (v : ScalarField),
        InfinityHarmonic (B 1) v →
        OscLE v (B 1) 2 →
        ∀ p : Plane, ‖p‖ ≤ 1/2 →
          ‖grad v p‖ ≤ C := by

  obtain ⟨C, hC, hcenter⟩ :=
    evansSavin_center_estimate es

  refine ⟨8*C, by positivity, ?_⟩

  intro v hv hosc p hp

  have hsub :
      Metric.ball p (1/4) ⊆ B 1 := by

    intro z hz

    have hzp :
        dist z p < 1/4 := hz

    have hp' :
        dist p 0 ≤ 1/2 := by

      simpa only [dist_zero_right]
        using hp

    have ht := dist_triangle z p 0

    change dist z 0 < 1

    linarith only [hzp, hp', ht]

  have hvsmall :
      InfinityHarmonic
        (Metric.ball p (1/4)) v :=
    infinityHarmonic_restrict
      (B 1) (Metric.ball p (1/4))
      v Metric.isOpen_ball hsub hv

  have hoscs :
      OscLE v (Metric.ball p (1/4)) 2 :=
    fun z hz y hy =>
      hosc z (hsub hz) y (hsub hy)

  have hh :=
    hcenter v p (1/4) 2
      (by norm_num) (by norm_num)
      hvsmall hoscs

  linarith only [hh]


/-- First-crossing normalization
    preserves harmonicity, amplitude,
    lower growth and the bad pair. -/
theorem first_crossing_normalization
    (es : EvansSavin)
    (hfail : ¬ NormalizedEndpoint)
    (H : ℝ)
    (hH : 0 < H) :
    ∃ (v : ScalarField) (q : Plane),
      InfinityHarmonic (B 1) v ∧
      v 0 = 0 ∧
      (∀ ξ ∈ B 1, |v ξ| ≤ 1) ∧
      q ≠ 0 ∧
      ‖q‖ ≤ 1/2 ∧
      H*(dist q 0)^third <
        dist (grad v q) (grad v 0) ∧
      (∀ t : ℝ, 0 < t → t ≤ 1 →
        2*dist q 0 ≤ t →
        t^fourThirds ≤
          sSup ((fun ξ => |v ξ|) '' B t)) := by

  obtain ⟨u, x, y, r, hu, hx, hy,
    hs, hsr, hrsmall, hbad,
    hcross, hlower⟩ :=
    exists_first_crossing_data
      es hfail (8*H) (by positivity)

  have hr : 0 < r := by
    linarith only [hs, hsr]

  let A : ℝ :=
    8*r^fourThirds

  have hA : 0 < A := by

    dsimp [A]

    exact mul_pos (by norm_num)
      (Real.rpow_pos_of_pos hr _)

  have hc : 0 < A⁻¹ :=
    inv_pos.mpr hA

  let v : ScalarField :=
    crossingField u x r

  let a' : Plane :=
    -(r⁻¹ • x)

  let q : Plane :=
    affinePoint a' r⁻¹ y

  have hzeroPoint :
      affinePoint x r 0 = x := by

    simp [affinePoint]

  have hback (z : Plane) :
      affinePoint x r
        (affinePoint a' r⁻¹ z) = z :=
    affinePoint_right_inverse
      x z r (ne_of_gt hr)

  have hqback :
      affinePoint x r q = y :=
    hback y

  have hxnorm :
      dist x 0 < 1/2 := hx

  have hx1 : x ∈ B 1 := by

    change dist x 0 < 1

    linarith only [hxnorm]

  -- The original crossing ball lies
  -- inside the unit ball.

  have hsub :
      Metric.ball x r ⊆ B 1 := by

    intro z hz

    have hzx : dist z x < r := hz

    have ht := dist_triangle z x 0

    change dist z 0 < 1

    linarith only
      [hzx, hrsmall, hxnorm, ht]

  have huSmall :
      InfinityHarmonic
        (Metric.ball x r) u :=
    infinityHarmonic_restrict
      (B 1) (Metric.ball x r)
      u Metric.isOpen_ball hsub hu.1

  have hv :
      InfinityHarmonic (B 1) v :=
    infinityHarmonic_rescale_ball
      u x r A⁻¹ (-(A⁻¹*u x))
      hr hc huSmall

  have hvalue (ξ : Plane) :
      v ξ =
        A⁻¹*(u (affinePoint x r ξ)-u x) :=
    crossingField_value u x ξ r

  have hvzero : v 0 = 0 := by

    rw [hvalue, hzeroPoint,
      sub_self, mul_zero]

  -- Every normalized point corresponds
  -- to a point of the crossing ball.

  have hmaps (ξ : Plane)
      (hξ : ξ ∈ B 1) :
      affinePoint x r ξ ∈
        Metric.ball x r := by

    have hh :
        ξ ∈ (affinePoint x r) ⁻¹'
          Metric.ball x r := by

      rw [affinePoint_preimage_ball
        x r hr]

      exact hξ

    exact hh

  have hbdd :
      BddAbove ((fun z : Plane =>
        |u z-u x|) '' Metric.ball x r) := by

    refine ⟨1, ?_⟩

    intro b hb

    obtain ⟨z, hz, rfl⟩ := hb

    exact hu.2 z (hsub hz) x hx1

  have hG (z : Plane)
      (hz : z ∈ Metric.ball x r) :
      |u z-u x| ≤ A := by

    have hh :
        |u z-u x| ≤
          centeredGrowth u x r :=
      le_csSup hbdd ⟨z, hz, rfl⟩

    rw [hcross] at hh

    exact hh

  have habs :
      ∀ ξ ∈ B 1, |v ξ| ≤ 1 := by

    intro ξ hξ

    rw [hvalue, abs_mul,
      abs_of_pos hc]

    calc
      _ ≤ A⁻¹*A :=
        mul_le_mul_of_nonneg_left
          (hG _ (hmaps ξ hξ)) hc.le

      _ = 1 :=
        inv_mul_cancel₀ (ne_of_gt hA)

  -- Geometry of the rescaled bad pair.

  have hdist :
      dist x y = r*dist q 0 := by

    rw [dist_comm x y]

    have hh :=
      affinePoint_dist x q 0 r hr

    simpa only [hqback, hzeroPoint]
      using hh

  have hqnonzero : q ≠ 0 := by

    intro hq

    rw [hq, dist_self, mul_zero]
      at hdist

    linarith only [hs, hdist]

  have hqhalf : ‖q‖ ≤ 1/2 := by

    have hh :
        2*(r*dist q 0) ≤ r := by

      simpa only [hdist] using hsr

    have hh' :
        r*dist q 0 ≤ r*(1/2) := by

      linarith only [hh]

    have hqdist :=
      (mul_le_mul_left hr).mp hh'

    simpa only [dist_zero_right]
      using hqdist

  -- Differentiability at the original
  -- bad-pair points follows from
  -- Evans-Savin.

  obtain ⟨CE, α, hCE, hα, hES⟩ :=
    es

  have hreg :=
    hES u 1 (by norm_num)
      hu.1 hu.2

  have hd :
      ∀ z ∈ B (1/2),
        DifferentiableAt ℝ u z := by

    intro z hz

    have hAt : ContDiffAt ℝ 1 u z :=
      hreg.1.contDiffAt
        (Metric.isOpen_ball.mem_nhds hz)

    exact hAt.differentiableAt
      (by norm_num)

  have hdq :
      DifferentiableAt ℝ u
        (affinePoint x r q) := by

    rw [hqback]

    exact hd y hy

  have hd0 :
      DifferentiableAt ℝ u
        (affinePoint x r 0) := by

    rw [hzeroPoint]

    exact hd x hx

  have hgq :
      grad v q =
        (A⁻¹*r) • grad u y := by

    have hh :=
      scaledField_gradient
        x r A⁻¹ (-(A⁻¹*u x))
        u q hdq

    rw [hqback] at hh

    exact hh

  have hg0 :
      grad v 0 =
        (A⁻¹*r) • grad u x := by

    have hh :=
      scaledField_gradient
        x r A⁻¹ (-(A⁻¹*u x))
        u 0 hd0

    rw [hzeroPoint] at hh

    exact hh

  have hcR :
      0 < A⁻¹*r :=
    mul_pos hc hr

  have hgdist :
      dist (grad v q) (grad v 0) =
        (A⁻¹*r) *
          dist (grad u x) (grad u y) := by

    rw [hgq, hg0]

    calc
      _ = (A⁻¹*r) *
          dist (grad u y) (grad u x) := by

        simp only [dist_eq_norm,
          ← smul_sub, norm_smul,
          Real.norm_eq_abs,
          abs_of_pos hcR]

      _ = _ := by

        rw [dist_comm
          (grad u y) (grad u x)]

  -- The Holder quotient changes
  -- by exactly the factor 1/8.

  have hrp : 0 < r^third :=
    Real.rpow_pos_of_pos hr _

  have hfactor :
      (A⁻¹*r) *
        ((8*H)*(dist x y)^third) =
          H*(dist q 0)^third := by

    rw [hdist,
      Real.mul_rpow hr.le dist_nonneg]

    dsimp [A]

    rw [(endpoint_power_cancellation
      r hr).1]

    field_simp [ne_of_gt hr,
      ne_of_gt hrp] <;> ring

  have hbad' :
      H*(dist q 0)^third <
        dist (grad v q) (grad v 0) := by

    rw [← hfactor, hgdist]

    exact mul_lt_mul_of_pos_left
      hbad hcR

  refine ⟨v, q, hv, hvzero, habs,
    hqnonzero, hqhalf, hbad', ?_⟩

  -- Transfer the lower growth condition.

  intro t ht htOne hqt

  have hrt : 0 < r*t :=
    mul_pos hr ht

  have hrtle : r*t ≤ r := by

    calc
      r*t ≤ r*1 :=
        mul_le_mul_of_nonneg_left
          htOne hr.le

      _ = r := mul_one _

  have hstart :
      2*dist x y ≤ r*t := by

    rw [hdist]

    have hh :=
      mul_le_mul_of_nonneg_left
        hqt hr.le

    linarith only [hh]

  have hlow :=
    hlower (r*t) hstart hrtle

  let S : ℝ :=
    sSup ((fun ξ : Plane =>
      |v ξ|) '' B t)

  have hsubt : B t ⊆ B 1 := by

    intro ξ hξ

    change dist ξ 0 < t at hξ
    change dist ξ 0 < 1

    exact lt_of_lt_of_le hξ htOne

  have hSb :
      BddAbove ((fun ξ : Plane =>
        |v ξ|) '' B t) := by

    refine ⟨1, ?_⟩

    intro b hb

    obtain ⟨ξ, hξ, rfl⟩ := hb

    exact habs ξ (hsubt hξ)

  have hSupper :
      centeredGrowth u x (r*t) ≤ A*S := by

    unfold centeredGrowth

    apply csSup_le

    · have hmem :
          x ∈ Metric.ball x (r*t) := by

        simpa only [Metric.mem_ball,
          dist_self] using hrt

      exact ⟨_, ⟨x, hmem, rfl⟩⟩

    · intro b hb

      obtain ⟨z, hz, rfl⟩ := hb

      let ξ : Plane :=
        affinePoint a' r⁻¹ z

      have hξback :
          affinePoint x r ξ = z :=
        hback z

      have hξ : ξ ∈ B t := by

        have hdz :
            dist z x < r*t := hz

        have hh :=
          affinePoint_dist x ξ 0 r hr

        rw [hξback, hzeroPoint] at hh

        rw [hh] at hdz

        change dist ξ 0 < t

        exact (mul_lt_mul_left hr).mp hdz

      have hvs : |v ξ| ≤ S :=
        le_csSup hSb
          ⟨ξ, hξ, rfl⟩

      have hid :
          A*|v ξ| = |u z-u x| := by

        rw [hvalue, hξback,
          abs_mul, abs_of_pos hc,
          ← mul_assoc,
          mul_inv_cancel₀ (ne_of_gt hA),
          one_mul]

      change |u z-u x| ≤ A*S

      rw [← hid]

      exact mul_le_mul_of_nonneg_left
        hvs hA.le

  have hpow :
      8*(r*t)^fourThirds =
        A*t^fourThirds := by

    rw [Real.mul_rpow hr.le ht.le]

    dsimp [A]

    ring

  rw [hpow] at hlow

  have hlast :
      A*t^fourThirds ≤ A*S :=
    hlow.trans hSupper

  exact (mul_le_mul_left hA).mp hlast


/-- An amplitude bound implies
    an oscillation bound of two. -/
theorem oscillation_of_unit_amplitude
    (v : ScalarField)
    (hv : ∀ ξ ∈ B 1, |v ξ| ≤ 1) :
    OscLE v (B 1) 2 := by

  intro x hx y hy

  have htri :
      |v x-v y| ≤ |v x|+|v y| :=
    abs_sub _ _

  linarith only [htri, hv x hx, hv y hy]


/-- Select normalized first-crossing data
    with an arbitrarily large quotient
    and arbitrarily small nonzero q. -/
theorem exists_small_normalized_crossing
    (es : EvansSavin)
    (hfail : ¬ NormalizedEndpoint)
    (H a : ℝ)
    (hH : 0 < H)
    (ha : 0 < a) :
    ∃ (v : ScalarField) (q : Plane),
      InfinityHarmonic (B 1) v ∧
      v 0 = 0 ∧
      (∀ ξ ∈ B 1, |v ξ| ≤ 1) ∧
      OscLE v (B 1) 2 ∧
      q ≠ 0 ∧
      q ∈ B a ∧
      H*(dist q 0)^third <
        dist (grad v q) (grad v 0) ∧
      (∀ t : ℝ, 0 < t → t ≤ 1 →
        2*dist q 0 ≤ t →
        t^fourThirds ≤
          sSup ((fun ξ => |v ξ|) '' B t)) := by

  obtain ⟨C, hC, hgrad⟩ :=
    bounded_gradient_closed_half es

  let L : ℝ :=
    max H (2*C/a^third)

  have hL : 0 < L :=
    lt_of_lt_of_le hH
      (le_max_left _ _)

  obtain ⟨v, q, hv, hz, habs,
    hq, hqhalf, hbad, hlower⟩ :=
    first_crossing_normalization
      es hfail L hL

  have hosc :
      OscLE v (B 1) 2 :=
    oscillation_of_unit_amplitude
      v habs

  have hgq :
      ‖grad v q‖ ≤ C :=
    hgrad v hv hosc q hqhalf

  have hg0 :
      ‖grad v 0‖ ≤ C :=
    hgrad v hv hosc 0 (by norm_num)

  have hupper :
      dist (grad v q) (grad v 0) ≤ 2*C := by

    rw [dist_eq_norm]

    have hh :=
      norm_sub_le (grad v q) (grad v 0)

    linarith only [hh, hgq, hg0]

  have hap : 0 < a^third :=
    Real.rpow_pos_of_pos ha _

  have hthird : 0 ≤ third := by
    norm_num [third]

  have hsmall : q ∈ B a := by

    change dist q 0 < a

    by_contra! hn

    have hp :
        a^third ≤ (dist q 0)^third :=
      Real.rpow_le_rpow
        ha.le hn hthird

    have hLa :
        2*C/a^third ≤ L :=
      le_max_right _ _

    have hh :
        2*C ≤ L*a^third :=
      (div_le_iff₀ hap).mp hLa

    have hh' :
        L*a^third ≤
          L*(dist q 0)^third :=
      mul_le_mul_of_nonneg_left
        hp hL.le

    linarith only
      [hh, hh', hbad, hupper]

  have hbadH :
      H*(dist q 0)^third <
        dist (grad v q) (grad v 0) := by

    apply lt_of_le_of_lt _ hbad

    exact mul_le_mul_of_nonneg_right
      (le_max_left H (2*C/a^third))
      (Real.rpow_nonneg dist_nonneg _)

  exact ⟨v, q, hv, hz, habs, hosc,
    hq, hsmall, hbadH, hlower⟩


#print axioms crossingField_value
#print axioms bounded_gradient_closed_half
#print axioms first_crossing_normalization
#print axioms oscillation_of_unit_amplitude
#print axioms exists_small_normalized_crossing

end PlanarC43
