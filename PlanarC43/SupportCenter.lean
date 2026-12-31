import PlanarC43.SupportGeometry

noncomputable section
open Filter
open scoped Topology

namespace PlanarC43

/-- The Aronsson inverse map is homogeneous
    of degree three. -/
theorem cubicInverse_smul
    (r : ℝ) (p : Plane) :
    cubicInverse (r • p) =
      r^3 • cubicInverse p := by

  apply PiLp.ext
  intro i
  fin_cases i

  · change
      (27/64 : ℝ) * (r * p 0)^3 =
        r^3 * ((27/64 : ℝ) * (p 0)^3)
    ring

  · change
      -(27/64 : ℝ) * (r * p 1)^3 =
        r^3 * (-(27/64 : ℝ) * (p 1)^3)
    ring


/-- Cubic exponential decay tends to zero. -/
theorem cubic_decay_tendsto :
    Tendsto
      (fun t : ℝ => (Real.exp (-t))^3)
      atTop (𝓝 (0 : ℝ)) := by
  simpa using
    Real.tendsto_exp_neg_atTop_nhds_zero.pow 3


/-- The reference inverse gradient curve
    converges to the origin. -/
theorem model_inverse_tendsto
    (θ : ℝ) :
    Tendsto
      (fun t : ℝ =>
        cubicInverse (Real.exp (-t) • tau θ))
      atTop (𝓝 (0 : Plane)) := by

  have hc :
      Tendsto
        (fun _ : ℝ => cubicInverse (tau θ))
        atTop (𝓝 (cubicInverse (tau θ))) :=
    tendsto_const_nhds

  simpa only [cubicInverse_smul, zero_smul]
    using cubic_decay_tendsto.smul hc


/-- The translation in the cubic comparison
    must coincide with the limiting center. -/
theorem translation_eq_center
    (X Y : ℝ → ℝ → Plane)
    (z w : Plane) (K : ℝ)
    (hX : ∀ δ : ℝ, 0 < δ →
      ∃ T : ℝ, ∀ t θ : ℝ, T ≤ t →
        ‖X t θ - z‖ ≤ δ)
    (hY : Tendsto
      (fun t : ℝ => Y t 0)
      atTop (𝓝 (0 : Plane)))
    (hbound : ∀ t θ : ℝ, 2 ≤ t →
      ‖X t θ - Y t θ - w‖ ≤
        K * (Real.exp (-t))^3) :
    w = z := by

  -- Only one fixed angular direction is
  -- required to identify the translation.

  have hXt :
      Tendsto (fun t : ℝ => X t 0)
        atTop (𝓝 z) := by

    apply Metric.tendsto_atTop.mpr
    intro δ hδ

    obtain ⟨T, hT⟩ :=
      hX (δ/2) (by linarith)

    refine ⟨T, ?_⟩
    intro t ht
    rw [dist_eq_norm]

    exact lt_of_le_of_lt
      (hT t 0 ht) (by linarith)

  -- The quantitative remainder tends to zero.

  have hc :
      Tendsto (fun _ : ℝ => K)
        atTop (𝓝 K) :=
    tendsto_const_nhds

  have hsmall :
      Tendsto
        (fun t : ℝ =>
          K * (Real.exp (-t))^3)
        atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using
      hc.mul cubic_decay_tendsto

  have hmajor :
      ∀ᶠ t : ℝ in atTop,
        ‖X t 0 - Y t 0 - w‖ ≤
          K * (Real.exp (-t))^3 :=
    eventually_atTop.mpr
      ⟨2, fun t ht => hbound t 0 ht⟩

  have hzero :
      Tendsto
        (fun t : ℝ => X t 0 - Y t 0 - w)
        atTop (𝓝 (0 : Plane)) :=
    squeeze_zero_norm' hmajor hsmall

  -- The same remainder also converges to z-w.

  have hw :
      Tendsto (fun _ : ℝ => w)
        atTop (𝓝 w) :=
    tendsto_const_nhds

  have hlim :
      Tendsto
        (fun t : ℝ => X t 0 - Y t 0 - w)
        atTop (𝓝 (z-w)) := by
    simpa only [sub_zero] using
      (hXt.sub hY).sub hw

  -- Uniqueness of limits identifies the center.

  have heq : z-w = (0 : Plane) :=
    tendsto_nhds_unique hlim hzero

  exact (sub_eq_zero.mp heq).symm


/-- Centered cubic inverse comparison obtained
    from the verified Fourier theorem. -/
theorem support_difference_cubic_centered
    (X : ℝ → ℝ → Plane)
    (z : Plane)
    (k : ℝ → ℝ → ℝ)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hk : ContDiffOn ℝ 2
      (fun q : ℝ × ℝ => k q.1 q.2)
      {q : ℝ × ℝ | 0 < q.1})
    (hp : ∀ t θ : ℝ,
      k t (θ+2*Real.pi) = k t θ)
    (hheat : HeatEquation k)
    (hb : ∃ M : ℝ, ∀ t θ : ℝ,
      1 ≤ t → |k t θ| ≤ M)
    (hinit : ∀ θ : ℝ, |k 1 θ| ≤ ε)
    (hcenter : ∀ δ : ℝ, 0 < δ →
      ∃ T : ℝ, ∀ t θ : ℝ, T ≤ t →
        ‖X t θ-z‖ ≤ δ)
    (hrep : ∀ t θ : ℝ, 2 ≤ t →
      X t θ -
        cubicInverse (Real.exp (-t) • tau θ) =
      k t θ • nu θ +
        deriv (k t) θ • tau θ) :
    ∀ t θ : ℝ, 2 ≤ t →
      ‖X t θ -
        cubicInverse (Real.exp (-t) • tau θ)
        - z‖ ≤
        (24*Real.exp 3)*ε*
          ‖Real.exp (-t) • tau θ‖^3 := by

  let Y : ℝ → ℝ → Plane :=
    fun t θ =>
      cubicInverse (Real.exp (-t) • tau θ)

  obtain ⟨w, hw⟩ :=
    support_difference_cubic
      X Y k ε hε hk hp hheat hb hinit hrep

  have hY :
      Tendsto
        (fun t : ℝ => Y t 0)
        atTop (𝓝 (0 : Plane)) :=
    model_inverse_tendsto 0

  have hw' (t θ : ℝ) (ht : 2 ≤ t) :
      ‖X t θ - Y t θ - w‖ ≤
        ((24*Real.exp 3)*ε) *
          (Real.exp (-t))^3 := by
    simpa only [norm_smul, tau_unit,
      mul_one, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
      using hw t θ ht

  have hwz : w = z :=
    translation_eq_center X Y z w
      ((24*Real.exp 3)*ε)
      hcenter hY hw'

  intro t θ ht
  simpa only [Y, hwz] using hw t θ ht


#print axioms cubicInverse_smul
#print axioms cubic_decay_tendsto
#print axioms model_inverse_tendsto
#print axioms translation_eq_center
#print axioms support_difference_cubic_centered

end PlanarC43
