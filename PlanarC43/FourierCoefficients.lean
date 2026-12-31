import PlanarC43.FourierIntegrals
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

noncomputable section
open MeasureTheory Filter Set
open scoped Interval Topology ContDiff

namespace PlanarC43

/-- Unnormalized real Fourier coefficients,
    including sine coefficients by a phase shift. -/
def rawFourierCoeff
    (k : ℝ → ℝ → ℝ) (n : ℕ) (φ t : ℝ) : ℝ :=
  ∫ θ in 0..(2 * Real.pi),
    Real.cos ((n : ℝ)*θ + φ) * k t θ


/-- The time derivative of a C² function is
    jointly continuous at positive times. -/
theorem time_partial_contDiffAt
    (k : ℝ → ℝ → ℝ)
    (hk : ContDiffOn ℝ 2
      (fun z : ℝ × ℝ => k z.1 z.2)
      {z : ℝ × ℝ | 0 < z.1})
    (z : ℝ × ℝ) (hz : 0 < z.1) :
    ContDiffAt ℝ 0
      (fun p : ℝ × ℝ =>
        deriv (fun s => k s p.2) p.1) z := by

  have hopen :
      IsOpen {p : ℝ × ℝ | 0 < p.1} :=
    isOpen_lt continuous_const continuous_fst

  have hAt := hk.contDiffAt (hopen.mem_nhds hz)

  have hcomp :
      ContDiffAt ℝ 2
        (Function.uncurry
          (fun (p : ℝ × ℝ) (s : ℝ) => k s p.2))
        (z, z.1) := by
    have hmap :
        ContDiffAt ℝ 2
          (fun q : (ℝ × ℝ) × ℝ =>
            (q.2, q.1.2)) (z, z.1) := by
      fun_prop
    exact ContDiffAt.comp
      (f := fun q : (ℝ × ℝ) × ℝ =>
        (q.2, q.1.2))
      (g := fun p : ℝ × ℝ => k p.1 p.2)
      (z, z.1) hAt hmap

  have hF :
      ContDiffAt ℝ 0
        (fun p : ℝ × ℝ =>
          fderiv ℝ (fun s => k s p.2) p.1) z := hcomp.fderiv
      (by fun_prop :
        ContDiffAt ℝ 0
          (fun p : ℝ × ℝ => p.1) z)
      (by norm_num)

  exact hF.clm_apply
    (by fun_prop :
      ContDiffAt ℝ 0
        (fun _ : ℝ × ℝ => (1 : ℝ)) z)


/-- The heat equation implies the Fourier
    coefficient differential equation. -/
theorem heat_coefficient_ode
    (k : ℝ → ℝ → ℝ)
    (hk : ContDiffOn ℝ 2
      (fun z : ℝ × ℝ => k z.1 z.2)
      {z : ℝ × ℝ | 0 < z.1})
    (hp : ∀ t θ : ℝ,
      k t (θ + 2*Real.pi) = k t θ)
    (hheat : HeatEquation k)
    (n : ℕ) (φ t : ℝ) (ht : 0 < t) :
    HasDerivAt (rawFourierCoeff k n φ)
      ((1 - (n : ℝ)^2) *
        rawFourierCoeff k n φ t) t := by

  let L : ℝ := 2 * Real.pi
  let w : ℝ → ℝ :=
    fun θ => Real.cos ((n : ℝ)*θ + φ)
  let F : ℝ → ℝ → ℝ :=
    fun s θ => w θ * k s θ
  let Ft : ℝ → ℝ → ℝ :=
    fun s θ => w θ *
      deriv (fun a => k a θ) s

  have hL : 0 ≤ L := by
    dsimp [L]
    positivity

  have hw : Continuous w := by
    dsimp [w]
    fun_prop

  have hopen :
      IsOpen {z : ℝ × ℝ | 0 < z.1} :=
    isOpen_lt continuous_const continuous_fst

  have hAt (s θ : ℝ) (hs : 0 < s) :
      ContDiffAt ℝ 2
        (fun z : ℝ × ℝ => k z.1 z.2) (s, θ) :=
    hk.contDiffAt (hopen.mem_nhds hs)

  have hspace (s : ℝ) (hs : 0 < s) :
      ContDiff ℝ 2 (k s) := by
    apply contDiff_iff_contDiffAt.mpr
    intro θ
    exact (hAt s θ hs).fun_comp θ
      (by fun_prop :
        ContDiffAt ℝ 2
          (fun x : ℝ => (s, x)) θ)

  have htime (s θ : ℝ) (hs : 0 < s) :
      HasDerivAt (fun a => k a θ)
        (deriv (fun a => k a θ) s) s := by
    have h :=
      (hAt s θ hs).fun_comp s
        (by fun_prop :
          ContDiffAt ℝ 2
            (fun x : ℝ => (x, θ)) s)
    exact (h.differentiableAt
      (by norm_num)).hasDerivAt

  have hFc (s : ℝ) (hs : 0 < s) :
      Continuous (F s) :=
    hw.mul (hspace s hs).continuous

  have hFtc :
      ContinuousOn
        (fun z : ℝ × ℝ => Ft z.1 z.2)
        {z : ℝ × ℝ | 0 < z.1} := by
    intro z hz
    exact
      (((hw.comp continuous_snd).continuousAt).mul
        (time_partial_contDiffAt k hk z hz).continuousAt
      ).continuousWithinAt

  have hFtslice : Continuous (Ft t) := by
    apply continuous_iff_continuousAt.mpr
    intro θ
    have h :=
      (time_partial_contDiffAt k hk (t, θ) ht
      ).fun_comp θ
        (by fun_prop :
          ContDiffAt ℝ 0
            (fun x : ℝ => (t, x)) θ)
    exact (hw.continuousAt).mul h.continuousAt

  -- Uniform domination on a compact rectangle.
  let S : Set (ℝ × ℝ) :=
    Set.Icc (t-t/2) (t+t/2) ×ˢ Set.Icc 0 L

  have hS : IsCompact S :=
    isCompact_Icc.prod isCompact_Icc

  have hsub : S ⊆ {z : ℝ × ℝ | 0 < z.1} := by
    intro z hz
    change 0 < z.1
    have h := hz.1.1
    linarith

  obtain ⟨M, hM⟩ :=
    hS.exists_bound_of_continuousOn
      (hFtc.mono hsub)

  have hr : 0 < t/2 := by linarith

  have hball (s : ℝ)
      (hs : s ∈ Metric.ball t (t/2)) :
      s ∈ Set.Icc (t-t/2) (t+t/2) := by
    rw [Metric.mem_ball, Real.dist_eq] at hs
    have h := abs_lt.mp hs
    exact ⟨by linarith [h.1],
      by linarith [h.2]⟩

  have hpos (s : ℝ)
      (hs : s ∈ Metric.ball t (t/2)) :
      0 < s := by
    have h := (hball s hs).1
    linarith

  have hdom :
      ∀ᵐ θ ∂(volume : Measure ℝ),
        θ ∈ Set.uIoc 0 L →
        ∀ s ∈ Metric.ball t (t/2),
          ‖Ft s θ‖ ≤ M := by
    apply Filter.Eventually.of_forall
    intro θ hθ s hs
    rw [Set.uIoc_of_le hL] at hθ
    exact hM (s, θ)
      ⟨hball s hs, ⟨hθ.1.le, hθ.2⟩⟩

  have hdiff :
      ∀ᵐ θ ∂(volume : Measure ℝ),
        θ ∈ Set.uIoc 0 L →
        ∀ s ∈ Metric.ball t (t/2),
          HasDerivAt (fun a => F a θ)
            (Ft s θ) s := by
    apply Filter.Eventually.of_forall
    intro θ _ s hs
    exact (htime s θ (hpos s hs)).const_mul (w θ)

  have hmeas :
      ∀ᶠ s in 𝓝 t,
        AEStronglyMeasurable (F s)
          (volume.restrict (Set.uIoc 0 L)) := by
    filter_upwards [Metric.ball_mem_nhds t hr] with s hs
    exact (hFc s (hpos s hs)).aestronglyMeasurable

  -- Differentiate under the integral sign.
  have hInt :=
    intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume) (a := 0) (b := L)
      (F := F) (F' := Ft)
      (bound := fun _ => M)
      hr hmeas
      ((hFc t ht).intervalIntegrable 0 L)
      hFtslice.aestronglyMeasurable
      hdom
      (continuous_const.intervalIntegrable 0 L)
      hdiff

  -- Apply the verified periodic integration by parts.
  have hk₁ : ContDiff ℝ 1 (deriv (k t)) :=
    (hspace t ht).deriv'

  have hk₂ : ContDiff ℝ 0
      (deriv (deriv (k t))) :=
    hk₁.deriv'

  have hibp :
      (∫ θ in 0..L,
        w θ * deriv (deriv (k t)) θ) =
      -(n : ℝ)^2 * (∫ θ in 0..L, w θ * k t θ) := by
    exact fourier_harmonic_ibp
      (k t) (deriv (k t))
      (deriv (deriv (k t))) n φ
      (fun θ =>
        ((hspace t ht).differentiable
          (by norm_num) θ).hasDerivAt)
      (fun θ =>
        (hk₁.differentiable
          (by norm_num) θ).hasDerivAt)
      hk₂.continuous (hp t)

  have hEq (θ : ℝ) :
      Ft t θ =
        w θ * deriv (deriv (k t)) θ +
        w θ * k t θ := by
    change w θ * deriv (fun a => k a θ) t = _
    rw [hheat t θ ht, mul_add]

  have hvalue :
      (∫ θ in 0..L, Ft t θ) =
        (1 - (n : ℝ)^2) *
          rawFourierCoeff k n φ t := by
    simp_rw [hEq]
    rw [intervalIntegral.integral_add
      ((hw.mul hk₂.continuous).intervalIntegrable 0 L)
      ((hw.mul (hspace t ht).continuous).intervalIntegrable 0 L),
      hibp]
    change
      -(n : ℝ)^2 * (∫ θ in 0..L, w θ * k t θ) +
        (∫ θ in 0..L, w θ * k t θ) =
      (1 - (n : ℝ)^2) *
        (∫ θ in 0..L, w θ * k t θ)
    ring

  have hresult := hInt.2
  rw [hvalue] at hresult
  exact hresult


/-- Exact exponential evolution directly from
    the periodic heat equation. -/
theorem heat_coefficient_evolution
    (k : ℝ → ℝ → ℝ)
    (hk : ContDiffOn ℝ 2
      (fun z : ℝ × ℝ => k z.1 z.2)
      {z : ℝ × ℝ | 0 < z.1})
    (hp : ∀ t θ : ℝ,
      k t (θ + 2*Real.pi) = k t θ)
    (hheat : HeatEquation k)
    (n : ℕ) (φ t : ℝ) (ht : 0 < t) :
    rawFourierCoeff k n φ t =
      rawFourierCoeff k n φ 1 *
      Real.exp ((1 - (n : ℝ)^2)*(t-1)) := by
  exact linear_mode_evolution
    (rawFourierCoeff k n φ)
    (1 - (n : ℝ)^2)
    (fun s hs =>
      heat_coefficient_ode k hk hp hheat n φ s hs)
    t ht

#print axioms time_partial_contDiffAt
#print axioms heat_coefficient_ode
#print axioms heat_coefficient_evolution

end PlanarC43
