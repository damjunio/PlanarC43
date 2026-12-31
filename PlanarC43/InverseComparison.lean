import PlanarC43.AronssonGradient
import PlanarC43.PaperWithFourier

noncomputable section
open Filter Set
open scoped Topology

namespace PlanarC43

/-- Orthogonality of the moving frame. -/
theorem moving_frame_norm_sq
    (r q θ : ℝ) :
    ‖r • nu θ + q • tau θ‖^2 =
      r^2 + q^2 := by

  rw [plane_norm_squared]

  change
    (r*Real.sin θ + q*Real.cos θ)^2 +
    (r*(-Real.cos θ) + q*Real.sin θ)^2 =
      r^2 + q^2

  calc
    _ = (r^2+q^2) *
        (Real.sin θ^2+Real.cos θ^2) := by
      ring
    _ = _ := by
      rw [Real.sin_sq_add_cos_sq, mul_one]


/-- Projection onto the normal direction. -/
theorem moving_frame_normal_bound
    (r q θ : ℝ) :
    |r| ≤ ‖r • nu θ + q • tau θ‖ := by

  apply (sq_le_sq₀
    (abs_nonneg _)
    (norm_nonneg _)).mp

  rw [sq_abs, moving_frame_norm_sq]

  nlinarith [sq_nonneg q]


/-- Angular slices of a jointly C² function. -/
theorem joint_space_C2
    (h : ℝ → ℝ → ℝ)
    (hh : ContDiffOn ℝ 2
      (fun w : ℝ × ℝ => h w.1 w.2)
      {w : ℝ × ℝ | 0 < w.1})
    (t : ℝ) (ht : 0 < t) :
    ContDiff ℝ 2 (h t) := by

  have hopen :
      IsOpen {w : ℝ × ℝ | 0 < w.1} :=
    isOpen_lt continuous_const continuous_fst

  apply contDiff_iff_contDiffAt.mpr
  intro θ

  have hAt := hh.contDiffAt
    (hopen.mem_nhds
      (show 0 < (t, θ).1 from ht))

  exact hAt.fun_comp θ
    (by fun_prop :
      ContDiffAt ℝ 2
        (fun x : ℝ => (t,x)) θ)


/-- Time slices of a jointly C² function. -/
theorem joint_time_C2
    (h : ℝ → ℝ → ℝ)
    (hh : ContDiffOn ℝ 2
      (fun w : ℝ × ℝ => h w.1 w.2)
      {w : ℝ × ℝ | 0 < w.1})
    (t θ : ℝ) (ht : 0 < t) :
    ContDiffAt ℝ 2 (fun s => h s θ) t := by

  have hopen :
      IsOpen {w : ℝ × ℝ | 0 < w.1} :=
    isOpen_lt continuous_const continuous_fst

  have hAt := hh.contDiffAt
    (hopen.mem_nhds
      (show 0 < (t, θ).1 from ht))

  exact hAt.fun_comp t
    (by fun_prop :
      ContDiffAt ℝ 2
        (fun s : ℝ => (s,θ)) t)


/-- Extension of the support difference to
    nonpositive times.

    All differential equations are imposed
    only for positive times. -/
def supportError
    (h : ℝ → ℝ → ℝ) (t θ : ℝ) : ℝ :=
  if 0 < t then
    h t θ - aronssonSupport t θ
  else 0


theorem supportError_pos
    (h : ℝ → ℝ → ℝ)
    (t θ : ℝ) (ht : 0 < t) :
    supportError h t θ =
      h t θ - aronssonSupport t θ := by
  simp [supportError, ht]


/-- The support difference is jointly C²
    on the positive-time cylinder. -/
theorem supportError_smooth
    (h : ℝ → ℝ → ℝ)
    (hh : ContDiffOn ℝ 2
      (fun w : ℝ × ℝ => h w.1 w.2)
      {w : ℝ × ℝ | 0 < w.1}) :
    ContDiffOn ℝ 2
      (fun w : ℝ × ℝ =>
        supportError h w.1 w.2)
      {w : ℝ × ℝ | 0 < w.1} := by

  have hm : ContDiffOn ℝ 2
      (fun w : ℝ × ℝ =>
        aronssonSupport w.1 w.2)
      {w : ℝ × ℝ | 0 < w.1} :=
    aronsson_support_smooth.contDiffOn

  apply (hh.sub hm).congr
  intro w hw

  exact supportError_pos h w.1 w.2 hw


/-- The extension is periodic at every time. -/
theorem supportError_periodic
    (h : ℝ → ℝ → ℝ)
    (hp : ∀ t θ : ℝ, 0 < t →
      h t (θ+2*Real.pi) = h t θ) :
    ∀ t θ : ℝ,
      supportError h t (θ+2*Real.pi) =
        supportError h t θ := by

  intro t θ
  by_cases ht : 0 < t

  · simp only [supportError, if_pos ht,
      hp t θ ht,
      aronsson_support_periodic]

  · simp only [supportError, if_neg ht]


/-- First angular derivative of the error. -/
theorem supportError_angle
    (h : ℝ → ℝ → ℝ)
    (hh : ContDiffOn ℝ 2
      (fun w : ℝ × ℝ => h w.1 w.2)
      {w : ℝ × ℝ | 0 < w.1})
    (t θ : ℝ) (ht : 0 < t) :
    deriv (supportError h t) θ =
      deriv (h t) θ -
        deriv (aronssonSupport t) θ := by

  have hm : ContDiffOn ℝ 2
      (fun w : ℝ × ℝ =>
        aronssonSupport w.1 w.2)
      {w : ℝ × ℝ | 0 < w.1} :=
    aronsson_support_smooth.contDiffOn

  have ha :=
    (joint_space_C2 h hh t ht).differentiable
      (by norm_num) θ

  have hb :=
    (joint_space_C2 aronssonSupport hm t ht).differentiable (by norm_num) θ

  have heq :
      supportError h t =
        fun x : ℝ =>
          h t x - aronssonSupport t x :=
    funext (fun x => supportError_pos h t x ht)

  rw [heq]

  exact (ha.hasDerivAt.sub
    hb.hasDerivAt).deriv


/-- Second angular derivative of the error. -/
theorem supportError_angle2
    (h : ℝ → ℝ → ℝ)
    (hh : ContDiffOn ℝ 2
      (fun w : ℝ × ℝ => h w.1 w.2)
      {w : ℝ × ℝ | 0 < w.1})
    (t θ : ℝ) (ht : 0 < t) :
    deriv (deriv (supportError h t)) θ =
      deriv (deriv (h t)) θ -
        deriv (deriv (aronssonSupport t)) θ := by

  have hm : ContDiffOn ℝ 2
      (fun w : ℝ × ℝ =>
        aronssonSupport w.1 w.2)
      {w : ℝ × ℝ | 0 < w.1} :=
    aronsson_support_smooth.contDiffOn

  have ha : ContDiff ℝ 1 (deriv (h t)) :=
    (joint_space_C2 h hh t ht).deriv'

  have hb : ContDiff ℝ 1
      (deriv (aronssonSupport t)) :=
    (joint_space_C2
      aronssonSupport hm t ht).deriv'

  have heq :
      deriv (supportError h t) =
        fun x : ℝ =>
          deriv (h t) x -
            deriv (aronssonSupport t) x :=
    funext (fun x =>
      supportError_angle h hh t x ht)

  rw [heq]

  exact
    (((ha.differentiable
      (by norm_num) θ).hasDerivAt).sub
      ((hb.differentiable
        (by norm_num) θ).hasDerivAt)).deriv


/-- Time derivative of the error.

    The extension at nonpositive times is
    irrelevant to differentiation at t > 0. -/
theorem supportError_time
    (h : ℝ → ℝ → ℝ)
    (hh : ContDiffOn ℝ 2
      (fun w : ℝ × ℝ => h w.1 w.2)
      {w : ℝ × ℝ | 0 < w.1})
    (t θ : ℝ) (ht : 0 < t) :
    deriv (fun s => supportError h s θ) t =
      deriv (fun s => h s θ) t -
        deriv (fun s => aronssonSupport s θ) t := by

  have hm : ContDiffOn ℝ 2
      (fun w : ℝ × ℝ =>
        aronssonSupport w.1 w.2)
      {w : ℝ × ℝ | 0 < w.1} :=
    aronsson_support_smooth.contDiffOn

  have heq :
      (fun s => supportError h s θ) =ᶠ[𝓝 t]
        (fun s => h s θ - aronssonSupport s θ) := by

    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact supportError_pos h s θ hs

  rw [heq.deriv_eq]

  have ha :=
    (joint_time_C2 h hh t θ ht).differentiableAt (by norm_num)

  have hb :=
    (joint_time_C2
      aronssonSupport hm t θ ht).differentiableAt (by norm_num)

  exact (ha.hasDerivAt.sub
    hb.hasDerivAt).deriv


/-- The difference of the two support
    functions solves the same heat equation. -/
theorem supportError_heat
    (h : ℝ → ℝ → ℝ)
    (hh : ContDiffOn ℝ 2
      (fun w : ℝ × ℝ => h w.1 w.2)
      {w : ℝ × ℝ | 0 < w.1})
    (hheat : HeatEquation h) :
    HeatEquation (supportError h) := by

  intro t θ ht

  rw [supportError_time h hh t θ ht,
    supportError_angle2 h hh t θ ht,
    supportError_pos h t θ ht,
    hheat t θ ht,
    aronsson_support_heat t θ ht]

  ring


/-- Every sufficiently small nonzero vector
    admits logarithmic polar coordinates. -/
theorem small_gradient_polar
    (p : Plane)
    (hp : 0 < ‖p‖)
    (hsmall : ‖p‖ ≤ Real.exp (-2)) :
    ∃ t θ : ℝ, 2 ≤ t ∧
      p = Real.exp (-t) • tau θ := by

  let c : ℂ := ⟨p 0, p 1⟩

  have hn2 : ‖c‖^2 = ‖p‖^2 := by
    rw [Complex.sq_norm, plane_norm_squared]
    change (p 0)*(p 0)+(p 1)*(p 1) =
      (p 0)^2+(p 1)^2
    ring

  have hn : ‖c‖ = ‖p‖ := by
    apply le_antisymm

    · exact (sq_le_sq₀
        (norm_nonneg c)
        (norm_nonneg p)).mp hn2.le

    · exact (sq_le_sq₀
        (norm_nonneg p)
        (norm_nonneg c)).mp hn2.ge

  have he : Real.exp (Real.log ‖p‖) =
      ‖p‖ :=
    Real.exp_log hp

  have ht : 2 ≤ -Real.log ‖p‖ := by

    have hh :
        Real.exp (Real.log ‖p‖) ≤
          Real.exp (-2) := by
      rw [he]
      exact hsmall

    have hl := Real.exp_le_exp.mp hh
    linarith

  refine ⟨-Real.log ‖p‖, c.arg, ht, ?_⟩

  rw [neg_neg, he, ← hn]

  apply PiLp.ext
  intro i
  fin_cases i

  · change p 0 =
      ‖c‖ * Real.cos c.arg

    exact (Complex.norm_mul_cos_arg c).symm

  · change p 1 =
      ‖c‖ * Real.sin c.arg

    exact (Complex.norm_mul_sin_arg c).symm


/-- The complete analytic inverse comparison.

    The existence of cylinder coordinates
    remains an explicit hypothesis. -/
theorem inverse_comparison_verified :
    InverseComparison := by

  unfold InverseComparison

  refine ⟨(243/2 : ℝ)*Real.exp 3,
    by positivity, ?_⟩

  intro v z ε hε hsmall hclose hz hcoord

  obtain ⟨X, h, hX, hh, hheat,
    hdata, hunique, hcenter⟩ := hcoord

  have hh₂ : ContDiffOn ℝ 2
      (fun w : ℝ × ℝ => h w.1 w.2)
      {w : ℝ × ℝ | 0 < w.1} :=
    hh.of_le le_top

  let k := supportError h

  have hk : ContDiffOn ℝ 2
      (fun w : ℝ × ℝ => k w.1 w.2)
      {w : ℝ × ℝ | 0 < w.1} :=
    supportError_smooth h hh₂

  have hkp :
      ∀ t θ : ℝ,
        k t (θ+2*Real.pi) = k t θ :=
    supportError_periodic h
      (fun t θ ht =>
        (hdata t θ ht).2.1)

  have hkheat : HeatEquation k :=
    supportError_heat h hh₂ hheat

  -- Reconstruction of the support difference.

  have hrep (t θ : ℝ) (ht : 0 < t) :
      X t θ -
        cubicInverse
          (Real.exp (-t) • tau θ) =
      k t θ • nu θ +
        deriv (k t) θ • tau θ := by

    change _ =
      supportError h t θ • nu θ +
        deriv (supportError h t) θ • tau θ

    rw [(hdata t θ ht).2.2.2.2,
      aronsson_support_reconstruction,
      supportError_pos h t θ ht,
      supportError_angle h hh₂ t θ ht,
      ← sub_add_sub_comm]

    simp only [sub_smul]

  -- Uniform smallness of the support error.

  have hkbound (t θ : ℝ) (ht : 0 < t) :
      |k t θ| ≤ (81/16 : ℝ)*ε := by

    let p : Plane :=
      Real.exp (-t) • tau θ

    have hpn : ‖p‖ ≤ 1 := by

      dsimp [p]

      rw [norm_smul, tau_unit, mul_one,
        Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _),
        ← Real.exp_zero]

      exact Real.exp_le_exp.mpr
        (by linarith)

    have hx : X t θ ∈ B 1 :=
      (hdata t θ ht).2.2.1

    have hg : grad v (X t θ) = p :=
      (hdata t θ ht).2.2.2.1

    have hc :
        ‖grad Aronsson (X t θ)-p‖ ≤ ε := by

      rw [norm_sub_rev, ← hg]

      exact hclose (X t θ) hx

    have hinv :=
      aronsson_initial_comparison
        (X t θ) p ε hε
        (by linarith) hpn hc

    calc
      |k t θ| ≤
          ‖k t θ • nu θ +
            deriv (k t) θ • tau θ‖ :=
        moving_frame_normal_bound
          (k t θ) (deriv (k t) θ) θ

      _ = ‖X t θ-cubicInverse p‖ := by
        rw [hrep t θ ht]

      _ ≤ (81/16 : ℝ)*ε := hinv

  have hkb :
      ∃ M : ℝ, ∀ t θ : ℝ, 1 ≤ t →
        |k t θ| ≤ M :=
    ⟨(81/16 : ℝ)*ε,
      fun t θ ht =>
        hkbound t θ (by linarith)⟩

  have hkinit :
      ∀ θ : ℝ,
        |k 1 θ| ≤ (81/16 : ℝ)*ε :=
    fun θ => hkbound 1 θ (by norm_num)

  -- Apply the verified spectral and
  -- geometric comparison theorem.

  have hcomp :=
    support_difference_cubic_centered
      X z k ((81/16 : ℝ)*ε)
      (by positivity)
      hk hkp hkheat hkb hkinit
      hcenter
      (fun t θ ht =>
        hrep t θ (by linarith))

  -- Transfer from the cylinder to an
  -- arbitrary point in the physical domain.

  intro x hx hpx hpxsmall

  let p : Plane := grad v x

  obtain ⟨t, θ, ht, hp⟩ :=
    small_gradient_polar p hpx hpxsmall

  have ht₀ : 0 < t := by linarith

  have hp₁ : ‖p‖ < 1 := by

    calc
      ‖p‖ ≤ Real.exp (-2) := hpxsmall
      _ < 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_lt_exp.mpr
          (by norm_num)

  have hXmem : X t θ ∈ B 1 :=
    (hdata t θ ht₀).2.2.1

  have hXgrad : grad v (X t θ) = p := by

    rw [hp]

    exact (hdata t θ ht₀).2.2.2.1

  obtain ⟨y, hy, hu⟩ :=
    hunique p hpx hp₁

  have hxX : x = X t θ :=
    (hu x ⟨hx, rfl⟩).trans
      (hu (X t θ) ⟨hXmem, hXgrad⟩).symm

  have hf := hcomp t θ ht

  rw [← hp, ← hxX] at hf

  have heq :
      x-z-cubicInverse p =
        x-cubicInverse p-z := by
    abel

  change ‖x-z-cubicInverse p‖ ≤
    (243/2 : ℝ)*Real.exp 3*ε*‖p‖^3

  rw [heq]

  calc
    _ ≤ (24*Real.exp 3)*
        ((81/16 : ℝ)*ε)*‖p‖^3 := hf
    _ = _ := by ring


/-- Discharge the second analytical hypothesis
    of the original paper-level theorem. -/
theorem inverse_from_heat_verified :
    InverseFromHeat := by

  unfold InverseFromHeat

  intro _

  exact inverse_comparison_verified


/-- Paper-level theorem with both the
    Fourier and inverse comparison
    hypotheses discharged. -/
theorem paper_with_verified_inverse
    (es : EvansSavin)
    (xu : XuFlat)
    (localProof : NonzeroFromLiterature)
    (degree : DegreeReduction)
    (geometryProof : StabilityFromGeometry)
    (crossingProof : FirstCrossingCompactness)
    (criticalProof : CriticalFromStability)
    (scalingProof : ScaleEndpoint)
    (speedProof : SpeedFromEndpoint) :
    MainTheorem ∧ SpeedTheorem := by

  exact paper_with_verified_fourier
    es xu localProof degree
    inverse_from_heat_verified
    geometryProof crossingProof
    criticalProof scalingProof speedProof


#print axioms moving_frame_norm_sq
#print axioms moving_frame_normal_bound
#print axioms supportError_smooth
#print axioms supportError_periodic
#print axioms supportError_heat
#print axioms small_gradient_polar
#print axioms inverse_comparison_verified
#print axioms inverse_from_heat_verified
#print axioms paper_with_verified_inverse

end PlanarC43
