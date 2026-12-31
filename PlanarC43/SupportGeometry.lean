import PlanarC43.Geometry
import PlanarC43.FourierTail

noncomputable section
namespace PlanarC43

/-- The translation represented by the
    stationary first Fourier harmonic. -/
def translationVector (a b : ℝ) : Plane :=
  WithLp.toLp 2 (fun i : Fin 2 =>
    if i = 0 then a else -b)


/-- The tangent vector has unit length. -/
theorem tau_unit (θ : ℝ) :
    ‖tau θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  change Real.sqrt
    (‖Real.cos θ‖^2 + ‖Real.sin θ‖^2) = 1
  simp only [Real.norm_eq_abs, sq_abs,
    Real.cos_sq_add_sin_sq, Real.sqrt_one]


/-- The normal vector has unit length. -/
theorem nu_unit (θ : ℝ) :
    ‖nu θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  change Real.sqrt
    (‖Real.sin θ‖^2 + ‖-Real.cos θ‖^2) = 1
  simp only [Real.norm_eq_abs, abs_neg, sq_abs,
    Real.sin_sq_add_cos_sq, Real.sqrt_one]


/-- The first harmonic of the support function
    represents a constant spatial translation. -/
theorem first_harmonic_translation
    (a b θ : ℝ) :
    (a*Real.sin θ + b*Real.cos θ) • nu θ +
      (a*Real.cos θ - b*Real.sin θ) • tau θ =
        translationVector a b := by

  apply PiLp.ext
  intro i
  fin_cases i

  · change
      (a*Real.sin θ + b*Real.cos θ)*Real.sin θ +
      (a*Real.cos θ - b*Real.sin θ)*Real.cos θ = a

    calc
      _ = a*(Real.sin θ^2 + Real.cos θ^2) := by
        ring
      _ = a := by
        rw [Real.sin_sq_add_cos_sq, mul_one]

  · change
      (a*Real.sin θ + b*Real.cos θ)*(-Real.cos θ) +
      (a*Real.cos θ - b*Real.sin θ)*Real.sin θ = -b

    calc
      _ = -b*(Real.sin θ^2 + Real.cos θ^2) := by
        ring
      _ = -b := by
        rw [Real.sin_sq_add_cos_sq, mul_one]


/-- The support-function remainder controls the
    displacement of the reconstructed curve. -/
theorem support_translation_bound
    (r q a b θ : ℝ) :
    ‖r • nu θ + q • tau θ -
        translationVector a b‖ ≤
      |r - (a*Real.sin θ + b*Real.cos θ)| +
      |q - (a*Real.cos θ - b*Real.sin θ)| := by

  have heq :
      r • nu θ + q • tau θ -
        translationVector a b =
      (r - (a*Real.sin θ + b*Real.cos θ)) • nu θ +
      (q - (a*Real.cos θ - b*Real.sin θ)) • tau θ := by

    rw [← first_harmonic_translation a b θ,
      ← sub_add_sub_comm]
    simp only [sub_smul]

  rw [heq]

  calc
    _ ≤
        ‖(r - (a*Real.sin θ +
          b*Real.cos θ)) • nu θ‖ +
        ‖(q - (a*Real.cos θ -
          b*Real.sin θ)) • tau θ‖ :=
      norm_add_le _ _
    _ = _ := by
      simp only [norm_smul, nu_unit, tau_unit,
        Real.norm_eq_abs, mul_one]


/-- Exponential decay in logarithmic time
    corresponds exactly to cubic decay. -/
theorem exp_decay_as_cube (t : ℝ) :
    Real.exp (-3*(t-1)) =
      Real.exp 3 * (Real.exp (-t))^3 := by

  rw [show -3*(t-1) =
    3 + (-t + (-t + -t)) by ring]

  rw [Real.exp_add, Real.exp_add, Real.exp_add]
  ring


/-- The verified Fourier theorem implies cubic
    geometric stability, modulo a translation,
    for reconstructed curves. -/
theorem support_difference_cubic
    (X Y : ℝ → ℝ → Plane)
    (k : ℝ → ℝ → ℝ)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hk : ContDiffOn ℝ 2
      (fun z : ℝ × ℝ => k z.1 z.2)
      {z : ℝ × ℝ | 0 < z.1})
    (hp : ∀ t θ : ℝ,
      k t (θ + 2*Real.pi) = k t θ)
    (hheat : HeatEquation k)
    (hb : ∃ M : ℝ, ∀ t θ : ℝ,
      1 ≤ t → |k t θ| ≤ M)
    (hinit : ∀ θ : ℝ, |k 1 θ| ≤ ε)
    (hrep : ∀ t θ : ℝ, 2 ≤ t →
      X t θ - Y t θ =
        k t θ • nu θ +
          deriv (k t) θ • tau θ) :
    ∃ w : Plane, ∀ t θ : ℝ, 2 ≤ t →
      ‖X t θ - Y t θ - w‖ ≤
        (24*Real.exp 3)*ε*
          ‖Real.exp (-t) • tau θ‖^3 := by

  obtain ⟨a, b, hab⟩ :=
    fourier_tail_C2 k ε hε
      hk hp hheat hb hinit

  refine ⟨translationVector a b, ?_⟩
  intro t θ ht

  have hnorm :
      ‖Real.exp (-t) • tau θ‖ =
        Real.exp (-t) := by
    rw [norm_smul, tau_unit, mul_one,
      Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]

  rw [hrep t θ ht, hnorm]

  calc
    _ ≤
        |k t θ -
          (a*Real.sin θ + b*Real.cos θ)| +
        |deriv (k t) θ -
          (a*Real.cos θ - b*Real.sin θ)| :=
      support_translation_bound
        (k t θ) (deriv (k t) θ) a b θ

    _ ≤ 24*ε*Real.exp (-3*(t-1)) :=
      hab t θ ht

    _ = _ := by
      rw [exp_decay_as_cube]
      ring


#print axioms tau_unit
#print axioms nu_unit
#print axioms first_harmonic_translation
#print axioms support_translation_bound
#print axioms exp_decay_as_cube
#print axioms support_difference_cubic

end PlanarC43
