import PlanarC43.Definitions

namespace PlanarC43

/-! Proof candidates with no admitted lemmas. These are independent of PDE
    regularity, topology, Fourier theory and compactness. -/

/-- Algebra behind the cubic inverse F. -/
theorem cubic_identity (a b : ℝ) :
    a^6 + b^6 = (a^2 + b^2)^3 - 3*a^2*b^2*(a^2+b^2) := by
  ring

theorem cubic_upper (a b : ℝ) :
    a^6 + b^6 ≤ (a^2+b^2)^3 := by
  rw [cubic_identity]
  have h : 0 ≤ 3*a^2*b^2*(a^2+b^2) := by positivity
  linarith

theorem cubic_lower (a b : ℝ) :
    (a^2+b^2)^3 ≤ 4*(a^6+b^6) := by
  have h : 0 ≤ 3*(a^2+b^2)*(a^2-b^2)^2 := by positivity
  nlinarith only [h]

/-- Squared form of (cubicmodel), avoiding square-root bookkeeping. -/
theorem cubic_model_squared (a b : ℝ) :
    (27/128 : ℝ)^2 * (a^2+b^2)^3 ≤
      (27/64 : ℝ)^2 * (a^6+b^6) ∧
    (27/64 : ℝ)^2 * (a^6+b^6) ≤
      (27/64 : ℝ)^2 * (a^2+b^2)^3 := by
  constructor
  · nlinarith only [cubic_lower a b]
  · nlinarith only [cubic_upper a b]

/-- The |n|=2 Fourier mode has eigenvalue -3. -/
theorem second_mode : (1 : ℝ) - (2 : ℝ)^2 = -3 := by norm_num

theorem stationary_mode : (1 : ℝ) - (1 : ℝ)^2 = 0 := by norm_num

theorem spectral_gap (n : ℝ) (hn : 2 ≤ n) : 3 ≤ n^2 - 1 := by
  nlinarith [sq_nonneg (n-2)]

/-- Scalar termwise estimate used in (spectral). Summability and Fourier
    representation of the heat solution are separate obligations. -/
theorem spectral_term (n T : ℝ) (hn : 2 ≤ n) (hT : 1 ≤ T) :
    Real.exp (-(n^2-1)*T) ≤
      Real.exp (-3*T) * Real.exp (-(n^2-4)) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h₁ : 0 ≤ n^2 - 4 := by linarith [spectral_gap n hn]
  have h₂ : 0 ≤ (n^2 - 4)*(T-1) := mul_nonneg h₁ (by linarith)
  nlinarith only [h₂]

/-- A critical profile of order d≥3 has exponent at least 9/5. -/
theorem higher_profile (d : ℝ) (hd : 3 ≤ d) :
    (9/5 : ℝ) ≤ d^2/(2*d-1) := by
  have hp : 0 < 2*d-1 := by linarith
  apply (le_div_iff₀ hp).2
  nlinarith [sq_nonneg (d-3)]

theorem second_profile : (2 : ℝ)^2/(2*2-1) = 4/3 := by norm_num

/-- Cubed form of the far-pair speed estimate (section 6). -/
theorem speed_far (a b c s : ℝ) (hb : 0 ≤ b) (hab : b ≤ a)
    (hc : 0 < c) (hs : c*a^3 ≤ s) :
    c^2 * |a^2-b^2|^3 ≤ s^2 := by
  have ha : 0 ≤ a := le_trans hb hab
  have hdiff : 0 ≤ a^2-b^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hab) (add_nonneg ha hb)]
  rw [abs_of_nonneg hdiff]
  have hle : a^2-b^2 ≤ a^2 := by nlinarith [sq_nonneg b]
  have hcub : (a^2-b^2)^3 ≤ (a^2)^3 := by gcongr
  have hmul : c^2*(a^2-b^2)^3 ≤ c^2*(a^2)^3 := by gcongr
  have hca : 0 ≤ c*a^3 := by positivity
  have hsq : (c*a^3)^2 ≤ s^2 := by gcongr
  calc
    c^2*(a^2-b^2)^3 ≤ c^2*(a^2)^3 := hmul
    _ = (c*a^3)^2 := by ring
    _ ≤ s^2 := hsq

end PlanarC43
