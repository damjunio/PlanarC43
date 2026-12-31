import PlanarC43.FourierFirstHarmonic

noncomputable section
open MeasureTheory Set
open scoped Interval ContDiff

namespace PlanarC43

/-- Correspondence between cosine integrals
    and our raw Fourier coefficients. -/
theorem cos_integral_eq_raw
    (k : ℝ → ℝ → ℝ) (t : ℝ) (n : ℕ) :
    realCosIntegral (k t) (n : ℤ) =
      rawFourierCoeff k n 0 t := by
  simp [realCosIntegral, rawFourierCoeff]


/-- Correspondence between sine integrals
    and phase-shifted cosine coefficients. -/
theorem sin_integral_eq_raw
    (k : ℝ → ℝ → ℝ) (t : ℝ) (n : ℕ) :
    realSinIntegral (k t) (n : ℤ) =
      rawFourierCoeff k n (-Real.pi/2) t := by

  have hphase (x : ℝ) :
      Real.cos ((n : ℝ)*x + (-Real.pi/2)) =
        Real.sin ((n : ℝ)*x) := by
    rw [show (n : ℝ)*x + (-Real.pi/2) =
      (n : ℝ)*x - Real.pi/2 by ring]
    simp only [Real.cos_sub,
      Real.cos_pi_div_two,
      Real.sin_pi_div_two,
      mul_zero, mul_one, zero_add]

  simp only [realSinIntegral, rawFourierCoeff,
    Int.cast_natCast, hphase]


/-- A phase shift by π reverses the sign
    of the Fourier coefficient. -/
theorem raw_coeff_neg_pi
    (k : ℝ → ℝ → ℝ) (n : ℕ) (t : ℝ) :
    rawFourierCoeff k n (-Real.pi) t =
      -rawFourierCoeff k n 0 t := by

  have hphase (x : ℝ) :
      Real.cos ((n : ℝ)*x + (-Real.pi)) =
        -Real.cos ((n : ℝ)*x) := by
    rw [show (n : ℝ)*x + (-Real.pi) =
      (n : ℝ)*x - Real.pi by ring,
      Real.cos_sub, Real.cos_pi, Real.sin_pi]
    ring

  simp only [rawFourierCoeff, hphase,
    add_zero, neg_mul, intervalIntegral.integral_neg]


/-- Full quantitative Fourier decay for
    C² periodic solutions of k_t = k_θθ + k. -/
theorem fourier_tail_C2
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
    (hinit : ∀ θ : ℝ, |k 1 θ| ≤ ε) :
    ∃ a b : ℝ, ∀ t θ : ℝ, 2 ≤ t →
      |k t θ -
        (a*Real.sin θ + b*Real.cos θ)| +
      |deriv (k t) θ -
        (a*Real.cos θ - b*Real.sin θ)| ≤
        24*ε*Real.exp (-3*(t-1)) := by

  obtain ⟨M, hM⟩ := hb

  let A : ℝ := rawFourierCoeff k 1 0 1
  let B : ℝ :=
    rawFourierCoeff k 1 (-Real.pi/2) 1

  refine ⟨B/Real.pi, A/Real.pi, ?_⟩

  intro t θ ht

  have ht0 : 0 < t := by linarith

  let kd : ℝ → ℝ → ℝ :=
    fun s x => deriv (k s) x

  -- Regularity of the time slice.

  have hopen :
      IsOpen {z : ℝ × ℝ | 0 < z.1} :=
    isOpen_lt continuous_const continuous_fst

  have hsmooth : ContDiff ℝ 2 (k t) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    have hAt := hk.contDiffAt
      (hopen.mem_nhds
        (show 0 < (t, x).1 from ht0))
    exact hAt.fun_comp x
      (by fun_prop :
        ContDiffAt ℝ 2
          (fun y : ℝ => (t, y)) x)

  have hfd (x : ℝ) :
      HasDerivAt (k t) (kd t x) x :=
    (hsmooth.differentiable
      (by norm_num) x).hasDerivAt

  have hfc : Continuous (k t) :=
    hsmooth.continuous

  have hdc : Continuous (kd t) := by
    have h : ContDiff ℝ 1 (deriv (k t)) :=
      hsmooth.deriv'
    exact h.continuous

  have hperiod :
      Function.Periodic (k t)
        (2*Real.pi) :=
    hp t

  have hdperiod :
      Function.Periodic (kd t)
        (2*Real.pi) := by
    intro x

    have hshift :
        HasDerivAt
          (fun y : ℝ => k t (y + 2*Real.pi))
          (kd t (x + 2*Real.pi)) x := by
      simpa only [Function.comp_def, mul_one]
        using (hfd (x + 2*Real.pi)).comp x
          ((hasDerivAt_id' x).add_const
            (2*Real.pi))

    have heq :
        (fun y : ℝ => k t (y + 2*Real.pi)) =
          k t :=
      funext (hp t)

    rw [heq] at hshift
    exact hshift.unique (hfd x)

  -- Coefficients of the angular derivative.

  have hdRaw (n : ℕ) (φ : ℝ) :
      rawFourierCoeff kd n φ t =
        (n : ℝ) *
          rawFourierCoeff k n
            (φ - Real.pi/2) t := by
    exact derivative_fourier_coeff
      (k t) (kd t) n φ hfd hdc (hp t)

  have hdCos (n : ℕ) :
      rawFourierCoeff kd n 0 t =
        (n : ℝ) *
          rawFourierCoeff k n
            (-Real.pi/2) t := by
    have h := hdRaw n 0
    rw [show (0 : ℝ) - Real.pi/2 =
      -Real.pi/2 by ring] at h
    exact h

  have hdSin (n : ℕ) :
      rawFourierCoeff kd n
          (-Real.pi/2) t =
        -(n : ℝ) *
          rawFourierCoeff k n 0 t := by
    have h := hdRaw n (-Real.pi/2)
    rw [show -Real.pi/2 - Real.pi/2 =
      -Real.pi by ring,
      raw_coeff_neg_pi] at h
    calc
      _ = (n : ℝ) *
          (-rawFourierCoeff k n 0 t) := h
      _ = _ := by ring

  -- Elimination of the zeroth modes.

  have hmean :
      realCosIntegral (k t) 0 = 0 := by
    have h := heat_mean_zero
      k hk hp hheat M hM t ht0
    exact (cos_integral_eq_raw k t 0).trans h

  have hdmean :
      realCosIntegral (kd t) 0 = 0 := by
    have h :
        realCosIntegral (kd t) (0 : ℤ) =
          rawFourierCoeff kd 0 0 t := by
      simpa only [Nat.cast_zero] using
        cos_integral_eq_raw kd t 0
    rw [h, hdCos 0]
    simp

  -- Stationarity of the first harmonics.

  have hcos1 :
      realCosIntegral (k t) 1 = A := by
    exact (cos_integral_eq_raw k t 1).trans
      (heat_first_mode_constant
        k hk hp hheat 0 t ht0)

  have hsin1 :
      realSinIntegral (k t) 1 = B := by
    exact (sin_integral_eq_raw k t 1).trans
      (heat_first_mode_constant
        k hk hp hheat (-Real.pi/2) t ht0)

  have hdcos1 :
      realCosIntegral (kd t) 1 = B := by
    have h :
        realCosIntegral (kd t) (1 : ℤ) =
          rawFourierCoeff kd 1 0 t := by
      simpa only [Nat.cast_one] using
        cos_integral_eq_raw kd t 1
    rw [h, hdCos 1]
    simpa using
      heat_first_mode_constant
        k hk hp hheat (-Real.pi/2) t ht0

  have hdsin1 :
      realSinIntegral (kd t) 1 = -A := by
    have hcast :
        realSinIntegral (kd t) (1 : ℤ) =
          rawFourierCoeff kd 1 (-Real.pi/2) t := by
      simpa only [Nat.cast_one] using
        sin_integral_eq_raw kd t 1
    rw [hcast, hdSin 1]
    have h := heat_first_mode_constant
      k hk hp hheat 0 t ht0
    simp only [Nat.cast_one, neg_mul, one_mul]
    exact congrArg Neg.neg h

  -- Weighted spectral estimates.

  have hA := heat_weighted_tail
    k hk hp hheat ε hε hinit 0 t ht

  have hB := heat_weighted_tail
    k hk hp hheat ε hε hinit
      (-Real.pi/2) t ht

  let D : ℝ := 1 / (2*Real.pi)

  let g₀ : ℕ → ℝ :=
    fun m => D *
      (|rawFourierCoeff k (m+2) 0 t| +
       |rawFourierCoeff k (m+2)
          (-Real.pi/2) t|)

  let g₁ : ℕ → ℝ :=
    fun m => ((m : ℝ)+2)*g₀ m

  let S₀ : ℝ :=
    ∑' m : ℕ, weightedRawCoeff k 0 t m

  let S₁ : ℝ :=
    ∑' m : ℕ,
      weightedRawCoeff k (-Real.pi/2) t m

  have hD : 0 ≤ D := by
    dsimp [D]
    positivity

  have hg₀ (m : ℕ) : 0 ≤ g₀ m := by
    dsimp [g₀, D]
    positivity

  have hg₁ (m : ℕ) : 0 ≤ g₁ m := by
    exact mul_nonneg (by positivity) (hg₀ m)

  -- The same weighted sum controls both
  -- the function and its derivative.

  have heq :
      (fun m : ℕ => g₀ m + g₁ m) =
      (fun m : ℕ => D *
        (weightedRawCoeff k 0 t m +
         weightedRawCoeff k (-Real.pi/2) t m)) := by
    funext m
    dsimp [g₀, g₁, weightedRawCoeff]
    ring

  have htotal :
      HasSum
        (fun m : ℕ => g₀ m + g₁ m)
        (D*(S₀+S₁)) := by
    rw [heq]
    exact (hA.1.hasSum.add
      hB.1.hasSum).mul_left D

  have hsum₀ : Summable g₀ :=
    Summable.of_nonneg_of_le hg₀
      (fun m => le_add_of_nonneg_right (hg₁ m))
      htotal.summable

  have hsum₁ : Summable g₁ :=
    Summable.of_nonneg_of_le hg₁
      (fun m => le_add_of_nonneg_left (hg₀ m))
      htotal.summable

  have hSumEq :
      (∑' m : ℕ, g₀ m) +
        (∑' m : ℕ, g₁ m) =
      D*(S₀+S₁) :=
    (hsum₀.hasSum.add hsum₁.hasSum).unique htotal

  have htotalBound :
      D*(S₀+S₁) ≤
        12*ε*Real.exp (-3*(t-1)) := by
    calc
      _ ≤ D *
          (12*Real.pi*ε*Real.exp (-3*(t-1)) +
           12*Real.pi*ε*Real.exp (-3*(t-1))) :=
        mul_le_mul_of_nonneg_left
          (add_le_add hA.2 hB.2) hD
      _ = _ := by
        dsimp [D]
        field_simp [Real.pi_ne_zero] <;> ring

  -- Reconstruction of the function.

  have hfBound :=
    real_first_harmonic_remainder
      k t hfc hperiod hmean
      g₀ _ hsum₀.hasSum
      (fun m => le_rfl) θ

  -- Reconstruction of the angular derivative.

  have hdmajor (m : ℕ) :
      (1/(2*Real.pi)) *
        (|rawFourierCoeff kd (m+2) 0 t| +
         |rawFourierCoeff kd (m+2)
            (-Real.pi/2) t|) ≤ g₁ m := by

    rw [hdCos, hdSin, abs_mul, abs_mul,
      abs_neg,
      abs_of_nonneg
        (show 0 ≤ ((m+2 : ℕ) : ℝ) by positivity)]

    apply le_of_eq
    dsimp [g₁, g₀, D]
    push_cast
    ring

  have hdBound :=
    real_first_harmonic_remainder
      kd t hdc hdperiod hdmean
      g₁ _ hsum₁.hasSum hdmajor θ

  -- Identify the stationary first harmonic.

  rw [hcos1, hsin1] at hfBound
  rw [hdcos1, hdsin1] at hdBound

  have hfEq :
      (A*Real.cos θ + B*Real.sin θ)/Real.pi =
        B/Real.pi*Real.sin θ +
        A/Real.pi*Real.cos θ := by
    ring

  have hdEq :
      (B*Real.cos θ +
        (-A)*Real.sin θ)/Real.pi =
        B/Real.pi*Real.cos θ -
        A/Real.pi*Real.sin θ := by
    ring

  rw [hfEq] at hfBound
  rw [hdEq] at hdBound

  change
    |deriv (k t) θ -
      (B/Real.pi*Real.cos θ -
       A/Real.pi*Real.sin θ)| ≤
      2*(∑' m : ℕ, g₁ m) at hdBound

  linarith only
    [hfBound, hdBound, hSumEq, htotalBound]


/-- Discharge the original FourierTail
    proof obligation in Inputs.lean. -/
theorem fourier_tail_verified : FourierTail := by
  unfold FourierTail
  refine ⟨24, by norm_num, ?_⟩
  intro k ε hε hk hp hheat hb hinit
  exact fourier_tail_C2 k ε hε
    (hk.of_le le_top) hp hheat hb hinit


#print axioms fourier_tail_C2
#print axioms fourier_tail_verified

end PlanarC43
