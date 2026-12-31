import PlanarC43.FourierCircle
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

noncomputable section
open MeasureTheory Set AddCircle ContinuousMap
open scoped Interval

namespace PlanarC43

local instance : Fact (0 < (2 * Real.pi : ℝ)) :=
  ⟨by positivity⟩

/-- Split an integer-indexed series into its
    three low frequencies and two tails. -/
theorem integer_three_mode_sum
    {E : Type*} [NormedAddCommGroup E]
    (a : ℤ → E) (P N : E)
    (hp : HasSum
      (fun m : ℕ => a ((m : ℤ) + 2)) P)
    (hn : HasSum
      (fun m : ℕ => a (-((m : ℤ) + 2))) N) :
    HasSum a
      (a 0 + a 1 + a (-1) + P + N) := by

  let pos : ℕ → E :=
    fun m => a (m : ℤ)

  let neg : ℕ → E :=
    fun m => a (-((m : ℤ) + 1))

  have hp₂ :
      HasSum (fun m : ℕ => pos (m+2)) P := by
    simpa [pos, Nat.cast_add] using hp

  have hp₁ :
      HasSum
        (fun m : ℕ => pos (m+1))
        (pos 1 + P) := by
    exact HasSum.zero_add
      (f := fun m : ℕ => pos (m+1)) hp₂

  have hp₀ :
      HasSum pos (pos 0 + (pos 1 + P)) :=
    HasSum.zero_add hp₁

  have hn₁ :
      HasSum (fun m : ℕ => neg (m+1)) N := by
    have heq :
        (fun m : ℕ => neg (m+1)) =
        (fun m : ℕ => a (-((m : ℤ)+2))) := by
      funext m
      simp only [neg, Nat.cast_add, Nat.cast_one]
      congr 1 <;> ring
    rw [heq]
    exact hn

  have hn₀ :
      HasSum neg (neg 0 + N) :=
    HasSum.zero_add hn₁

  have h :=
    HasSum.of_nat_of_neg_add_one
      (f := a) hp₀ hn₀

  change HasSum a
    ((a 0 + (a 1 + P)) +
      (a (-1) + N)) at h

  convert h using 1 <;> abel


/-- Pointwise Fourier reconstruction after
    subtracting the frequencies 0, 1 and -1. -/
theorem circle_remainder_bound
    {T : ℝ} [Fact (0 < T)]
    (f : C(AddCircle T, ℂ))
    (g : ℕ → ℝ) (A : ℝ)
    (hg : HasSum g A)
    (hp : ∀ m : ℕ,
      ‖fourierCoeff f ((m : ℤ)+2)‖ ≤ g m)
    (hn : ∀ m : ℕ,
      ‖fourierCoeff f (-((m : ℤ)+2))‖ ≤ g m)
    (x : AddCircle T) :
    ‖f x -
      (fourierCoeff f 0 • fourier 0 x +
       fourierCoeff f 1 • fourier 1 x +
       fourierCoeff f (-1) • fourier (-1) x)‖
      ≤ 2*A := by

  let c : ℤ → ℂ := fourierCoeff f

  have hposNorm :
      Summable
        (fun m : ℕ =>
          ‖c ((m : ℤ)+2)‖) :=
    Summable.of_nonneg_of_le
      (fun m => norm_nonneg _)
      hp hg.summable

  have hnegNorm :
      Summable
        (fun m : ℕ =>
          ‖c (-((m : ℤ)+2))‖) :=
    Summable.of_nonneg_of_le
      (fun m => norm_nonneg _)
      hn hg.summable

  have hpos :
      Summable
        (fun m : ℕ => c ((m : ℤ)+2)) :=
    hposNorm.of_norm

  have hneg :
      Summable
        (fun m : ℕ => c (-((m : ℤ)+2))) :=
    hnegNorm.of_norm

  have hc : Summable c :=
    (integer_three_mode_sum c _ _
      hpos.hasSum hneg.hasSum).summable

  let v : ℤ → ℂ :=
    fun n => c n • fourier n x

  have hvnorm (n : ℤ) :
      ‖v n‖ = ‖c n‖ := by
    change ‖c n • fourier n x‖ = _
    rw [norm_smul,
      show ‖fourier n x‖ = 1 from
        Circle.norm_coe _,
      mul_one]

  have hvpos :
      Summable
        (fun m : ℕ => v ((m : ℤ)+2)) := by
    apply Summable.of_norm
    simpa only [hvnorm] using hposNorm

  have hvneg :
      Summable
        (fun m : ℕ => v (-((m : ℤ)+2))) := by
    apply Summable.of_norm
    simpa only [hvnorm] using hnegNorm

  let P : ℂ :=
    ∑' m : ℕ, v ((m : ℤ)+2)

  let N : ℂ :=
    ∑' m : ℕ, v (-((m : ℤ)+2))

  have hP : ‖P‖ ≤ A := by
    dsimp [P]
    apply tsum_of_norm_bounded hg
    intro m
    rw [hvnorm]
    exact hp m

  have hN : ‖N‖ ≤ A := by
    dsimp [N]
    apply tsum_of_norm_bounded hg
    intro m
    rw [hvnorm]
    exact hn m

  have hsplit :
      HasSum v
        (v 0 + v 1 + v (-1) + P + N) :=
    integer_three_mode_sum v P N
      hvpos.hasSum hvneg.hasSum

  have hrec : HasSum v (f x) :=
    has_pointwise_sum_fourier_series_of_summable
      (f := f) hc x

  have heq :
      f x = v 0 + v 1 + v (-1) + P + N :=
    hrec.unique hsplit

  change
    ‖f x - (v 0 + v 1 + v (-1))‖ ≤ 2*A

  rw [heq,
    show v 0 + v 1 + v (-1) + P + N -
      (v 0 + v 1 + v (-1)) = P + N by abel]

  calc
    ‖P + N‖ ≤ ‖P‖ + ‖N‖ :=
      norm_add_le _ _
    _ ≤ 2*A := by linarith


/-- Positive and negative complex frequencies
    are controlled by the same real coefficients. -/
theorem circle_raw_coeff_bounds
    (k : ℝ → ℝ → ℝ)
    (t : ℝ)
    (hf : Continuous (k t))
    (hp : Function.Periodic
      (k t) (2 * Real.pi))
    (n : ℕ) :
    let A :=
      (1 / (2 * Real.pi)) *
        (|rawFourierCoeff k n 0 t| +
         |rawFourierCoeff k n
           (-Real.pi/2) t|)
    ‖fourierCoeff
        (periodicCircle (k t) hf hp)
        (n : ℤ)‖ ≤ A ∧
    ‖fourierCoeff
        (periodicCircle (k t) hf hp)
        (-(n : ℤ))‖ ≤ A := by

  have hcos :
      realCosIntegral (k t) (n : ℤ) =
        rawFourierCoeff k n 0 t := by
    simp [realCosIntegral, rawFourierCoeff]

  have hsin :
      realSinIntegral (k t) (n : ℤ) =
        rawFourierCoeff k n
          (-Real.pi/2) t := by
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

  have hcosNeg :
      realCosIntegral (k t) (-(n : ℤ)) =
        realCosIntegral (k t) (n : ℤ) := by
    simp [realCosIntegral, neg_mul]

  have hsinNeg :
      realSinIntegral (k t) (-(n : ℤ)) =
        -realSinIntegral (k t) (n : ℤ) := by
    simp [realSinIntegral, neg_mul,
      intervalIntegral.integral_neg]

  dsimp
  constructor
  · simpa only [hcos, hsin] using
      circle_coeff_norm_bound
        (k t) hf hp (n : ℤ)
  · simpa only [hcosNeg, hsinNeg,
      abs_neg, hcos, hsin] using
      circle_coeff_norm_bound
        (k t) hf hp (-(n : ℤ))


#print axioms integer_three_mode_sum
#print axioms circle_remainder_bound
#print axioms circle_raw_coeff_bounds

end PlanarC43
