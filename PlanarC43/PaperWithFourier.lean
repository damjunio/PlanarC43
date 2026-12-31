import PlanarC43.Paper
import PlanarC43.FourierTail

namespace PlanarC43

/-- The paper-level theorem with the Fourier
    decay hypothesis formally discharged. -/
theorem paper_with_verified_fourier
    (es : EvansSavin)
    (xu : XuFlat)
    (localProof : NonzeroFromLiterature)
    (degree : DegreeReduction)
    (inverseProof : InverseFromHeat)
    (geometryProof : StabilityFromGeometry)
    (crossingProof : FirstCrossingCompactness)
    (criticalProof : CriticalFromStability)
    (scalingProof : ScaleEndpoint)
    (speedProof : SpeedFromEndpoint) :
    MainTheorem ∧ SpeedTheorem := by

  exact paper_conditional
    es xu
    fourier_tail_verified
    localProof
    degree
    inverseProof
    geometryProof
    crossingProof
    criticalProof
    scalingProof
    speedProof

#print axioms paper_with_verified_fourier

end PlanarC43
