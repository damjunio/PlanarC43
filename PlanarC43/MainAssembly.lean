import PlanarC43.FirstCrossingCompactness

noncomputable section

namespace PlanarC43

/-- The normalized endpoint estimate, with
    first-crossing compactness fully discharged. -/
theorem normalized_endpoint_from_remaining_inputs
    (es : EvansSavin)
    (xu : XuFlat)
    (degree : DegreeReduction)
    (classification : CriticalClassificationInput) :
    NormalizedEndpoint :=
  endpoint_with_classification
    es xu degree
    (first_crossing_compactness_verified es)
    classification


/-- The main planar endpoint regularity theorem,
    reduced to literature, geometry and classification. -/
theorem main_from_remaining_inputs
    (es : EvansSavin)
    (xu : XuFlat)
    (degree : DegreeReduction)
    (classification : CriticalClassificationInput) :
    MainTheorem := by

  have hnorm : NormalizedEndpoint :=
    normalized_endpoint_from_remaining_inputs
      es xu degree classification

  first
  | exact scale_endpoint_verified es hnorm
  | exact scale_endpoint_verified hnorm
  | exact scale_endpoint_verified hnorm es
  | apply scale_endpoint_verified <;> assumption


/-- The combined paper conclusions, including
    the speed estimate, with all verified intermediate
    proof obligations discharged. -/
theorem paper_with_verified_compactness
    (es : EvansSavin)
    (xu : XuFlat)
    (degree : DegreeReduction)
    (classification : CriticalClassificationInput)
    (speed : SpeedFromEndpoint) :
    MainTheorem ∧ SpeedTheorem :=
  paper_with_classification
    es xu degree
    (first_crossing_compactness_verified es)
    classification speed


#print axioms normalized_endpoint_from_remaining_inputs
#print axioms main_from_remaining_inputs
#print axioms paper_with_verified_compactness

end PlanarC43
