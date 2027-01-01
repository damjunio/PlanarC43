# Sharp C<sup>4/3</sup> estimates for planar infinity-harmonic functions

[![Lean Verification](https://github.com/damjunio/PlanarC43/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/damjunio/PlanarC43/actions/workflows/lean.yml)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25854254.svg)](https://doi.org/10.5281/zenodo.25854254)

Lean 4 companion to the paper by Damião Júnio Araújo (Universidade Federal da Paraíba).

## What is verified

The final theorem [PlanarC43.paper_from_all_literature_inputs](PlanarC43/SpeedEndpoint.lean) derives both quantitative upper estimates in the paper, conditional on seven explicit mathematical hypotheses. For a planar infinity-harmonic function on a disk of radius R, the estimates on the concentric half-disk control

- the supremum of the gradient and its 1/3-Hölder seminorm in terms of the oscillation,
- the 2/3-Hölder seminorm of the squared gradient length in terms of the squared oscillation.

[Verify.lean](Verify.lean) gives both inequalities explicitly and checks that the final theorem has the required type. It also displays the definitions of the hypotheses and prints the theorem's axiom dependencies.

## Reproduce the check

Install [Lean via Elan](https://lean-lang.org/install/) and Git. In a fresh copy of this repository, open a terminal in the directory containing lakefile.toml. Internet access is needed to fetch dependencies on first use.

```sh
lake exe cache get
lake build
lake env lean Verify.lean
```

The project pins Lean and Mathlib to v4.24.0. Keep the supplied lake-manifest.json to reproduce the dependency revisions. The first command downloads the Mathlib cache to reduce compilation time.

All commands should finish successfully. Look for the theorem name, its two conclusions and its axiom report. The expected foundational dependencies are propext, Classical.choice and Quot.sound. The axiom report does not list theorem arguments. Inspect the theorem type to see the seven external inputs.

## Scope of the proof

The arguments of the theorem are

1. PlanarDegreeTheory — degree theory with the required homotopy, reflection and additivity laws.
2. EvansSavin — the interior regularity estimate of Evans and Savin.
3. XuFlat — the near-affine estimate, including nonvanishing.
4. XuFiniteCriticalInput — finiteness of the critical set under the boundary gap.
5. XuLocalIndexInput — the index of an isolated critical point.
6. XuFourEdgeCylinderInput — inverse coordinates for four-edge levels.
7. XuCriticalAsymptoticInput — critical point asymptotics and the degree-two profile.

The mathematical sources include Evans and Savin, $C^{1,\alpha}$ regularity for infinity harmonic functions in two dimensions, and Kai Xu, [Infinity-harmonic functions and inverse mean curvature flow clusters](https://arxiv.org/abs/2607.06698v1). See the paper's section on the scope of the formalization for the exact specializations.

The proof is conditional on these inputs. Their proofs, their specialization from the literature, and the sharpness examples are outside the final Lean theorem. Some source comments refer to earlier working drafts. The statement in Verify.lean specifies the scope of this release.
