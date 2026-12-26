# Authorship, licenses and source provenance

Haibo Lu is the author and responsible maintainer. The repository [LICENSE](../LICENSE) applies to original Lean code and the accompanying verification scripts under Apache-2.0. The paper and its LaTeX manuscript are [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The paper's reproduction archive is distributed intact. No change of terms for other material inside it is implied. The disclosure in [formalization.yaml](formalization.yaml) describes automation and review.

## Adapted source files

The five ports below retain their attribution headers and namespaces. The [original file hashes](sources/ORIGINAL.sha256) cover the ported sources and license copies. Only the proof side uses them. The Challenges import Mathlib directly.

| Port | Upstream files and inclusive lines | Changes and use |
|---|---|---|
| [HalfPlane](DegreeTools/HalfPlane.lean) | [Haibo Lu, critical-excitation-ratio](https://github.com/h-lu/critical-excitation-ratio/tree/dd34b02e2d04562e4ffd3533f6e05c8dc10ea468/Excitation), `Sample.lean` 17, `Cayley.lean` 13–14 and 18–82, `Harnack.lean` 15–94 | Selected declarations, narrower imports. Half-plane estimates supply radial Harnack control. |
| [LogIncrement](DegreeTools/LogIncrement.lean) | [LogIncrement.lean](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Analysis/IntegralMeans/LogIncrement.lean) 21–77, 210–377, 402–405 | Logarithm lifting, perturbation and winding. Omits plane derivative applications. |
| [Montel](DegreeTools/Montel.lean) | [MontelExpandingDomains.lean](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Analysis/SymmetricDomains/MontelExpandingDomains.lean) 3–247 | Normal-family subsequence theorem. An additional upstream import was unnecessary. |
| [PoissonExtension](DegreeTools/PoissonExtension.lean) | [PoissonExtension.lean](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Analysis/Crouzeix/PoissonExtension.lean) 2–215 | Harmonic extension. Uses `poissonKernel_def` for the current API. |
| [Area](DegreeTools/Area.lean) | [Degree.lean](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Analysis/IntegralMeans/Degree.lean) 404–505 | Regular-set area formula for the lower bound. Uses `hasStrictFDerivAt_fderiv` and an explicit intersection projection. |

The first extract is under the [upstream Apache license](sources/Excitation.LICENSE) with the [original scope statement](sources/Excitation.SCOPE.md). The other four come from [OpenAI math, Lean subtree](https://github.com/openai/math/tree/231fff3d84657fd4e36282e32c099d048bbe6b68/lean) under its [Apache license](sources/OpenAI.LICENSE). They were ported from Lean 4.34.1 with focused imports, module headers and public declarations for Lean 4.36.0. No upstream paper theorem is a premise of either Challenge.

## External packages and tools

The [manifest](lake-manifest.json) identifies all nine public Git dependencies by URL and full revision. The only direct package is [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). Mathlib, plausible, LeanSearchClient, importGraph, proofwidgets, aesop, Qq and batteries have Apache-2.0 root licenses. Cli has an MIT root license. [Package license digests](sources/packages.sha256) refer to the actual files in the checked-out dependency tree.

The [Lean release](lean-toolchain) corresponds to commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. [Tool hashes](sources/tools.sha256) describe the original Linux x86-64 installation, including the exporter, Lean checker, con-ron and NanoDa. These are historical reproducibility data. A registry verifier may use different approved binaries. This repository does not distribute toolchains, dependency checkouts or compiled caches.
