# Controller Degree at the Boundary of Simultaneous Stabilization

[![Lean official proof-only verification](https://github.com/h-lu/controller-degree-simultaneous-stabilization/actions/workflows/palomar-preflight.yml/badge.svg?branch=palomar-controller-degree-preflight-20261226)](https://github.com/h-lu/controller-degree-simultaneous-stabilization/actions/runs/51917279342)

**Formalization scope:** Theorems 1.2 and 1.3 passed the official mechanical verification on the [exact historical proof-only commit](https://github.com/h-lu/controller-degree-simultaneous-stabilization/tree/751e4cf7c20fc63f1fd28c79d635e3e68fd326ef/formalization). This is not a claim of main-branch formalization or registry admission. [official run](https://github.com/h-lu/controller-degree-simultaneous-stabilization/actions/runs/51917279342).

**Haibo Lu** · Shanghai Institute of Technology

[Read the paper (PDF, 33 pages)](Controller-Degree.pdf) · [Complete LaTeX and reproducibility archive](Controller-Degree-reproduction.zip) · [Reproduction instructions](reproduction/README.md)

## The problem

A family of different scalar linear time-invariant plants may admit a single internally stabilizing feedback controller, or fail to admit any such controller. Near the boundary between these cases, the required controller can become arbitrarily complicated.

**How much must a critical plant family be perturbed before a controller of degree at most $n$ suffices?** Earlier work established divergence of the smallest controller degree in important examples. This paper establishes a sharp, two-sided quantitative law for general finite families under an explicit boundary-separation condition.

## Main results

Let $V$ be a family of $p\ge3$ distinct proper real rational scalar plants, and let $\nu(V)$ be the least degree of a proper real rational controller that internally stabilizes all of them. Write $\mathcal S$ for the common-stabilizability set.

1. **Sharp degree law (Theorem 1.2).** At a boundary family whose plant directions are pairwise distinct on the unit circle, the distance to families admitting a controller of degree at most $n$ satisfies
   $$\Delta_n^{\mathrm{gap}}(V)\asymp_V\Delta_n(V)\asymp_V n^{-1}.$$
   Here the distances are the intrinsic $\nu$-gap and the uniform coprime-factor norm. Radial contraction $V_r(z)=V(rz)$ attains the same order:
   $$\nu(V_r)\asymp_V(1-r)^{-1},\qquad r\uparrow1.$$
   The lower bound applies even when the perturbed plants have unrestricted degree. Thus no alternative perturbation can improve the required change to $o(1/n)$.

2. **Boundary characterization (Theorem 1.2).** For distinct plants, even allowing collisions on the circle, the boundary $\partial\mathcal S$ is exactly the critical feasible radius $R_*=1$: the associated open-disk holomorphic avoidance problem is feasible while rational stabilization fails.

3. **Effective integer controller construction (Theorem 1.3).** On a fixed positive compact radius interval, allowing collisions, shrinking a feasible radius $R$ to $R(1-\delta)$ yields an integer polynomial controller column whose degree and coefficient bit lengths are bounded by
   $$O\bigl(\delta^{-1}\log(2/\delta)\bigr).$$
   The constant is computable for real algebraic input data and endpoints.

Theorem 1.2 also shows that every proper subfamily of a separated critical family admits simultaneous stabilization. The full assumptions and conclusions are in Theorems 1.2–1.3 (pp. 2–3).

## How the proof works

- **Holomorphic avoidance and boundary geometry.** A coprime polynomial row represents each plant, and simultaneous internal stability becomes the problem of finding a common polynomial column avoiding the corresponding forbidden directions. Compactness and radial contraction identify the exact topological boundary.
- **Sharp lower bound on controller degree.** Holomorphic motion and covering maps of punctured spheres expose the behavior near parabolic cusps. A Hankel-norm equality at criticality yields analytic continuation of the lift. Spherical-derivative estimates on an annulus convert the geometric obstruction into a degree lower bound through the area formula for rational maps.
- **Matching constructive upper bound.** A holomorphic deformation of the lift creates approximation room where the cusp excursions are deepest. Adaptive arc-by-arc rational approximation with Blaschke-product interpolation achieves the matching order, and exact coefficient rounding provides integer polynomial controller columns.
- **Effective approximation with collisions.** Weighted relative-error estimates account for several potentially exponentially small row products simultaneously, yielding the logarithmic-factor bound without a boundary-separation hypothesis.

If reading only one part, start with **Theorem 1.2 and the lower-bound area argument in §7.2**: together they explain why making the plants more complicated does not bypass the controller-degree cost.

## Reproduce the finite checks

Unpack [the source archive](Controller-Degree-reproduction.zip) in a fresh directory. Follow its README to verify the supplied files, exact rational calculations, symbolic checks, and PDF rebuild. The analytic proof is in the paper.

```sh
sha256sum -c SHA256SUMS
python3 -B verification/reproduce.py
```

The paper carries its AI-use declaration. This is the frozen 33-page preprint; the mathematical manuscript and reproduction archive are unchanged.

Paper and LaTeX manuscript: Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)).
