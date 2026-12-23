# Controller Degree at the Boundary of Simultaneous Stabilization

**Haibo Lu** · Shanghai Institute of Technology

[Read the paper (PDF, 33 pages)](Controller-Degree.pdf) · [Complete LaTeX and reproducibility archive](Controller-Degree-reproduction.zip) · [Reproduction instructions](reproduction/README.md)

## Main results

How far must a family of real rational scalar plants move before a common internally stabilizing controller of bounded degree becomes possible?

- **Sharp quantitative law.** At a boundary family with pairwise distinct plant directions on the unit circle, the distance to families admitting a controller of degree at most (n) is comparable to (1/n), in both the intrinsic ν-gap and the uniform coprime-factor norm. Radial contraction achieves the sharp order, even against competitors with unrestricted plant degrees.
- **Boundary characterization.** For any finite family of distinct plants, including collisions of directions, the stabilizability boundary is exactly the critical feasible radius (R_*=1), where the open-disk avoidance problem has a solution but rational stabilization fails.
- **Effective controller construction.** With collisions allowed, after shrinking a feasible radius by a relative amount δ, an integer polynomial controller column exists with degree and coefficient bit lengths bounded by (O(δ^{-1}\log(2/δ))). The constant is computable for real algebraic input data and endpoints.

See Theorems 1.2 and 1.3 (pp. 2–3) for precise hypotheses and conclusions.

## Reproduce the finite checks

Unpack [the source archive](Controller-Degree-reproduction.zip) in a fresh directory. Follow its README to verify the supplied files, exact rational calculations, symbolic checks, and PDF rebuild. The analytic proof is in the paper.

```sh
sha256sum -c SHA256SUMS
python3 -B verification/reproduce.py
```

The paper carries its AI-use declaration. This is the frozen 33-page preprint; the mathematical manuscript and reproduction archive are unchanged.

Paper and LaTeX manuscript: Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)).
