# From the paper to the proof terms

The source is Haibo Lu's [final 34-page author revision](../Controller-Degree.pdf#page=2), identified by its SHA-256 in [formalization.yaml](formalization.yaml). The frozen files retain references to the earlier 33-page manuscript. Relative to that manuscript, the last sentence of Theorem 1.2 explicitly repeats the boundary and separation assumptions already governing that clause. Theorem 1.3 is unchanged. The final text edits leave both theorem statements and all proofs byte-for-byte unchanged from the preceding 34-page draft. The sentence immediately following [(1.1)](../reproduction/paper/introduction.tex#L51-L56) restates the closed-disk condition in `Works`. The open-disk requirement in [Definition 1.1](../reproduction/paper/introduction.tex#L58-L69) corresponds to `Feasible`. The enclosing disk for the second Goldberg constant and the date of a bibliographic revision concern the literature discussion.

| Paper | Independent statement | Proposition without a proof | Proof with the same signature |
|---|---|---|---|
| [Theorem 1.2](../reproduction/paper/introduction.tex#L108-L133) | [Boundary12.theorem_1_2](Boundary12/Challenge.lean#L194-L202) | [Boundary12.statement](Boundary12/Statement.lean#L194) | [Boundary12.Solution](Boundary12/Solution.lean) |
| [Theorem 1.3](../reproduction/paper/introduction.tex#L146-L158) | [Effective13.theorem_1_3](Effective13/Challenge.lean#L120-L134) | [Effective13.statement](Effective13/Statement.lean#L120) | [Effective13.Solution](Effective13/Solution.lean) |

The [joint question](DegreeTools/Challenge.lean) keeps the two declaration names and their separate namespaces. Each proof is independently usable as an inhabitant of the corresponding proposition. The [joint proof entry](DegreeTools/Solution.lean) re-exports both. No additional hypothesis connects them. The mathematical interpretation of the definitions below is a source correspondence argument. Lean checks deductions from those definitions.

## Shared conventions

The first 14 definitions occur separately in [Boundary12](Boundary12/Challenge.lean#L27-L82) and [Effective13](Effective13/Challenge.lean#L24-L79).

| Definition | Meaning and scope |
|---|---|
| `PairR`, `Row`, `atC`, `values` | Ordered real polynomial pairs, evaluated over the complex numbers. Use denominator first, with rows indexed by `Fin p`. |
| `product`, `radial` | Multiply a row and column bilinearly. Only the row is evaluated at $rz$. |
| `ProperRows`, `DistinctPlants` | Coprimality and $d_i(e)\ne0$ for the original rows. Distinct rational plants have pairwise determinant polynomials that are not identically zero. Isolated collisions are allowed. |
| `Feasible` | Definition 1.1 uses a holomorphic column on the open disk with conjugation symmetry and nonzero products. Values outside the disk carry no conditions. No extra condition at infinity is imposed. |
| `Works` | Equation (1.1) uses $Y(e)\ne0$ and nonzero products on the **closed** unit disk. The index type can be a subtype, including the empty subtype. |
| `PairZ`, `toRealPair` | Apply (1.1) to the real image of the same integer column. No reduction is required. |
| `bits`, `SizeAtMost` | Bound the maximum of the two natural degrees and the cost $\lceil\log_2(2+\lvert a\rvert)\rceil$ for every coefficient of either entry. Zero costs one bit. The bound applies before cancellation. |

In [§2.1](../reproduction/paper/columns.tex#L8-L39) the coordinate is $z=(s-1)/(s+1)$ in continuous time and $z=1/w$ in discrete time. Thus $e=1$ or $e=0$, respectively. For reduced rows and controller column, the four closed-loop fractions have denominator $d_iY+n_iX$ and numerators $d_iY,n_iY,d_iX,n_iX$. At least one numerator is nonzero at any root of the denominator. This gives the internal stability criterion. A common factor of a successful column has no zero on the closed disk. Cancellation can only lower its cost in degrees, so minimizing over all columns gives the same least controller degree.

## Theorem 1.2

| Paper | Lean definitions in Boundary12 | Quantifiers and boundary cases |
|---|---|---|
| (1.1), (1.2) | `Admissible`, `Ambient`, `S`, `nu` | A competing row has a real rational representation $(D/Q,N/Q)$ on some open neighborhood of the closed disk. The denominator has no zeros there, the numerators never vanish together and the plant is proper at $e$. Degrees are unrestricted. The extended natural infimum is infinite for no feasible column and a minimum otherwise. |
| Definition 1.1 | `rows`, `radius`, `Critical` | The extended supremum includes zero and allows infinity. Criticality requires both open feasibility at one and infinite minimum degree. Attainment of a supremum is not assumed. |
| (1.2) and (1.2a) | `length₂`, `factorDist`, `det`, `pairing`, `circle`, `PassesGapTest`, `gap` | The closed-disk norm uses the given representative. For the gap, the pairing with conjugate transpose must be nonzero on the circle and have winding zero. Failure of either test gives gap one. Otherwise take the supremum of the absolute determinant divided by the product of row lengths. |
| (1.2), (1.4) | `maxDist`, `delta` | Match indices in order. Both infima range over the very same ambient families with minimum controller degree at most $n$. Repeated competitors are allowed. Constant rows $(1,0)$ with column $(1,0)^t$ make the competitor set nonempty even at zero. |
| First two assertions | `OpenStabilizable`, `Boundary` | For every $p\ge3$ and each convention $e$, openness applies to the whole stabilizable space, including repetitions. At distinct proper plants every relative ball meeting both sides is equivalent to $R_*=1$, in turn equivalent to criticality. |
| (1.3) | `Separated` | Require every pairwise determinant to be nonzero at **every** point of the unit circle. Interior collisions remain unrestricted. This condition applies only to the next three rows, together with boundary membership. |
| (1.4) | `SharpDistances` | Choose positive $c,C$ and a positive integer $N$. For every $n\ge N$ each distance lies between $c/n$ and $C/n$. Taking the smaller lower constant and larger upper constant recovers the joint form. |
| (1.4) and the next sentences | `SharpRadial` | For all $r$ in one left neighborhood of one, the rows remain proper by continuity, and a finite minimum lies between $c/(1-r)$ and $C/(1-r)$. A possibly different integer column has degree and individual bit costs at most $C/(1-r)$. |
| Last sentence | `AllProperSubfamilies` | Every strict subset of the indices has its own single common stabilizing column. The empty family can use $(1,0)^t$. |

A pair of legal representatives for the same plant differs by a nonvanishing holomorphic scalar near the disk. Divide locally by a nonzero component and agree on overlaps. This scalar contributes no winding on the circle, preserves the product zero set and cancels from the normalized determinant. Thus the gap balls and stabilizability predicates pull back from plant space. The factor norm still observes the chosen scale. The continuous logarithm along the parametrized circle returns to its initial value precisely at winding zero, even if a principal logarithm would cross its cut.

For example, at $e=1$ the rows $(1,0)$ and $(z,t)$ with $t>0$ have pairing $z$. It never vanishes on the circle but winds once, so the gap equals one. In [§2.5](../reproduction/paper/columns.tex#L275-L292) a collision at the endpoints permits degree zero after contraction and leaves an unstabilizable proper pair at the boundary. This explains the location of the separation condition.

## Theorem 1.3

The original family is distinct with $p\ge3$ and has proper coprime rows for at least one allowed convention. For fixed $V$ and real $0<a<b$, a single positive $C$ works for every admissible $e$, every real $R\in[a,b]$ and every real $0<\delta\le1/2$ for which $W_V(R)$ holds. The integer column may depend on those choices. Its maximum degree and each coefficient cost are bounded by $C\delta^{-1}\log(2/\delta)$. The logarithm in this bound is natural.

There is no separation or trial properness hypothesis. For example at $e=1$ take rows $(1,0),(2z-1,1),(2z-1,2)$, $R=a=1$, $b=2$ and $\delta=1/2$. The column $(1,4)^t$ has products $1,2z+3,2z+7$ before contraction and $1,z+3,z+7$ afterwards. Both trial denominators of the last two plants vanish at one. The products still pass (1.1).

| Lean definitions in Effective13 | Effective meaning |
|---|---|
| `AlgebraicData` | Only the row coefficients and the two endpoints must be real algebraic for the computability clause. |
| `rational`, `RootCode`, `NamesRoot` | Rational bounds encode signed numerators and positive denominators. An ascending integer coefficient list describes a nonzero polynomial with a unique real root in the indicated open interval. Repeated roots are allowed. |
| `NamesPoly`, `Input`, `NamesData` | List coefficients from low to high, with an empty list for zero. List each denominator and numerator in order and then name both endpoints. List lengths and values must match. |

A single total recursive $F$ is chosen **before** the data. For algebraic data there must be at least one valid name, and every valid name must return the same integer representing $C$. This remains required for a window with no feasible radius. A positive upper bound may be enlarged to an integer. The algorithm receives neither a feasibility oracle nor $R,\delta,e$ nor a holomorphic witness. Existence of a column at arbitrary real trial parameters is a separate conclusion. The finite search for prescribed algebraic radii is an application in the paper.

## Proof routes

| Paper | Selected Lean steps and choices |
|---|---|
| §2 | [Openness](Boundary12/Openness.lean), [gap comparison](Boundary12/GapToFactor.lean) and [closure](Boundary12/Closure.lean#L101) prove the qualitative part. The normal-family argument uses an explicit [Schottky estimate](DegreeTools/Schottky.lean#L75) in place of an appeal to a numerical Landau constant. |
| §3 | [WindowEstimate](Effective13/WindowEstimate.lean#L42) proves the general window bound using relative errors, interpolation and rounding. [CommonBound](Effective13/CommonBound.lean#L137) and [Constant](Effective13/Constant.lean) supply the algebraic branch. `computed_comp` proves total computability, `NamesData.computed_eq` gives name independence and `NamesData.window` gives the same bound throughout the interval. |
| §§4–6 | Successive covers and limits build the moving covering family. [Transport](Boundary12/CoverTransport.lean), [Nehari's dichotomy](DegreeTools/Nehari.lean#L1262), [critical continuation](Boundary12/CriticalLift.lean), [perturbation](Boundary12/PerturbLift.lean) and [center estimates](Boundary12/Centers.lean) control the lift. |
| §7 | [LowerBound](Boundary12/LowerBound.lean) obtains the annular speed estimate and combines it with the [spherical area bound](Boundary12/Spherical.lean#L24). The [proper-subfamily argument](Boundary12/Subfamilies.lean#L581) treats the smaller cases as well. |
| §§8–9 | [Phase selection](Boundary12/PhaseFixedPoint.lean#L651), [deformation](Boundary12/DeformLift.lean#L1501), [rational weights](Boundary12/RationalWeight.lean#L527) and [approximation](Boundary12/SharpUpper.lean#L923) give the sharp upper bound. [RateTransfer](Boundary12/RateTransfer.lean#L70) converts both column estimates to the stated infima and radial minimum. |

The cited external Lean extracts and changes are listed in [REUSE.md](REUSE.md). The [examples and applications](../reproduction/paper/columns.tex#L295-L405) and the finite certificate computations are outside the two selected targets.
