# Controller degree at the boundary of simultaneous stabilization

Haibo Lu · Shanghai Institute of Technology

[Article](Controller-Degree.pdf) · [LaTeX entry point](paper/main.tex) · [Source notes](verification/SOURCES.md) · [Recorded run](verification/RESULTS.txt)

The article is self-contained apart from the mathematical background and cited results. It proves a sharp degree law at boundary families with distinct directions on the circle and an effective bound with a logarithmic factor allowing collisions. It leaves exact recognition of a critical radius of one open. The computer checks below concern selected finite constructions and formulas. They do not certify the analytic arguments or implement the general search for the constant in Theorem 1.3.

## Reproduction

Extract the archive to a new directory and change to its root. The following commands check the distributed files and run the tests offline. The build replaces the local PDF with a newly compiled copy. Use a disposable extraction.

~~~sh
sha256sum --check SHA256SUMS
python3 -B verification/reproduce.py
~~~

For a byte comparison on the same toolchain, use this run in a fresh extraction.

~~~sh
python3 -B verification/reproduce.py --same-pdf > repeat.txt
cmp repeat.txt verification/RESULTS.txt
sha256sum --check SHA256SUMS
~~~

The TeX distribution, fonts, line breaks and PDF utility versions can affect bytes and page statistics. A byte match is only expected on a matching toolchain. The build fixes the timestamp input and suppresses volatile PDF metadata. It writes its working files in `work/build/`. The ZIP manifest covers the supplied files other than itself.

| Command | Requirements and purpose |
|---|---|
| `python3 -B verification/exact.py` | Python standard library only. Exact rational root tests, degree certificates, interpolation and a density enclosure. |
| `python3 -B verification/identities.py` | SymPy. Symbolic identities and a rational sign estimate. |
| `python3 -B verification/build.py` | pdfLaTeX with `amsart`, `geometry`, `amsmath`, `amssymb`, `amscd`, `lmodern`, `microtype`, `hyperref` and their dependencies. Four passes, no shell escape, no BibTeX. If the format is missing, the script uses `pdftex` and `pdflatex.ini` to build it locally. |
| `python3 -B verification/artifact.py` | pypdf and Poppler's `pdftotext` and `pdffonts`. Audits the source and PDF, including the auxiliary records and log after building. Compares equation targets with the positions of the printed tags on each page. |
| `python3 -B verification/reproduce.py` | All of the above plus Ghostscript (`gs`) to interpret every page. No remote documents are fetched. |

The recorded run used Python 3.14.4, SymPy 1.14.0, pypdf 6.18.0, pdfTeX 1.40.28 (TeX Live 2025/Debian), LaTeX2e 2025-11-01, amsart 2.20.6, Latin Modern 1.6.1, microtype 3.2d, hyperref 7.01o, Poppler 26.01.0 and Ghostscript 10.06.0. To compile the article separately with a configured pdfLaTeX installation, run `pdflatex -no-shell-escape -halt-on-error main.tex` in `paper/` and repeat until the references settle.

## What the exact tests establish

Coefficient lists are in ascending order, with the empty list representing the zero polynomial. A witness is a column $(Y,X)^t$ for $K=X/Y$ in negative feedback. The function `row_certificate` checks (1.1), requiring zero-free products $U_i=d_iY+n_iX$ on the **closed** unit disk and $Y(e)\ne0$. The function `strict` also requires proper plants, so $d_i(e)\ne0$ for each $i$. Both test the raw column on the given rows. A rejected unreduced column need not imply failure of the reduced controller.

### Two tests for a polynomial

For a nonconstant real polynomial $p=\sum_{j=0}^n a_jz^j$ without zeros on the closed disk, the product of root moduli gives $|a_0|>|a_n|$. When this holds, replace $p$ by

$$a_0p(z)-a_n z^n p(1/z).$$

This reduces the degree. A zero on the circle persists, and if there is no such zero then Rouché's theorem preserves the number of interior zeros. A nonzero constant succeeds. The second test checks $p(1)\ne0$ and applies the Hurwitz criterion to $(s+1)^n p((s-1)/(s+1))$ after normalizing its leading sign. The exterior of the disk corresponds to the open left half-plane. Integer elimination computes the leading minors, stopping at the first nonpositive one. The tests compare 11 prescribed results and all $5^5$ lists of length five over $\{-2,-1,0,1,2\}$, including trailing zeros.

### Section 2

* Section 2.5 gives a family where a collision on the circle invalidates the lower degree bound. The code checks the two endpoint signs and five rational contractions $r=1-2^{-k}$, with $k=1,2,10,40,160$. The real-part inequality in the paper applies to the entire interval.
* For Corollary 2.3 the interval $0.228473290522<\beta_*<0.228473290523$ follows from rational bounds. Use Machin's formula for $\pi$ with odd and even partial sums of the arctangent series. For $\Gamma(1/4)=4\int_0^\infty e^{-x^4}\,dx$ integrate the Taylor polynomials in $x^4$ through orders 319 and 320 on $[0,3]$. The signs follow from Taylor's remainder. For $x\ge3$, $x^4\ge81+108(x-3)$, so the tail is bounded by $4/(108\cdot2^{81})$. No floating-point comparison with the threshold is used.
* For the same symmetric pair, the column $(2+z^2,-z)^t$ fails at $\beta=2/3$ because of boundary roots and works at $\beta=3/4$.
* At $\beta=1/3$ the code constructs an integer column of degree at most 18. Write $Y=3b(z^2)$ and $X=(a(z^2)-3b(z^2))/z$. The arrays for $b$ and $a$ are

~~~
b = [32768, 101018, 119236, 83576, 66145, 52802, 25607, 10923, 6576, 1984]
a = [98304, 81869, 107149, 103681, 36361, 41361, 16730, 13468, 447, 1264]
~~~

The constant terms cancel in $X$. The three products are $Y$ and $z a(z^2)\pm b(z^2)$. Both exact root tests succeed. The bound is an upper certificate. No minimality assertion is made.

For reproducibility the code also regenerates this candidate. Take the even and odd formal solutions $U(x^2),xV(x^2)$ of $4(1-x^2)^2 y''+(3+x^2)y=0$, with $U(0)=V(0)=1$. By series reversion the inverse of $xV(x^2)/U(x^2)$ is $xC(x^2)$ with $[t^j]C=[t^j]\bigl(U/V\bigr)^{2j+1}/(2j+1)$. Solve for the $[9/9]$ Padé approximant $p/q$ of $C$ through degree 18, with $q_0=1$. Round $2^{15}3^{2j}q_j$ and $2^{15}3^{2j+1}p_j$ to nearest integers, breaking ties to even. This is a way of generating a candidate. Only the polynomial tests are used for its validity.

The script checks both original-variable substitutions of Section 2.1 on that column at 19 distinct rational points, enough for the degree-18 identities. It also checks the continuous-time coefficient bound. For Example 2.4 the trial controller $K=0$ is tested at $R=1/(2p)$ for $3\le p\le8$.

### Sections 3–9

The example from Section 2.5 distinguishes the two radii in Proposition 3.2. At radius one, the products of $(1-z^2,-2)^t$ are $1-z^2$ times $1,z+2,z+4$, respectively. They vanish at the endpoints. At each of the five smaller radii $r=1-1/N$, $N=2^k$, both signs of the constant column $(2N-1,-2N^2)^t$ pass (1.1) for $V_r$. The tests check all three signs at zero and the bound of $2k+2$ bits per coefficient.

For the family in Corollary 2.3, set $r=\beta=1/3$. The column $(2+z^2,-3z)^t$ passes (1.1) for the dilated rows, although the second denominator vanishes at $e=1$. Theorem 1.3 applies to the rows at such trial radii.

For a common Blaschke product $B=P/Q$ with a double node at $-2/3$, a triple node at $1/4$ and a simple node at zero, the code checks two inputs $1/(b-z)$ at $b=6/5,3/2$. With $c=Q(b)/P(b)$ the interpolant has numerator $(Q-cP)/(b-z)$ and denominator $Q$. Exact polynomial division and the residual $c B/(b-z)$ verify the simultaneous Hermite conditions in (3.10).

The symbolic checks cover the three-row relation, the projection formula, controller coordinates and radial scaling, the Laplacian and the dyadic Harnack comparison, parabolic conjugation, separation of disks, the fourth-power modulus identity and logarithmic derivative in Lemma 9.1. Cancellation of the final Cauchy kernel is tested with symbolic polynomials of degree at most four and $m=1,2,3,6$. The proof of the cancellation for every degree uses $J_m^0(1)=1$ in Section 9.3.
