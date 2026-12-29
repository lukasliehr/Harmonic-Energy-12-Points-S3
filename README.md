# The minimal harmonic energy of 12 points on S³

> This repository is part of the ongoing project **Lean Verification and Computer-Assisted Proofs in Geometry**, led by Henry Cohn, Javier Gómez-Serrano, Liudmyla Kryvonos, Lukas Liehr, and Mitchell A. Taylor. The project homepage [lean-geometry.com](https://lean-geometry.com) provides links to various other repositories associated with the project.

This repository contains a Lean 4 formalization of the solution to the minimization problem of the harmonic energy of
$N=12$ points on the sphere $S^3$. The main theorem says that a twisted product of a regular hexagon
and a square, which lies on a torus, is the unique minimizer of the harmonic energy, and that the
minimal energy is $34.4236445004\ldots$, the least value of an explicit rational function of one
variable.

![The minimizer for 12 points on the three-sphere: twelve points on a torus, joined by lines between nearest points, which divide the torus into twelve quadrilaterals. The torus rotates about its axis.](Visualization/twisted-hexagon-square.svg)

## Preliminaries

The *harmonic energy* of a configuration $Y=(y_1,\ldots,y_{12})$ of twelve distinct points on the
unit sphere $S^3\subset\mathbb{R}^4$ is

```math
E(Y)=\sum_{1\le i\lt j\le 12}\frac{1}{\lVert y_i-y_j\rVert^{2}}.
```

It is the electrostatic energy of unit charges at the points of $Y$: the potential of a point
charge in $\mathbb{R}^4$ is proportional to $1/r^2$.

In what follows, for $0\lt p\lt 1$ let $X_p=(x_0,\ldots,x_{11})$ be the configuration of the twelve
points

```math
x_j=\Bigl(\sqrt{p}\,\cos\tfrac{\pi j}{3},\ \sqrt{p}\,\sin\tfrac{\pi j}{3},\ \sqrt{1-p}\,\cos\tfrac{\pi j}{2},\ \sqrt{1-p}\,\sin\tfrac{\pi j}{2}\Bigr),\qquad j=0,\ldots,11:
```

a twisted product of a regular hexagon and a square, which lies on a torus. The inner product of
two different points of $X_p$ is one of the following five numbers:

| Inner product | $\frac p2-1$ | $-p$ | $2p-1$ | $1-\frac{3p}2$ | $\frac p2$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| Number of pairs | 12 | 12 | 6 | 12 | 24 |

Let

```math
G(p)=\frac{24}{2-p}+\frac{12}{4-p}+\frac{6}{1+p}+\frac{4}{p}+\frac{3}{2(1-p)}.
```

## Formalized theorem

**Theorem.** The function $G$ has exactly one minimum point on the interval $(0,1)$: a number $p$
with $0\lt p\lt 1$ and $G(p)\lt G(q)$ for all $q\ne p$ with $0\lt q\lt 1$. For this number $p$ the
configuration $X_p$ from above has the following properties:

1. Every configuration $Y$ of 12 distinct points on $S^3$ satisfies $E(Y)\ge E(X_p)$, with equality
   if and only if $Y$ arises from $X_p$ by an orthogonal transformation and a relabelling of the
   points.
2. The minimal energy is $E(X_p)=G(p)$.
3. The numbers are $p=0.5096860969\ldots$ and $E(X_p)=34.4236445004\ldots$

`minimal_energy_12_points` is the Lean formulation of this theorem. The following declaration
is from [Showcase.lean](Showcase.lean), which contains all definitions that the statement uses and
imports only Mathlib. In it `energy` is the harmonic energy $E$, `X p` is the configuration $X_p$,
`G p` is $G(p)$, and `IsMinimumPoint p` says that $G$ has its least value on the interval $(0,1)$ at
$p$ and only there.

```lean
theorem minimal_energy_12_points :
    ∃ p, IsMinimumPoint p ∧
      IsUniqueMinimizer (X p) ∧
      energy (X p) = G p ∧
      (0.5096860969 < p ∧ p < 0.5096860970) ∧
      34.4236445004 < energy (X p) ∧ energy (X p) < 34.4236445005
```

<table><tr><td>

**Dependencies:** The proof of `minimal_energy_12_points` in
[Showcase_WithProofs.lean](Showcase_WithProofs.lean) compiles and depends only on `propext`,
`Classical.choice` and `Quot.sound`.

</td></tr></table>

## Lean entry points

- [Showcase.lean](Showcase.lean): the definitions and the statement of the theorem, with `sorry`
  in place of the proof. Mathlib is its only import.
- [Showcase_WithProofs.lean](Showcase_WithProofs.lean): the same definitions and the same
  statement with the complete proof, followed by a test of its axioms.
- [LeanCode/HE/Statement.lean](LeanCode/HE/Statement.lean): the theorem in the coordinates of
  the proof, `HE.Harmonic12`.
- [LeanCode/HE/FourPointTotal.lean](LeanCode/HE/FourPointTotal.lean): the identity between
  polynomials in the six inner products of four points which gives a lower bound for the energy,
  `HE.FP.total`.
- [LeanCode/HE/FourPointUnique.lean](LeanCode/HE/FourPointUnique.lean): the value of the identity
  at one point with very large integer coordinates bounds all its coefficients, `HE.FP.nrm_le`.
- [LeanCode/HE/FourPointTarget.lean](LeanCode/HE/FourPointTarget.lean): the lower bound for the
  energy with a penalty for every inner product that does not occur in the minimizer,
  `HE.FP.penaltyBound_of`.
- [LeanCode/HE/FrameSound.lean](LeanCode/HE/FrameSound.lean): the inner products of four points
  determine those of all points, `HE.Frame.found_of`.
- [LeanCode/HE/LocalApprox.lean](LeanCode/HE/LocalApprox.lean): uniqueness in a neighbourhood of
  the minimizer, `HE.Local.local_min`.
- [LeanCode/HE/Final.lean](LeanCode/HE/Final.lean): optimality and uniqueness from the parts of
  the proof, `HE.unique_of`.
- [Certificates/N12/Bound.lean](Certificates/N12/Bound.lean): the lower bound for the energy with
  the penalty, from the certificate of the four-point bound, `HE.FP.N12.penaltyBound`.
- [Certificates/N12/Main.lean](Certificates/N12/Main.lean): the theorem
  `HE.harmonic12 : HE.Harmonic12`. [LeanCode/HE/Euclidean.lean](LeanCode/HE/Euclidean.lean)
  translates it into the statement of the showcase file.
- [comparator.json](comparator.json): Comparator configuration for the theorem and its
  definitions in the two showcase files.

## Repository layout

| Path | Contents |
| --- | --- |
| [Showcase.lean](Showcase.lean) | The statement of the main theorem, self-contained on the basis of Mathlib. |
| [Showcase_WithProofs.lean](Showcase_WithProofs.lean) | The same statement with its proof. |
| [Certificates](Certificates) | The proof for 12 points with its certificates: 8 Lean modules with exact data, the kernel checks and the statements that follow from them. |
| [AnalyticArguments](AnalyticArguments) | The proof in the form that Lean verifies (TeX and PDF): the theorem, the arguments between the finite checks, the statements that the finite checks establish, and the names of the Lean theorems. |
| [LeanCode](LeanCode) | The Lean code of the verification: statements, checkers, soundness theorems, and the general theorems of the proof. |
| [Visualization](Visualization) | The animation above, an SVG file of 85 kB, and the program that writes it. |
| [lakefile.toml](lakefile.toml), [lake-manifest.json](lake-manifest.json), [lean-toolchain](lean-toolchain) | The Lake project. They pin Lean 4.33.0 and the revision of Mathlib. |

## Building

The project uses Lean 4.33.0. The dependencies are pinned in
[lake-manifest.json](lake-manifest.json). To compile the library, the certificates and both
showcase files, run

```sh
lake exe cache get
LEAN_NUM_THREADS=2 lake build --log-level=warning
```

`Showcase.lean` produces one expected `sorry` warning. `LEAN_NUM_THREADS` is the number of
modules compiled at a time. A complete build compiles the 67 modules of this repository on
top of Mathlib.
