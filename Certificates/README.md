# Certificates

The Lean modules of the proof for 12 points, with the data of its certificates: 8 modules
with 0.6 MB of source. They form the Lake library `N12`; the module `N12.Main` is the file
`N12/Main.lean`. The definitions, the checkers and the general theorems are in the folder
[LeanCode](../LeanCode).

| Module | Contents | Main theorems |
| --- | --- | --- |
| [Certificate](N12/Certificate.lean) | The certificate of the four-point bound: matrices of integers, stored by columns, each column as one or a few natural numbers. | |
| [Value](N12/Value.lean) | The value of the identity at one point, in four parts, and the check of its digits. | `HE.FP.N12.value_ok` |
| [Bound](N12/Bound.lean) | The lower bound for the energy with the penalty. | `HE.FP.N12.penaltyBound` |
| [Exact](N12/Exact.lean) | Exact facts about the best configuration, and the number $p$. | `HE.exists_p`, `HE.G12_lt` |
| [Data](N12/Data.lean) | The penalty and its tolerances, and the quadratic form of the local theorem. | `HE.psd12_ok` |
| [Colours](N12/Colours.lean) | The patterns of the colours of four points, with their certificates. | |
| [Endgame](N12/Endgame.lean) | The theorem from the lower bound. | `HE.harmonic12_of` |
| [Main](N12/Main.lean) | The theorem in the form of the library. | `HE.harmonic12` |

The showcase file [Showcase_WithProofs.lean](../Showcase_WithProofs.lean) imports `N12.Main` and
`HE.Euclidean` and translates `HE.harmonic12` into the language of Euclidean space.

## The computer-assisted proof

Lukas Liehr solved the problem for 12 points with a computer-assisted proof in the repository
[HarmonicEnergy](https://github.com/lukasliehr/HarmonicEnergy). The formalization follows the plan
of that proof, with new certificates. Section 7 of
[AnalyticArguments/analytic_arguments.pdf](../AnalyticArguments/analytic_arguments.pdf) compares
the two proofs.
