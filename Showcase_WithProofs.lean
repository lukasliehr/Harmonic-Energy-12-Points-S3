import Mathlib
import HE.Euclidean
import N12.Main

/-!
# The minimal harmonic energy of 12 points on the three-sphere

The *harmonic energy* of distinct points on the unit sphere `S³` of `ℝ⁴` is the sum of `1 / |x - y|²`
over all pairs of points. Which positions of `n` points have the least energy? This file states the
solution for `n = 12`: a twisted product of a regular hexagon and a square, which lies on a torus, is
the best configuration. It is unique up to orthogonal transformations and relabelling of the points,
and its energy `34.4236445004…` is the minimum of an explicit rational function of one variable
(`minimal_energy_12_points`).

The definitions and the statement are the same as in `Showcase.lean`. The proof uses the theorem
`HE.harmonic12` of the library, which says the same in terms of coordinates and orthogonal matrices;
`HE.Euclidean` translates it into the language of Euclidean space.
-/

noncomputable section

namespace HarmonicEnergy12

/-! ## Configurations and their energy -/

/-- Four-dimensional Euclidean space. -/
abbrev Point := EuclideanSpace ℝ (Fin 4)

/-- Twelve distinct points on the unit sphere `S³` of `ℝ⁴`. The points have the labels `0, …, 11`,
and `Y i` is the point with the label `i`. -/
def IsConfiguration (Y : Fin 12 → Point) : Prop :=
  (∀ i, ‖Y i‖ = 1) ∧ Function.Injective Y

/-- The harmonic energy: the sum of `1 / |x - y|²` over all pairs of points. -/
def energy (Y : Fin 12 → Point) : ℝ :=
  ∑ i, ∑ j with i < j, 1 / ‖Y i - Y j‖ ^ 2

/-- The points of `Y` arise from those of `Z` by an orthogonal transformation and a permutation of
the labels. Here `Point ≃ₗᵢ[ℝ] Point` is the type of the linear isometries of `ℝ⁴` onto itself, that
is, of the orthogonal transformations, and `Equiv.Perm (Fin 12)` is the type of the permutations
of the labels `0, …, 11`. -/
def Congruent (Y Z : Fin 12 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 12)), ∀ i, Y i = U (Z (σ i))

/-- `Z` is a configuration with the least possible energy, and the configurations with the same
energy are exactly its congruent copies. -/
def IsUniqueMinimizer (Z : Fin 12 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    energy Z ≤ energy Y ∧ (energy Y = energy Z ↔ Congruent Y Z)

/-! ## A hexagon and a square, twisted -/

/-- Twelve points on a torus. With `ℝ⁴ = ℂ²` the point with the label `j` is
`(√p exp (π i j / 3), √(1 - p) exp (π i j / 2))`: the first component runs through the vertices of a
regular hexagon, the second one through the vertices of a square. The number `p` between `0` and `1`
fixes the torus. Here `!₂[x, y, z, w]` is the Euclidean vector with coordinates `(x, y, z, w)`. -/
def X (p : ℝ) (j : Fin 12) : Point :=
  !₂[√p * Real.cos (Real.pi * j / 3), √p * Real.sin (Real.pi * j / 3),
    √(1 - p) * Real.cos (Real.pi * j / 2), √(1 - p) * Real.sin (Real.pi * j / 2)]

/-- The energy of the configuration `X p` as a function of `p`. -/
def G (p : ℝ) : ℝ :=
  24 / (2 - p) + 12 / (4 - p) + 6 / (1 + p) + 4 / p + 3 / (2 * (1 - p))

/-- The function `G` has its least value on the interval `(0, 1)` at `p`, and only there. -/
def IsMinimumPoint (p : ℝ) : Prop :=
  (0 < p ∧ p < 1) ∧ ∀ q, 0 < q → q < 1 → q ≠ p → G p < G q

/-! ## The main theorem -/

/-- **The minimal harmonic energy of 12 points on `S³`.** The function `G` has exactly one minimum point
`p` on the interval `(0, 1)`. For this number `p` the configuration `X p` has the following properties.

* No 12 distinct points of the sphere have a smaller energy than `X p`, and a configuration `Y` has
  the same energy exactly when it arises from `X p` by an orthogonal transformation and a relabelling
  of the points.
* The energy of `X p` is `G p`.
* The numbers are `p = 0.5096860969…` and `G p = 34.4236445004…`. -/
theorem minimal_energy_12_points :
    ∃ p, IsMinimumPoint p ∧
      IsUniqueMinimizer (X p) ∧
      energy (X p) = G p ∧
      (0.5096860969 < p ∧ p < 0.5096860970) ∧
      34.4236445004 < energy (X p) ∧ energy (X p) < 34.4236445005 := by
  obtain ⟨p, h0, h1, minimum, unique, value, p1, p2, e1, e2⟩ := HE.harmonic12
  -- the coordinates of the points
  have coordinates : ∀ i k, X p i k = HE.X12 p i k := fun i k => by
    fin_cases k <;> rfl
  have value' : energy (X p) = G p :=
    ((HE.euclideanEnergy_eq (X p)).trans
      (congrArg HE.energy (funext fun i => funext fun k => coordinates i k))).trans value
  refine ⟨p, ⟨⟨h0, h1⟩, minimum⟩, HE.euclidean unique coordinates, value', ⟨p1, p2⟩, ?_, ?_⟩ <;>
    rw [value']
  · exact e1
  · exact e2

end HarmonicEnergy12

/-- info: 'HarmonicEnergy12.minimal_energy_12_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HarmonicEnergy12.minimal_energy_12_points
