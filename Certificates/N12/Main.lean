module

public import N12.Endgame
public import N12.Bound

/-!
# Twelve points: the theorem
-/

@[expose] public section

namespace HE

/-- **The minimal harmonic energy of twelve points on the three-sphere.** -/
theorem harmonic12 : Harmonic12 := harmonic12_of (B := FP.N12.B) (by decide +kernel) FP.N12.penaltyBound

end HE
