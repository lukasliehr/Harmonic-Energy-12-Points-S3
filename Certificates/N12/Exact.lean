module

public import N12.Data
public import HE.Orbit
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Algebra.GroupWithZero

/-!
# Twelve points: the number `p` and exact facts about the configuration `C_p`

`exists_p`: the derivative of `G12` has a zero `p` in a very short interval, and `p` is the only minimum point of `G12`.
The coordinates of `X12 p` are `√p / 2`, `√(3 p) / 2` or `√(1 - p) / 2` times the integers of the table `z12`.
-/

@[expose] public section

namespace HE

open Finset HE.Frame HE.Form Matrix

/-! ## The number `p` -/

/-- The derivative of `G12`. -/
noncomputable def dG12 (p : ℝ) : ℝ :=
  24 / (2 - p) ^ 2 + 12 / (4 - p) ^ 2 - 6 / (1 + p) ^ 2 - 4 / p ^ 2 + 3 / (2 * (1 - p) ^ 2)

/-- The middle of the interval for `p`, and the interval. -/
def p0 : ℚ := vs12.getD 4 0 * 2
def pl : ℚ := p0 - 1 / 2 ^ 40
def ph : ℚ := p0 + 1 / 2 ^ 40

theorem exists_p : ∃ p : ℝ, (pl : ℝ) < p ∧ p < ph ∧ dG12 p = 0 := by
  have h1 : ((pl : ℚ) : ℝ) ≤ ph := by exact_mod_cast (by decide +kernel : pl ≤ ph)
  have b1 : ((1 / 2 : ℚ) : ℝ) < pl := by exact_mod_cast (by decide +kernel : 1 / 2 < pl)
  have b2 : ((ph : ℚ) : ℝ) < ((3 / 5 : ℚ) : ℝ) := by exact_mod_cast (by decide +kernel : ph < 3 / 5)
  push_cast at b1 b2
  have hc : ContinuousOn dG12 (Set.Icc (pl : ℝ) ph) := by
    unfold dG12
    have q : ∀ x ∈ Set.Icc ((pl : ℚ) : ℝ) ph, (2 - x) ^ 2 ≠ 0 ∧ (4 - x) ^ 2 ≠ 0 ∧ (1 + x) ^ 2 ≠ 0 ∧ x ^ 2 ≠ 0 ∧ 2 * (1 - x) ^ 2 ≠ 0 := by
      intro x hx
      obtain ⟨x1, x2⟩ := hx
      have y1 : 0 < 2 - x := by linarith
      have y2 : 0 < 4 - x := by linarith
      have y3 : 0 < 1 + x := by linarith
      have y4 : 0 < x := by linarith
      have y5 : 0 < 1 - x := by linarith
      exact ⟨by positivity, by positivity, by positivity, by positivity, by positivity⟩
    refine ContinuousOn.add (ContinuousOn.sub (ContinuousOn.sub (ContinuousOn.add ?_ ?_) ?_) ?_) ?_
    · exact ContinuousOn.div continuousOn_const (by fun_prop) fun x hx => (q x hx).1
    · exact ContinuousOn.div continuousOn_const (by fun_prop) fun x hx => (q x hx).2.1
    · exact ContinuousOn.div continuousOn_const (by fun_prop) fun x hx => (q x hx).2.2.1
    · exact ContinuousOn.div continuousOn_const (by fun_prop) fun x hx => (q x hx).2.2.2.1
    · exact ContinuousOn.div continuousOn_const (by fun_prop) fun x hx => (q x hx).2.2.2.2
  have s1 : dG12 pl < 0 := by
    have h : 24 / (2 - pl) ^ 2 + 12 / (4 - pl) ^ 2 - 6 / (1 + pl) ^ 2 - 4 / pl ^ 2 + 3 / (2 * (1 - pl) ^ 2) < 0 := by decide +kernel
    unfold dG12
    exact_mod_cast h
  have s2 : 0 < dG12 ph := by
    have h : 0 < 24 / (2 - ph) ^ 2 + 12 / (4 - ph) ^ 2 - 6 / (1 + ph) ^ 2 - 4 / ph ^ 2 + 3 / (2 * (1 - ph) ^ 2) := by decide +kernel
    unfold dG12
    exact_mod_cast h
  obtain ⟨p, hp, hp0⟩ := intermediate_value_Ioo h1 hc ⟨s1, s2⟩
  exact ⟨p, hp.1, hp.2, hp0⟩

/-- The tangent of `1 / x`. -/
theorem tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x ≠ y) : 1 / y - (x - y) / y ^ 2 < 1 / x := by
  have e : 1 / x - (1 / y - (x - y) / y ^ 2) = (x - y) ^ 2 / (x * y ^ 2) := by
    field_simp
    ring
  have : 0 < (x - y) ^ 2 / (x * y ^ 2) := div_pos (sq_pos_of_ne_zero (sub_ne_zero.2 h)) (by positivity)
  linarith

theorem G12_lt {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (h : dG12 p = 0) (hq0 : 0 < q) (hq1 : q < 1) (hne : q ≠ p) : G12 p < G12 q := by
  have t1 := tangent (x := 2 - q) (y := 2 - p) (by linarith) (by linarith) (fun e => hne (by linarith))
  have t2 := tangent (x := 4 - q) (y := 4 - p) (by linarith) (by linarith) (fun e => hne (by linarith))
  have t3 := tangent (x := 1 + q) (y := 1 + p) (by linarith) (by linarith) (fun e => hne (by linarith))
  have t4 := tangent hq0 hp0 hne
  have t5 := tangent (x := 1 - q) (y := 1 - p) (by linarith) (by linarith) (fun e => hne (by linarith))
  have e1 : ∀ r : ℝ, G12 r = 24 * (1 / (2 - r)) + 12 * (1 / (4 - r)) + 6 * (1 / (1 + r)) + 4 * (1 / r) + 3 / 2 * (1 / (1 - r)) := by
    intro r
    unfold G12
    have : 3 / (2 * (1 - r)) = 3 / 2 * (1 / (1 - r)) := by rw [mul_one_div, div_div]
    rw [this]
    ring
  have e2 : dG12 p = 24 * (1 / (2 - p) ^ 2) + 12 * (1 / (4 - p) ^ 2) - 6 * (1 / (1 + p) ^ 2) - 4 * (1 / p ^ 2)
      + 3 / 2 * (1 / (1 - p) ^ 2) := by
    unfold dG12
    have : 3 / (2 * (1 - p) ^ 2) = 3 / 2 * (1 / (1 - p) ^ 2) := by rw [mul_one_div, div_div]
    rw [this]
    ring
  rw [h] at e2
  rw [e1, e1]
  have d1 : (2 - q - (2 - p)) / (2 - p) ^ 2 = (p - q) * (1 / (2 - p) ^ 2) := by ring
  have d2 : (4 - q - (4 - p)) / (4 - p) ^ 2 = (p - q) * (1 / (4 - p) ^ 2) := by ring
  have d3 : (1 + q - (1 + p)) / (1 + p) ^ 2 = -((p - q) * (1 / (1 + p) ^ 2)) := by ring
  have d4 : (q - p) / p ^ 2 = -((p - q) * (1 / p ^ 2)) := by ring
  have d5 : (1 - q - (1 - p)) / (1 - p) ^ 2 = (p - q) * (1 / (1 - p) ^ 2) := by ring
  rw [d1] at t1
  rw [d2] at t2
  rw [d3] at t3
  rw [d4] at t4
  rw [d5] at t5
  have e3 : 0 = (p - q) * (24 * (1 / (2 - p) ^ 2) + 12 * (1 / (4 - p) ^ 2) - 6 * (1 / (1 + p) ^ 2) - 4 * (1 / p ^ 2)
      + 3 / 2 * (1 / (1 - p) ^ 2)) := by rw [← e2, mul_zero]
  linarith

theorem G12_lower {p : ℝ} (h1 : (pl : ℝ) < p) (h2 : p < ph) : 34.4236445004 < G12 p := by
  have b1 : ((1 / 2 : ℚ) : ℝ) < pl := by exact_mod_cast (by decide +kernel : 1 / 2 < pl)
  have b2 : ((ph : ℚ) : ℝ) < ((3 / 5 : ℚ) : ℝ) := by exact_mod_cast (by decide +kernel : ph < 3 / 5)
  push_cast at b1 b2
  have h : (34.4236445004 : ℚ) < 24 / (2 - pl) + 12 / (4 - pl) + 6 / (1 + ph) + 4 / ph + 3 / (2 * (1 - pl)) := by decide +kernel
  have h' : (34.4236445004 : ℝ) < 24 / (2 - pl) + 12 / (4 - pl) + 6 / (1 + ph) + 4 / ph + 3 / (2 * (1 - pl)) := by
    have := (Rat.cast_lt (K := ℝ)).2 h
    push_cast at this
    exact this
  refine h'.trans_le ?_
  unfold G12
  refine add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) ?_ <;>
    exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)

theorem G12_upper {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (h : dG12 p = 0) : G12 p < 34.4236445005 := by
  have h1 : 24 / (2 - p0) + 12 / (4 - p0) + 6 / (1 + p0) + 4 / p0 + 3 / (2 * (1 - p0)) < (34.4236445005 : ℚ) := by decide +kernel
  have h1' : G12 p0 < 34.4236445005 := by
    have := (Rat.cast_lt (K := ℝ)).2 h1
    push_cast at this
    exact this
  by_cases e : (p0 : ℝ) = p
  · rw [← e]; exact h1'
  · refine lt_trans (G12_lt hp0 hp1 h ?_ ?_ e) h1'
    · exact_mod_cast (by decide +kernel : 0 < p0)
    · exact_mod_cast (by decide +kernel : p0 < 1)

/-! ## The table of the coordinates -/

/-- `2 cos (π n / 3)` -/
def zc : ℕ → ℤ
  | 0 => 2 | 1 => 1 | 2 => -1 | n + 3 => -zc n
/-- `(2 / √3) sin (π n / 3)` -/
def zs : ℕ → ℤ
  | 0 => 0 | 1 => 1 | 2 => 1 | n + 3 => -zs n
/-- `2 cos (π n / 2)` -/
def wc : ℕ → ℤ
  | 0 => 2 | 1 => 0 | n + 2 => -wc n
/-- `2 sin (π n / 2)` -/
def ws : ℕ → ℤ
  | 0 => 0 | 1 => 2 | n + 2 => -ws n

theorem zc_eq : ∀ n : ℕ, Real.cos (Real.pi * n / 3) = zc n / 2
  | 0 => by simp [zc]
  | 1 => by simp [zc, Real.cos_pi_div_three]
  | 2 => by
    rw [show Real.pi * (2 : ℕ) / 3 = Real.pi - Real.pi / 3 by push_cast; ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    simp [zc]
    norm_num
  | n + 3 => by
    rw [show Real.pi * ((n + 3 : ℕ) : ℝ) / 3 = Real.pi * n / 3 + Real.pi by push_cast; ring, Real.cos_add_pi, zc_eq n]
    simp only [zc]
    push_cast
    ring

theorem zs_eq : ∀ n : ℕ, Real.sin (Real.pi * n / 3) = √3 * zs n / 2
  | 0 => by simp [zs]
  | 1 => by simp [zs, Real.sin_pi_div_three]
  | 2 => by
    rw [show Real.pi * (2 : ℕ) / 3 = Real.pi - Real.pi / 3 by push_cast; ring, Real.sin_pi_sub, Real.sin_pi_div_three]
    simp [zs]
  | n + 3 => by
    rw [show Real.pi * ((n + 3 : ℕ) : ℝ) / 3 = Real.pi * n / 3 + Real.pi by push_cast; ring, Real.sin_add_pi, zs_eq n]
    simp only [zs]
    push_cast
    ring

theorem wc_eq : ∀ n : ℕ, Real.cos (Real.pi * n / 2) = wc n / 2
  | 0 => by simp [wc]
  | 1 => by simp [wc]
  | n + 2 => by
    rw [show Real.pi * ((n + 2 : ℕ) : ℝ) / 2 = Real.pi * n / 2 + Real.pi by push_cast; ring, Real.cos_add_pi, wc_eq n]
    simp only [wc]
    push_cast
    ring

theorem ws_eq : ∀ n : ℕ, Real.sin (Real.pi * n / 2) = ws n / 2
  | 0 => by simp [ws]
  | 1 => by simp [ws]
  | n + 2 => by
    rw [show Real.pi * ((n + 2 : ℕ) : ℝ) / 2 = Real.pi * n / 2 + Real.pi by push_cast; ring, Real.sin_add_pi, ws_eq n]
    simp only [ws]
    push_cast
    ring

/-- The integers of the coordinates. -/
def z12 (j k : ℕ) : ℤ := match k with | 0 => zc j | 1 => zs j | 2 => wc j | _ => ws j

/-- The squares of the factors, times `4`. -/
noncomputable def u12 (p : ℝ) : Fin 4 → ℝ := ![p, 3 * p, 1 - p, 1 - p]

theorem X12_eq {p : ℝ} (hp : 0 ≤ p) (j : Fin 12) (k : Fin 4) : X12 p j k = √(u12 p k) / 2 * z12 j k := by
  fin_cases k
  · change √p * Real.cos (Real.pi * j / 3) = √p / 2 * zc j
    rw [zc_eq]; ring
  · change √p * Real.sin (Real.pi * j / 3) = √(3 * p) / 2 * zs j
    rw [zs_eq, Real.sqrt_mul (by norm_num)]; ring
  · change √(1 - p) * Real.cos (Real.pi * j / 2) = √(1 - p) / 2 * wc j
    rw [wc_eq]; ring
  · change √(1 - p) * Real.sin (Real.pi * j / 2) = √(1 - p) / 2 * ws j
    rw [ws_eq]; ring

/-! ## Integer identities -/

/-- Four times the inner products of the two planes, by colours. -/
def cA : List ℤ := [-2, -4, 4, -2, 2]
def cB : List ℤ := [-4, 0, -4, 4, 0]
/-- The numbers of neighbours. -/
def n12 : List ℤ := [2, 2, 1, 2, 4]

/-- `λ` of a colour and a coordinate, times `4`. -/
def cL (c k : ℕ) : ℤ := if k < 2 then nth cA c else nth cB c

def sumC (i a : ℕ) (f : ℕ → ℤ) : ℤ := sumBelow (fun j => if i ≠ j ∧ modelCol P12 i j = a then f j else 0) 12

theorem gram12_ok : allBelow (fun i => allBelow (fun j =>
    decide (zc i * zc j + 3 * (zs i * zs j) = if i = j then 4 else nth cA (modelCol P12 i j)) &&
    decide (wc i * wc j + ws i * ws j = if i = j then 4 else nth cB (modelCol P12 i j)) && decide (modelCol P12 i j < 5)) 12) 12 = true := by
  decide +kernel

theorem class12_ok : allBelow (fun i => allBelow (fun a => decide (sumC i a (fun _ => 1) = nth n12 a) && allBelow (fun k =>
    decide (4 * sumC i a (fun j => z12 j k) = nth n12 a * cL a k * z12 i k)) 4) 5) 12 = true := by decide +kernel

theorem dual12_ok : allBelow (fun k => allBelow (fun l => decide (sumBelow (fun j => z12 j k * z12 j l) 12
    = if k = l then (if k = 1 then 8 else 24) else 0)) 4) 4 = true := by decide +kernel

end HE
