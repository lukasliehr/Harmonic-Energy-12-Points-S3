module

public import N12.Exact
public import N12.Colours

/-!
# Twelve points: the theorem from the four-point bound

`harmonic12_of`: the lower bound `B + (1/8) ∑_{i<j} ∏_v (t_ij - v)² ≤ E` with `34.423644500473097 ≤ B + ω / 8` implies `Harmonic12`.
-/

@[expose] public section

namespace HE

open Finset HE.Frame HE.Form Matrix

/-- The value of the inner product of a colour. -/
noncomputable def T12 (p : ℝ) (c : ℕ) : ℝ := (p * (nth cA c : ℤ) + (1 - p) * (nth cB c : ℤ)) / 4

theorem range12 : ((1 / 2 : ℚ) : ℝ) < pl ∧ ((ph : ℚ) : ℝ) < ((3 / 5 : ℚ) : ℝ) :=
  ⟨by exact_mod_cast (by decide +kernel : 1 / 2 < pl), by exact_mod_cast (by decide +kernel : ph < 3 / 5)⟩

theorem u12_nonneg {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (k : Fin 4) : 0 < u12 p k := by
  fin_cases k <;> simp [u12] <;> linarith

theorem col12 (i j : Fin 12) : modelCol P12 i j < 5 := by
  have h1 := allBelow_of gram12_ok i.2
  have h2 := allBelow_of h1 j.2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  exact h2.2

theorem gram12 {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (i j : Fin 12) :
    ∑ k, X12 p i k * X12 p j k = if i = j then 1 else T12 p (modelCol P12 i j) := by
  have g1 := allBelow_of gram12_ok i.2
  have g2 := allBelow_of g1 j.2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at g2
  obtain ⟨⟨a1, a2⟩, -⟩ := g2
  have a1' : (zc i : ℝ) * zc j + 3 * (zs i * zs j) = ((if (i : ℕ) = j then 4 else nth cA (modelCol P12 i j) : ℤ) : ℝ) := by
    exact_mod_cast a1
  have a2' : (wc i : ℝ) * wc j + ws i * ws j = ((if (i : ℕ) = j then 4 else nth cB (modelCol P12 i j) : ℤ) : ℝ) := by
    exact_mod_cast a2
  have sq' : ∀ k, √(u12 p k) * √(u12 p k) = u12 p k := fun k => Real.mul_self_sqrt (u12_nonneg h0 h1 k).le
  have e : ∑ k, X12 p i k * X12 p j k
      = (p * (zc i * zc j + 3 * (zs i * zs j)) + (1 - p) * (wc i * wc j + ws i * ws j)) / 4 := by
    simp only [X12_eq h0.le]
    have e1 : ∀ k : Fin 4, √(u12 p k) / 2 * (z12 i k : ℝ) * (√(u12 p k) / 2 * z12 j k) = u12 p k / 4 * (z12 i k * z12 j k) := fun k => by
      linear_combination (z12 i k : ℝ) * z12 j k / 4 * sq' k
    simp only [e1]
    rw [Fin.sum_univ_four]
    simp only [u12, z12, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.val_zero, Fin.val_one, Fin.val_two]
    change p / 4 * ((zc i : ℝ) * zc j) + 3 * p / 4 * (zs i * zs j) + (1 - p) / 4 * (wc i * wc j) + (1 - p) / 4 * (ws i * ws j) = _
    ring
  rw [e, a1', a2']
  by_cases h : i = j
  · rw [if_pos h, if_pos (congrArg Fin.val h), if_pos (congrArg Fin.val h)]
    push_cast
    ring
  · have h' : (i : ℕ) ≠ j := fun e => h (Fin.ext e)
    rw [if_neg h, if_neg h', if_neg h']
    rfl

theorem T12_lt {p : ℝ} (h0 : 0 < p) (h1 : p < 1) {c : ℕ} (hc : c < 5) : T12 p c < 1 := by
  unfold T12
  interval_cases c <;> simp [cA, cB, nth] <;> linarith

theorem T12_near {p : ℝ} (h1 : (pl : ℝ) < p) (h2 : p < ph) {c : ℕ} (hc : c < 5) : |T12 p c - (vs12.getD c 0 : ℚ)| ≤ num12.η := by
  have h : allBelow (fun c => decide (|((nth cA c : ℚ) - nth cB c) / 4 * pl - (vs12.getD c 0 - (nth cB c : ℚ) / 4)| ≤ num12.η ∧
      |((nth cA c : ℚ) - nth cB c) / 4 * ph - (vs12.getD c 0 - (nth cB c : ℚ) / 4)| ≤ num12.η)) 5 = true := by decide +kernel
  have h3 := allBelow_of h hc
  simp only [decide_eq_true_eq] at h3
  obtain ⟨a1, a2⟩ := h3
  have a1' := (Rat.cast_le (K := ℝ)).2 a1
  have a2' := (Rat.cast_le (K := ℝ)).2 a2
  push_cast at a1' a2'
  have := close_between h1.le h2.le a1' a2'
  have e : T12 p c - (vs12.getD c 0 : ℚ)
      = (((nth cA c : ℤ) : ℝ) - ((nth cB c : ℤ) : ℝ)) / 4 * p - ((vs12.getD c 0 : ℚ) - ((nth cB c : ℤ) : ℝ) / 4) := by
    unfold T12
    ring
  rw [e]
  exact this

theorem sumC_eq (i : Fin 12) (a : ℕ) (f : ℕ → ℤ) :
    ((sumC i a f : ℤ) : ℝ) = ∑ j : Fin 12 with i ≠ j ∧ modelCol P12 i j = a, ((f j : ℤ) : ℝ) := by
  unfold sumC
  rw [sumBelow_eq, sum_filter]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i ≠ j ∧ modelCol P12 i j = a
  · rw [if_pos h, if_pos ⟨fun e => h.1 (Fin.ext e), h.2⟩]
  · rw [if_neg h, if_neg fun e => h ⟨fun e' => e.1 (congrArg Fin.val e'), e.2⟩, Int.cast_zero]

theorem class12 {p : ℝ} (h0 : 0 < p) (i : Fin 12) (k : Fin 4) (a : Fin 5) :
    ∑ j : Fin 12 with i ≠ j ∧ modelCol P12 i j = a, X12 p j k = ((nth n12 a : ℤ) : ℚ) * ((cL a k : ℤ) / 4 : ℝ) * X12 p i k := by
  have g1 := allBelow_of class12_ok i.2
  have g2 := allBelow_of g1 a.2
  simp only [Bool.and_eq_true] at g2
  have g3 : 4 * sumC i a (fun j => z12 j k) = nth n12 a * cL a k * z12 i k := of_decide_eq_true (allBelow_of g2.2 k.2)
  have g4 : 4 * ((sumC i a (fun j => z12 j k) : ℤ) : ℝ) = (nth n12 a : ℤ) * (cL a k : ℤ) * (z12 i k : ℤ) := by exact_mod_cast g3
  rw [sumC_eq] at g4
  simp only [X12_eq h0.le]
  rw [← mul_sum]
  push_cast
  linear_combination √(u12 p k) / 8 * g4

theorem count12 (i : Fin 12) (a : Fin 5) :
    ((univ.filter fun j : Fin 12 => i ≠ j ∧ modelCol P12 i j = a).card : ℚ) = ((nth n12 a : ℤ) : ℚ) := by
  have g1 := allBelow_of class12_ok i.2
  have g2 := allBelow_of g1 a.2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at g2
  have g4 : ((sumC i a (fun _ => 1) : ℤ) : ℝ) = ((nth n12 a : ℤ) : ℝ) := by rw [g2.1]
  rw [sumC_eq] at g4
  simp only [Int.cast_one, sum_const, nsmul_eq_mul, mul_one] at g4
  exact_mod_cast g4

/-- The criticality is the equation for `p`. -/
theorem balance12 {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (h : dG12 p = 0) (k : Fin 4) :
    ∑ a : Fin 5, (((nth n12 a : ℤ) : ℚ) : ℝ) * (gO (T12 p a) * ((cL a k : ℤ) / 4 - T12 p a)) = 0 := by
  have key : 2 * (1 / (4 - p) ^ 2) - 1 / (1 + p) ^ 2 + 1 / 4 * (1 / (1 - p) ^ 2) - 2 / 3 * (1 / p ^ 2) + 4 * (1 / (2 - p) ^ 2) = 0 := by
    have : 2 * (1 / (4 - p) ^ 2) - 1 / (1 + p) ^ 2 + 1 / 4 * (1 / (1 - p) ^ 2) - 2 / 3 * (1 / p ^ 2) + 4 * (1 / (2 - p) ^ 2) = dG12 p / 6 := by
      unfold dG12
      have a1 : (2 - p) ≠ 0 := by linarith
      have a2 : (4 - p) ≠ 0 := by linarith
      have a3 : (1 + p) ≠ 0 := by linarith
      have a5 : (1 - p) ≠ 0 := by linarith
      field_simp
      try ring
    rw [this, h, zero_div]
  have g0 : gO (T12 p 0) = 2 * (1 / (4 - p) ^ 2) := by
    have a2 : (4 - p) ≠ 0 := by linarith
    unfold gO T12
    simp only [cA, cB, nth]
    push_cast
    rw [show 1 - (p * -2 + (1 - p) * -4) / 4 = (4 - p) / 2 by ring]
    field_simp
    try norm_num
  have g1 : gO (T12 p 1) = 1 / 2 * (1 / (1 + p) ^ 2) := by
    unfold gO T12
    simp only [cA, cB, nth]
    push_cast
    rw [show 1 - (p * -4 + (1 - p) * 0) / 4 = 1 + p by ring]
    field_simp
  have g2 : gO (T12 p 2) = 1 / 8 * (1 / (1 - p) ^ 2) := by
    unfold gO T12
    simp only [cA, cB, nth]
    push_cast
    rw [show 1 - (p * 4 + (1 - p) * -4) / 4 = 2 * (1 - p) by ring]
    have a5 : (1 - p) ≠ 0 := by linarith
    field_simp
    try norm_num
  have g3 : gO (T12 p 3) = 2 / 9 * (1 / p ^ 2) := by
    unfold gO T12
    simp only [cA, cB, nth]
    push_cast
    rw [show 1 - (p * -2 + (1 - p) * 4) / 4 = 3 * p / 2 by ring]
    field_simp
    try norm_num
  have g4 : gO (T12 p 4) = 2 * (1 / (2 - p) ^ 2) := by
    have a1 : (2 - p) ≠ 0 := by linarith
    unfold gO T12
    simp only [cA, cB, nth]
    push_cast
    rw [show 1 - (p * 2 + (1 - p) * 0) / 4 = (2 - p) / 2 by ring]
    field_simp
    try norm_num
  rw [Fin.sum_univ_five]
  change (((nth n12 0 : ℤ) : ℚ) : ℝ) * (gO (T12 p 0) * ((cL 0 k : ℤ) / 4 - T12 p 0))
    + (((nth n12 1 : ℤ) : ℚ) : ℝ) * (gO (T12 p 1) * ((cL 1 k : ℤ) / 4 - T12 p 1))
    + (((nth n12 2 : ℤ) : ℚ) : ℝ) * (gO (T12 p 2) * ((cL 2 k : ℤ) / 4 - T12 p 2))
    + (((nth n12 3 : ℤ) : ℚ) : ℝ) * (gO (T12 p 3) * ((cL 3 k : ℤ) / 4 - T12 p 3))
    + (((nth n12 4 : ℤ) : ℚ) : ℝ) * (gO (T12 p 4) * ((cL 4 k : ℤ) / 4 - T12 p 4)) = 0
  rw [g0, g1, g2, g3, g4]
  by_cases hk : (k : ℕ) < 2
  · simp only [T12, cL, if_pos hk, cA, cB, n12, nth]
    push_cast
    linear_combination (1 - p) * key
  · simp only [T12, cL, if_neg hk, cA, cB, n12, nth]
    push_cast
    linear_combination (-p) * key

theorem energy12 {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (hX : OnSphere (X12 p)) : energy (X12 p) = G12 p := by
  have h := energy_orbit (m := 5) (c := fun i j : Fin 12 => modelCol P12 i j) (fun i j _ => col12 i j)
    (n := fun a => ((nth n12 a : ℤ) : ℚ)) (T := T12 p) hX (fun i j hij => by rw [gram12 h0 h1, if_neg hij]) count12
  rw [Fin.sum_univ_five] at h
  change 2 * energy (X12 p) = ((12 : ℕ) : ℝ) * ((((nth n12 0 : ℤ) : ℚ) : ℝ) * (1 / (2 * (1 - T12 p 0)))
    + (((nth n12 1 : ℤ) : ℚ) : ℝ) * (1 / (2 * (1 - T12 p 1))) + (((nth n12 2 : ℤ) : ℚ) : ℝ) * (1 / (2 * (1 - T12 p 2)))
    + (((nth n12 3 : ℤ) : ℚ) : ℝ) * (1 / (2 * (1 - T12 p 3))) + (((nth n12 4 : ℤ) : ℚ) : ℝ) * (1 / (2 * (1 - T12 p 4)))) at h
  have a1 : (2 - p) ≠ 0 := by linarith
  have a2 : (4 - p) ≠ 0 := by linarith
  have a3 : (1 + p) ≠ 0 := by linarith
  have a5 : (1 - p) ≠ 0 := by linarith
  have w0 : 1 / (2 * (1 - T12 p 0)) = 1 / (4 - p) := by
    unfold T12; simp only [cA, cB, nth]; push_cast; congr 1; ring
  have w1 : 1 / (2 * (1 - T12 p 1)) = 1 / (2 * (1 + p)) := by
    unfold T12; simp only [cA, cB, nth]; push_cast; congr 1; ring
  have w2 : 1 / (2 * (1 - T12 p 2)) = 1 / (4 * (1 - p)) := by
    unfold T12; simp only [cA, cB, nth]; push_cast; congr 1; ring
  have w3 : 1 / (2 * (1 - T12 p 3)) = 1 / (3 * p) := by
    unfold T12; simp only [cA, cB, nth]; push_cast; congr 1; ring
  have w4 : 1 / (2 * (1 - T12 p 4)) = 1 / (2 - p) := by
    unfold T12; simp only [cA, cB, nth]; push_cast; congr 1; ring
  rw [w0, w1, w2, w3, w4] at h
  simp only [n12, nth] at h
  push_cast at h
  have h' : energy (X12 p) = 6 * (2 * (1 / (4 - p)) + 2 * (1 / (2 * (1 + p))) + 1 * (1 / (4 * (1 - p))) + 2 * (1 / (3 * p))
      + 4 * (1 / (2 - p))) := by linarith
  rw [h']
  unfold G12
  field_simp
  ring

theorem colours12 : ∀ a, a = 3 ∨ a = 4 → ∀ c12 < P12.V.length, ∃ l, checkAll P12 a c12 l = true := by
  intro a ha c12 h
  have h' : c12 < 5 := h
  rcases ha with rfl | rfl <;> interval_cases c12
  · exact ⟨_, check12_3_0⟩
  · exact ⟨_, check12_3_1⟩
  · exact ⟨_, check12_3_2⟩
  · exact ⟨_, check12_3_3⟩
  · exact ⟨_, check12_3_4⟩
  · exact ⟨_, check12_4_0⟩
  · exact ⟨_, check12_4_1⟩
  · exact ⟨_, check12_4_2⟩
  · exact ⟨_, check12_4_3⟩
  · exact ⟨_, check12_4_4⟩

/-- `√(u k)` lies between these numbers. -/
def sl (k : ℕ) : ℚ := nth [803805876291780, 1392232617159787, 788382339645382, 788382339645382] k / 2 ^ 50
def sh (k : ℕ) : ℚ := nth [803805876293215, 1392232617162272, 788382339646845, 788382339646845] k / 2 ^ 50
/-- The bounds of `u k` and of `∑_j (x_jk)²`. -/
def ul (k : ℕ) : ℚ := if k = 0 then pl else if k = 1 then 3 * pl else 1 - ph
def uh (k : ℕ) : ℚ := if k = 0 then ph else if k = 1 then 3 * ph else 1 - pl
def ml (k : ℕ) : ℚ := if k < 2 then 6 * pl else 6 * (1 - ph)
def mh (k : ℕ) : ℚ := if k < 2 then 6 * ph else 6 * (1 - pl)
/-- `∑_j (x_jk)²` -/
noncomputable def M12 (p : ℝ) (k : Fin 4) : ℝ := if (k : ℕ) < 2 then 6 * p else 6 * (1 - p)

theorem sqrt12 {p : ℝ} (h1 : (pl : ℝ) < p) (h2 : p < ph) (k : Fin 4) :
    ((sl k : ℚ) : ℝ) ≤ √(u12 p k) ∧ √(u12 p k) ≤ ((sh k : ℚ) : ℝ) := by
  have h : allBelow (fun k => decide (0 ≤ sl k ∧ 0 ≤ sh k ∧ sl k ^ 2 ≤ ul k ∧ uh k ≤ sh k ^ 2)) 4 = true := by decide +kernel
  have h3 := allBelow_of h k.2
  simp only [decide_eq_true_eq] at h3
  obtain ⟨a1, a2, a3, a4⟩ := h3
  have b1 : ((ul k : ℚ) : ℝ) ≤ u12 p k := by
    fin_cases k <;> simp [ul, u12] <;> linarith
  have b2 : u12 p k ≤ ((uh k : ℚ) : ℝ) := by
    fin_cases k <;> simp [uh, u12] <;> linarith
  have a1' : (0 : ℝ) ≤ (sl k : ℚ) := by exact_mod_cast a1
  have a2' : (0 : ℝ) ≤ (sh k : ℚ) := by exact_mod_cast a2
  have a3' : ((sl k : ℚ) : ℝ) ^ 2 ≤ (ul k : ℚ) := by exact_mod_cast a3
  have a4' : ((uh k : ℚ) : ℝ) ≤ ((sh k : ℚ) : ℝ) ^ 2 := by exact_mod_cast a4
  exact ⟨Real.le_sqrt_of_sq_le (a3'.trans b1), Real.sqrt_le_iff.2 ⟨a2', b2.trans a4'⟩⟩

/-- `∑_j x_jk x_jl = 0` for `k ≠ l`, and `M_k` for `k = l`. -/
theorem dual12 {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (k l : Fin 4) :
    ∑ j : Fin 12, X12 p j k * X12 p j l = if k = l then M12 p k else 0 := by
  have g1 := allBelow_of dual12_ok k.2
  have g2 := allBelow_of g1 l.2
  simp only [decide_eq_true_eq] at g2
  have g3 := congrArg (Int.cast (R := ℝ)) g2
  rw [sumBelow_eq] at g3
  push_cast at g3
  have e : ∑ j : Fin 12, X12 p j k * X12 p j l = √(u12 p k) * √(u12 p l) / 4 * ∑ j : Fin 12, (z12 j k : ℝ) * z12 j l := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [X12_eq h0.le, X12_eq h0.le]
    ring
  rw [e, g3]
  by_cases h : k = l
  · subst h
    rw [if_pos rfl, if_pos rfl, Real.mul_self_sqrt (u12_nonneg h0 h1 k).le]
    fin_cases k <;> simp [u12, M12] <;> ring
  · rw [if_neg h, if_neg fun e => h (Fin.ext e), mul_zero]

theorem M12_pos {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (k : Fin 4) : 0 < M12 p k := by
  unfold M12
  split_ifs <;> linarith

noncomputable def mX12 (p : ℝ) : Matrix (Fin 12) (Fin 4) ℝ := X12 p
noncomputable def mXh12 (p : ℝ) : Matrix (Fin 12) (Fin 4) ℝ := fun i k => X12 p i k / M12 p k

theorem inv12 {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : (mXh12 p)ᵀ * mX12 p = 1 := by
  ext k l
  rw [mul_apply]
  have e : ∑ j, (mXh12 p)ᵀ k j * mX12 p j l = (if k = l then M12 p k else 0) / M12 p k := by
    rw [← dual12 h0 h1, sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [transpose_apply]
    unfold mXh12 mX12
    ring
  rw [e]
  by_cases hkl : k = l
  · rw [if_pos hkl, hkl, Matrix.one_apply_eq, div_self (M12_pos h0 h1 l).ne']
  · rw [if_neg hkl, Matrix.one_apply_ne hkl, zero_div]

theorem fac12 {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : mX12 p = mXh12 p * Matrix.diagonal (M12 p) := by
  ext i k
  rw [mul_diagonal]
  exact (div_mul_cancel₀ _ (M12_pos h0 h1 k).ne').symm

/-- The scaled coordinates. -/
theorem near12_ok : allBelow (fun k => allBelow (fun j => decide (
    |num12.σ / 2 * z12 j k * sl k - ent D12F.X j k| ≤ 1 ∧ |num12.σ / 2 * z12 j k * sh k - ent D12F.X j k| ≤ 1 ∧
    0 < ml k ∧ 0 ≤ sl k ∧
    |num12.σ / 2 * z12 j k * (sl k / mh k) - ent D12F.Xh j k| ≤ 1 ∧ |num12.σ / 2 * z12 j k * (sh k / ml k) - ent D12F.Xh j k| ≤ 1))
    12) 4 = true := by decide +kernel

theorem om12_ok : omOk D12F vs12 (fun a => (nth n12 a : ℤ)) num12.η (num12.σ ^ 2 * num12.βs / 2) num12.eO = true := by
  decide +kernel

theorem M12_near {p : ℝ} (h1 : (pl : ℝ) < p) (h2 : p < ph) (k : Fin 4) : ((ml k : ℚ) : ℝ) ≤ M12 p k ∧ M12 p k ≤ ((mh k : ℚ) : ℝ) := by
  unfold ml mh M12
  split_ifs
  · push_cast; constructor <;> linarith
  · push_cast; constructor <;> linarith

/-- **Twelve points**: the theorem from the lower bound with the penalty. -/
theorem harmonic12_of {B : ℚ} (hB : 34.4236445004731 ≤ B + 1 / 8 * om12) (h : PenaltyBound 12 B (1 / 8) vs12) : Harmonic12 := by
  obtain ⟨p, hl, hh, hd⟩ := exists_p
  obtain ⟨r1, r2⟩ := range12
  have h0 : 0 < p := by
    push_cast at r1
    linarith
  have h1 : p < 1 := by
    push_cast at r2
    linarith
  have hS : OnSphere (X12 p) := fun i => by
    have := gram12 h0 h1 i i
    rw [if_pos rfl] at this
    rw [← this]
    exact sum_congr rfl fun _ _ => sq _
  have hlt : ∀ {i j : Fin 12}, i ≠ j → ∑ k, X12 p i k * X12 p j k < 1 := fun {i j} hij => by
    rw [gram12 h0 h1, if_neg hij]
    exact T12_lt h0 h1 (col12 i j)
  have hinj : Function.Injective (X12 p) := fun i j e => by
    by_contra hij
    have g1 := hlt hij
    have g2 : ∑ k, X12 p i k * X12 p j k = 1 := by
      rw [← e, ← hS i]
      exact sum_congr rfl fun _ _ => (sq _).symm
    linarith
  have hE := energy12 h0 h1 hS
  have hp1 : ((0.5096860969 : ℚ) : ℝ) < pl ∧ ((ph : ℚ) : ℝ) < ((0.5096860970 : ℚ) : ℝ) :=
    ⟨by exact_mod_cast (by decide +kernel : 0.5096860969 < pl), by exact_mod_cast (by decide +kernel : ph < 0.5096860970)⟩
  refine ⟨p, h0, h1, fun q hq0 hq1 hne => G12_lt h0 h1 hd hq0 hq1 hne, ?_, hE, ?_, ?_, G12_lower hl hh, G12_upper h0 h1 hd⟩
  rotate_left
  · have := hp1.1
    push_cast at this
    exact this.trans hl
  · have := hp1.2
    push_cast at this
    exact hh.trans this
  refine unique_of (N := 12) (P := P12) (D := D12F) (Q := Q12) (rows := rows12) (cols := cols12) (γ := gam12) (cs := cells12)
    (a := 3) (a' := 4) (n := num12) rfl rfl (by norm_num) (by decide) rfl cells12_ok cheb12_ok (colours12 3 (Or.inl rfl))
    (colours12 4 (Or.inr rfl)) (by norm_num) form12_ok psd12_ok
    num12_ok (mX12 p) (mXh12 p) (Matrix.diagonal (M12 p))
    (OmO (fun i j => modelCol P12 i j) (fun a => (nth n12 a : ℤ)) (T12 p) 5) hS hinj ?_ ?_ ?_ (inv12 h0 h1) (fac12 h0 h1) ?_ ?_ ?_ ?_ h
  · intro i j hij
    change |∑ k, X12 p i k * X12 p j k - _| ≤ _
    rw [gram12 h0 h1, if_neg hij]
    exact T12_near hl hh (col12 i j)
  · intro i j hij
    change _ = 1 / (2 * (1 - ∑ k, X12 p i k * X12 p j k) ^ 2)
    rw [gram12 h0 h1, if_neg hij]
    unfold OmO
    rw [if_neg hij]
    rfl
  · exact OmO_mul (L := fun a k => (cL a k : ℤ) / 4) (fun i j _ => col12 i j) (fun i k a => class12 h0 i k a) (balance12 h0 h1 hd)
  · intro i k
    have g1 := allBelow_of near12_ok k.2
    have g2 := allBelow_of g1 i.2
    simp only [decide_eq_true_eq] at g2
    obtain ⟨a1, a2, -⟩ := g2
    have a1' := (Rat.cast_le (K := ℝ)).2 a1
    have a2' := (Rat.cast_le (K := ℝ)).2 a2
    push_cast at a1' a2'
    have := close_between (sqrt12 hl hh k).1 (sqrt12 hl hh k).2 a1' a2'
    have e : (num12.σ : ℝ) * mX12 p i k = num12.σ / 2 * z12 i k * √(u12 p k) := by
      unfold mX12
      rw [X12_eq h0.le]
      ring
    rw [e]
    exact this
  · intro i k
    have g1 := allBelow_of near12_ok k.2
    have g2 := allBelow_of g1 i.2
    simp only [decide_eq_true_eq] at g2
    obtain ⟨-, -, a0, a3, a1, a2⟩ := g2
    have a1' := (Rat.cast_le (K := ℝ)).2 a1
    have a2' := (Rat.cast_le (K := ℝ)).2 a2
    have a0' : (0 : ℝ) < (ml k : ℚ) := by exact_mod_cast a0
    have a3' : (0 : ℝ) ≤ (sl k : ℚ) := by exact_mod_cast a3
    push_cast at a1' a2'
    obtain ⟨m1, m2⟩ := M12_near hl hh k
    obtain ⟨s1, s2⟩ := sqrt12 hl hh k
    have := close_between (x := √(u12 p k) / M12 p k) (div_le_div₀ (Real.sqrt_nonneg _) s1 (M12_pos h0 h1 k) m2)
      (div_le_div₀ (a3'.trans (s1.trans s2)) s2 a0' m1) a1' a2'
    have e : (num12.σ : ℝ) * mXh12 p i k = num12.σ / 2 * z12 i k * (√(u12 p k) / M12 p k) := by
      unfold mXh12
      rw [X12_eq h0.le]
      ring
    rw [e]
    exact this
  · intro i j
    have := omOk_sound (P := P12) (T := T12 p) om12_ok (fun i j _ => col12 i j) (fun a ha => T12_near hl hh ha) i j
    push_cast at this
    exact this
  · change energy (X12 p) ≤ _
    rw [hE]
    have b0 : ((0 : ℚ) : ℝ) < p0 := by exact_mod_cast (by decide +kernel : 0 < p0)
    have b1 : ((p0 : ℚ) : ℝ) < ((1 : ℚ) : ℝ) := by exact_mod_cast (by decide +kernel : p0 < 1)
    rw [Rat.cast_zero] at b0
    rw [Rat.cast_one] at b1
    have g1 : G12 p ≤ G12 p0 := by
      by_cases e : (p0 : ℝ) = p
      · rw [e]
      · exact (G12_lt h0 h1 hd b0 b1 e).le
    have g2 : 24 / (2 - p0) + 12 / (4 - p0) + 6 / (1 + p0) + 4 / p0 + 3 / (2 * (1 - p0)) ≤ B + 1 / 8 * om12 :=
      le_trans (by decide +kernel) hB
    have g3 := (Rat.cast_le (K := ℝ)).2 g2
    push_cast at g3 ⊢
    exact g1.trans g3

end HE
