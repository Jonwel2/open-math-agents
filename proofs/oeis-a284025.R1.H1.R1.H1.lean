import OMAReductions.R_oeis_a284025_R1_H1_R1

/-!
The third axis cell of the Rule 782 triangle is dark from stage 26 on.

The cone t + |y| ≤ x + 15 behind the moving front repeats every eight stages (period), from
one comparison of stages 22 and 30 computed on whole grids stored as numbers. One induction
then carries the seven cells at the origin, drawn from fourteen codes closed under the update,
together with the dark axis: a dark cell stays dark between dark neighbours, and the newest
two come from the repeating cone.

Credit: the band and checkerboard invariants are @qu1r0ra
(https://github.com/lefttosolve2/open-math-agents/pull/39638) and @thehalvo
(https://github.com/lefttosolve2/open-math-agents/pull/136697), assembled for A284024
by the authors of reductions/oeis-a284024.R1.lean and retargeted to A284025 in the
previous proof of this step. The reflection lemmas are those of the reduction
reductions/oeis-a284025.R1.H1.R1.lean (@mrcoven94). Apache License 2.0.
-/

open OMA.S_oeis_a284025 OMA.R_oeis_a284025_R1_H1_R1

/-- One step of Rule 782 on a whole grid stored as one number, on every bit at once:
a cell is ON after the step iff it or a neighbour was ON, except when two or three neighbours were. -/
private def step (c a b n s : ℕ) : ℕ :=
  (c ||| a ||| b ||| n ||| s) ^^^ (a &&& b ||| n &&& s ||| (a ||| b) &&& (n ||| s)) ^^^ (a &&& b &&& n &&& s)

/-- Cell (x, y) of stage t is bit x + 256 y + 32896. -/
private def G : ℕ → ℕ
  | 0 => 2 ^ 32896
  | t + 1 => step (G t) (G t >>> 1) (G t <<< 1) (G t >>> 256) (G t <<< 256)

private theorem G_eq (t : ℕ) (x y : ℤ) (h : x.natAbs + y.natAbs + t < 100) :
    cell 782 t x y = (G t).testBit (x + 256 * y + 32896).toNat := by
  induction t generalizing x y with
  | zero =>
    simp only [cell, G, Nat.testBit_two_pow, decide_eq_decide]
    omega
  | succ t ih =>
    obtain ⟨m, hm⟩ : ∃ m : ℕ, x + 256 * y + 32896 = m + 256 := ⟨(x + 256 * y + 32640).toNat, by omega⟩
    simp only [cell, G, step]
    rw [ih _ _ (by omega), ih _ _ (by omega), ih _ _ (by omega), ih _ _ (by omega), ih _ _ (by omega),
      hm, show x + 1 + 256 * y + 32896 = (m + 257 : ℕ) by push_cast; omega,
      show x - 1 + 256 * y + 32896 = (m + 255 : ℕ) by push_cast; omega,
      show x + 256 * (y + 1) + 32896 = (m + 512 : ℕ) by push_cast; omega,
      show x + 256 * (y - 1) + 32896 = (m : ℕ) by omega,
      show ((m : ℤ) + 256).toNat = m + 256 by omega]
    simp only [Int.toNat_natCast, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight,
      Nat.testBit_shiftLeft, show 1 + (m + 256) = m + 257 by omega, show 256 + (m + 256) = m + 512 by omega,
      show m + 256 - 1 = m + 255 by omega, show m + 256 - 256 = m by omega,
      show m + 256 ≥ 1 by omega, show m + 256 ≥ 256 by omega, decide_true, Bool.true_and]
    generalize (G t).testBit (m + 256) = c, (G t).testBit (m + 257) = a, (G t).testBit (m + 255) = b,
      (G t).testBit (m + 512) = n, (G t).testBit m = s
    revert c a b n s
    decide

private theorem outside (t : ℕ) (x y : ℤ) (h : t < x + y.natAbs) : cell 782 t x y = false := by
  induction t generalizing x y with
  | zero => simp [cell]; omega
  | succ t ih =>
    simp only [cell]
    rw [ih _ _ (by omega), ih _ _ (by omega), ih _ _ (by omega), ih _ _ (by omega), ih _ _ (by omega)]
    decide

/-- The edge region repeats after eight steps, moved by eight: it determines its own next stage. -/
private theorem period (t : ℕ) (ht : 22 ≤ t) (x y : ℤ) (h : t + y.natAbs ≤ x + 15) :
    cell 782 (t + 8) (x + 8) y = cell 782 t x y := by
  induction t, ht using Nat.le_induction generalizing x y with
  | base =>
    by_cases o : (22 : ℤ) < x + y.natAbs
    · rw [outside _ _ _ (by omega), outside _ _ _ (by omega)]
    rw [G_eq _ _ _ (by omega), G_eq _ _ _ (by omega)]
    have := (by decide +kernel : ∀ x ∈ Finset.Icc (7 : ℤ) 22, ∀ y ∈ Finset.Icc (-7 : ℤ) 7, 7 + y.natAbs ≤ x →
      (G 30).testBit (x + 8 + 256 * y + 32896).toNat = (G 22).testBit (x + 256 * y + 32896).toNat)
    exact this x (by simp; omega) y (by simp; omega) (by omega)
  | succ t ht ih =>
    rw [show t + 1 + 8 = t + 8 + 1 by omega]
    generalize t + 8 = u at ih ⊢
    simp only [cell]
    rw [show x + 8 + 1 = x + 1 + 8 by ring, show x + 8 - 1 = x - 1 + 8 by ring,
      ih _ _ (by omega), ih _ _ (by omega), ih _ _ (by omega), ih _ _ (by omega), ih _ _ (by omega)]

private theorem next (t : ℕ) (x y : ℤ) : cell 782 (t + 1) x y = (782 : ℕ).testBit ((cell 782 t x y).toNat +
    2 * ((cell 782 t (x + 1) y).toNat + (cell 782 t (x - 1) y).toNat + (cell 782 t x (y + 1)).toNat +
      (cell 782 t x (y - 1)).toNat)) := rfl

/-- Cells with t - x - y even keep their value for one stage. -/
private theorem paired (t : ℕ) (x y : ℤ) (h : (t - x - y) % 2 = 0) : cell 782 (t + 1) x y = cell 782 t x y := by
  induction t generalizing x y with
  | zero =>
    have d (x y : ℤ) (h : (x + y) % 2 = 1) : cell 782 0 x y = false := by simp [cell]; omega
    rw [next, d (x + 1) y (by omega), d (x - 1) y (by omega), d x (y + 1) (by omega), d x (y - 1) (by omega)]
    cases cell 782 0 x y <;> rfl
  | succ t ih =>
    rw [next, ih (x + 1) y (by omega), ih (x - 1) y (by omega), ih x (y + 1) (by omega), ih x (y - 1) (by omega), next]
    generalize cell 782 t x y = c, cell 782 t (x + 1) y = a, cell 782 t (x - 1) y = b, cell 782 t x (y + 1) = n, cell 782 t x (y - 1) = s
    revert c a b n s
    decide

/-- The possible values of the cells (0,0), (1,0), (1,1), (2,0), (2,1), (2,2), (3,1). -/
private def ok (o a b c d e f : Bool) : Bool :=
  o && !c && [2, 8, 9, 10, 11, 18, 24, 25, 27, 34, 40, 41, 43, 50].contains
    (a.toNat + 2 * b.toNat + 8 * d.toNat + 16 * e.toNat + 32 * f.toNat)

private theorem core (t : ℕ) (ht : 22 ≤ t) :
    ok (cell 782 t 0 0) (cell 782 t 1 0) (cell 782 t 1 1) (cell 782 t 2 0) (cell 782 t 2 1) (cell 782 t 2 2) (cell 782 t 3 1) ∧
      ∀ x : ℤ, 3 ≤ x → x + 14 ≤ t → cell 782 t x 0 = false := by
  induction t using Nat.strong_induction_on with | _ t ih
  by_cases l : t < 30
  · constructor
    · repeat rw [G_eq _ _ _ (by omega)]
      interval_cases t <;> decide +kernel
    · intro x _ _
      rw [G_eq _ _ _ (by omega)]
      have : x ≤ 15 := by omega
      interval_cases x <;> interval_cases t <;> first | omega | decide +kernel
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
  obtain ⟨h, m⟩ := ih u (by omega) (by omega)
  constructor
  · have z := m 3 le_rfl (by omega)
    have p := paired u
    rcases Nat.mod_two_eq_zero_or_one u with k | k
    · rw [p 1 1 (by omega), p 2 0 (by omega), p 2 2 (by omega), p 3 1 (by omega), p 0 0 (by omega)]
      simp only [next, Int.reduceAdd, Int.reduceSub, reflectY]
      revert h
      generalize cell 782 u 0 0 = o, cell 782 u 1 0 = a, cell 782 u 1 1 = b, cell 782 u 2 0 = c, cell 782 u 2 1 = d, cell 782 u 2 2 = e, cell 782 u 3 1 = f
      revert o a b c d e f
      decide +kernel
    · rw [p 1 0 (by omega), p 2 1 (by omega)]
      simp only [next, Int.reduceAdd, Int.reduceSub, zero_add, zero_sub, reflectY, swapCoordinates u 0 (-1), swapCoordinates u 1 0,
        swapCoordinates u 2 1, swapCoordinates u 3 2, z]
      revert h
      generalize cell 782 u 0 0 = o, cell 782 u 1 0 = a, cell 782 u 1 1 = b, cell 782 u 2 0 = c, cell 782 u 2 1 = d, cell 782 u 2 2 = e, cell 782 u 3 1 = f, cell 782 u 3 2 = g, cell 782 u 4 1 = i
      revert o a b c d e f g i
      decide +kernel
  · intro x hx hy
    by_cases k : x + 15 ≤ u
    · have : cell 782 u (x - 1) 0 = false := by
        rcases hx.eq_or_lt with rfl | hx
        · change cell 782 u 2 0 = false
          revert h
          cases cell 782 u 2 0 <;> simp [ok]
        · exact m _ (by omega) (by omega)
      simp only [next, this, m x hx (by omega), m (x + 1) (by omega) (by omega), zero_add, zero_sub, reflectY]
      cases cell 782 u x 1 <;> rfl
    · obtain ⟨v, rfl⟩ : ∃ v, u = v + 7 := ⟨u - 7, by omega⟩
      rw [show x = x - 8 + 8 by ring]
      exact (period v (by omega) _ _ (by simp; omega)).trans ((ih v (by omega) (by omega)).2 _ (by omega) (by omega))

theorem OMA.solution : OMA.R_oeis_a284025_R1_H1_R1.H1 := fun t ht => (core t (by omega)).2 3 le_rfl (by omega)
