import OMAReductions.R_oeis_a284025_R1

/-!
The edge of the Rule 782 triangle repeats every eight stages. A cell within fifteen of the
moving front, in the cone t + |y| ≤ x + 15, only depends on cells of that cone one stage
earlier, so one coincidence of stages 22 and 30 (computed on whole grids stored as numbers)
propagates to all later stages. The dark cells at depths 14 and 15 and the tail sum follow.

Credit: the moving edge band and its period 8 are due to @qu1r0ra
(https://github.com/lefttosolve2/open-math-agents/pull/39638); the previous proof of this
step used that band as a table. Apache License 2.0.
-/

open OMA.S_oeis_a284025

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

theorem OMA.solution : OMA.R_oeis_a284025_R1.H2 := by
  refine ⟨fun n hn => ?_, fun n hn => Finset.sum_congr rfl fun d hd => ?_⟩
  · induction n using Nat.strong_induction_on with | _ n ih
    by_cases h : n < 30
    · rw [G_eq _ _ _ (by omega), G_eq _ _ _ (by omega)]
      interval_cases n <;> decide +kernel
    · obtain ⟨s, rfl⟩ : ∃ s, n = s + 8 := ⟨n - 8, by omega⟩
      rw [show ((s + 8 - 14 : ℕ) : ℤ) = (s - 14 : ℕ) + 8 by omega,
        show ((s + 8 - 15 : ℕ) : ℤ) = (s - 15 : ℕ) + 8 by omega,
        period s (by omega) _ _ (by simp; omega), period s (by omega) _ _ (by simp; omega)]
      exact ih s (by omega) (by omega)
  · have := Finset.mem_range.1 hd
    rw [show ((n + 8 - d : ℕ) : ℤ) = (n - d : ℕ) + 8 by omega, period n hn _ _ (by simp; omega)]
