import OMAReductions.R_oeis_a284025_R1_H1_R1

/-!
The third axis cell of the Rule 782 triangle is dark from stage 19 on.

One induction from t = 22 carries three facts: the edge band moving with the front
(Inv), the dark axis between the core and the band (Mid), and a six-cell patch around
the origin (cells (1,0), (1,1), (2,0), (2,1), (2,2), (3,1)) drawn from one list of
fourteen codes. The patch list is closed under the update at both parities for every
value of the exterior cells (3,2) and (4,1), once (3,0) is dark, and it keeps (2,0)
dark, which is what the band needs to keep (3,0) dark.

Credit: the band and checkerboard invariants are @qu1r0ra
(https://github.com/lefttosolve2/open-math-agents/pull/39638) and @thehalvo
(https://github.com/lefttosolve2/open-math-agents/pull/136697), assembled for A284024
by the authors of reductions/oeis-a284024.R1.lean and retargeted to A284025 in the
previous proof of this step. The reflection lemmas are those of the reduction
reductions/oeis-a284025.R1.H1.R1.lean (@mrcoven94). Apache License 2.0.
-/

namespace OMA.A284025H1Proof
open OMA.S_oeis_a284025 (cell)
open OMA.R_oeis_a284025_R1_H1_R1 (reflectY swapCoordinates)

private def rule782 (c e w n s : Bool) : Bool :=
  match e.toNat + w.toNat + n.toNat + s.toNat with
  | 0 => c
  | 1 => true
  | 4 => true
  | _ => false

lemma rule782_eq (c e w n s : Bool) :
    (782 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat)) =
      rule782 c e w n s := by
  cases c <;> cases e <;> cases w <;> cases n <;> cases s <;> decide

lemma cell_succ (t : ℕ) (i j : ℤ) :
    cell 782 (t + 1) i j = rule782 (cell 782 t i j) (cell 782 t (i + 1) j)
      (cell 782 t (i - 1) j) (cell 782 t i (j + 1)) (cell 782 t i (j - 1)) := by
  exact rule782_eq _ _ _ _ _

lemma cell_neg_i (t : ℕ) (i j : ℤ) : cell 782 t (-i) j = cell 782 t i j := by
  rw [swapCoordinates t j (-i), reflectY, swapCoordinates t i j]

lemma cell_natAbs (t : ℕ) (i j : ℤ) :
    cell 782 t i j = cell 782 t (i.natAbs : ℤ) (j.natAbs : ℤ) := by
  rcases Int.natAbs_eq i with hi | hi <;> rcases Int.natAbs_eq j with hj | hj
  · conv_lhs => rw [hi, hj]
  · conv_lhs => rw [hi, hj]
    exact reflectY t _ _
  · conv_lhs => rw [hi, hj]
    exact cell_neg_i t _ _
  · conv_lhs => rw [hi, hj]
    rw [cell_neg_i, reflectY]

lemma cell_outside (t : ℕ) (i j : ℤ) (h : t < i.natAbs + j.natAbs) :
    cell 782 t i j = false := by
  induction t generalizing i j with
  | zero =>
    simp only [cell]
    have hne : ¬(i = 0 ∧ j = 0) := by omega
    simp [hne]
  | succ t ih =>
    rw [cell_succ, ih i j (by omega), ih (i + 1) j (by omega),
        ih (i - 1) j (by omega), ih i (j + 1) (by omega), ih i (j - 1) (by omega)]
    rfl

private def bit782 (m k : ℕ) : Bool := (m / 2 ^ k) % 2 == 1

/-! ### The grid up to t = 22: bit x of gridRow t y is the cell (x, y), y ≤ x. -/

private def gridRow : ℕ → ℕ → ℕ
  | 0, 0 => 1 | 1, 0 => 3 | 2, 0 => 7 | 3, 0 => 13 | 3, 1 => 4
  | 4, 0 => 25 | 4, 1 => 4 | 5, 0 => 59 | 5, 1 => 20 | 6, 0 => 127
  | 6, 1 => 22 | 6, 2 => 16 | 7, 0 => 215 | 7, 1 => 66 | 7, 2 => 56
  | 7, 3 => 16 | 8, 0 => 407 | 8, 1 => 72 | 8, 2 => 40 | 8, 3 => 24
  | 9, 0 => 957 | 9, 1 => 328 | 9, 2 => 32 | 9, 3 => 24 | 10, 0 => 2029
  | 10, 1 => 328 | 10, 2 => 288 | 10, 3 => 16 | 11, 0 => 3429 | 11, 1 => 1112
  | 11, 2 => 936 | 11, 3 => 272 | 12, 0 => 6437 | 12, 1 => 1136 | 12, 2 => 696
  | 12, 3 => 280 | 12, 4 => 256 | 13, 0 => 15245 | 13, 1 => 5476 | 13, 2 => 656
  | 13, 3 => 264 | 13, 4 => 896 | 13, 5 => 256 | 14, 0 => 32665 | 14, 1 => 6116
  | 14, 2 => 5008 | 14, 3 => 264 | 14, 4 => 1984 | 14, 5 => 256 | 14, 6 => 256
  | 15, 0 => 55067 | 15, 1 => 17316 | 15, 2 => 14608 | 15, 3 => 5192 | 15, 4 => 3424
  | 15, 5 => 1088 | 15, 6 => 896 | 15, 7 => 256 | 16, 0 => 103967 | 16, 1 => 18854
  | 16, 2 => 10576 | 16, 3 => 7880 | 16, 4 => 2336 | 16, 5 => 1120 | 16, 6 => 704
  | 16, 7 => 384 | 17, 0 => 245271 | 17, 1 => 84130 | 17, 2 => 8656 | 17, 3 => 7048
  | 17, 4 => 2336 | 17, 5 => 1312 | 17, 6 => 576 | 17, 7 => 384 | 18, 0 => 518935
  | 18, 1 => 84640 | 18, 2 => 73936 | 18, 3 => 4904 | 18, 4 => 2144 | 18, 5 => 1408
  | 18, 6 => 576 | 18, 7 => 256 | 19, 0 => 876821 | 19, 1 => 285348 | 19, 2 => 239728
  | 19, 3 => 71464 | 19, 4 => 2624 | 19, 5 => 1408 | 19, 6 => 576 | 19, 7 => 256
  | 20, 0 => 1646865 | 20, 1 => 291500 | 20, 2 => 178544 | 20, 3 => 73128 | 20, 4 => 69184
  | 20, 5 => 1920 | 20, 6 => 576 | 20, 7 => 256 | 21, 0 => 3899667 | 21, 1 => 1402812
  | 21, 2 => 168432 | 21, 3 => 67816 | 21, 4 => 230464 | 21, 5 => 66176 | 21, 6 => 576
  | 21, 7 => 256 | 22, 0 => 8355843 | 22, 1 => 1568022 | 22, 2 => 1283232 | 22, 3 => 67656
  | 22, 4 => 508992 | 22, 5 => 66176 | 22, 6 => 67136 | 22, 7 => 256
  | _, _ => 0

private def gridVal (t i j : ℕ) : Bool :=
  if t < i + j then false else bit782 (gridRow t (min i j)) (max i j)

lemma gridVal_symm (t i j : ℕ) : gridVal t j i = gridVal t i j := by
  simp only [gridVal, Nat.add_comm j i, min_comm j i, max_comm j i]

private def stepGridVal (t i j : ℕ) : Bool :=
  rule782
    (gridVal t i j)
    (gridVal t (i + 1) j)
    (gridVal t (if i = 0 then 1 else i - 1) j)
    (gridVal t i (j + 1))
    (gridVal t i (if j = 0 then 1 else j - 1))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gridStep0 :
    ∀ t : Fin 8, ∀ i : Fin 23, ∀ j : Fin 12,
      i.val + j.val ≤ t.val + 1 → j.val ≤ i.val →
      stepGridVal (t.val) i.val j.val = gridVal (t.val + 1) i.val j.val := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gridStep1 :
    ∀ t : Fin 7, ∀ i : Fin 23, ∀ j : Fin 12,
      i.val + j.val ≤ t.val + 8 + 1 → j.val ≤ i.val →
      stepGridVal (t.val + 8) i.val j.val = gridVal (t.val + 8 + 1) i.val j.val := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gridStep2 :
    ∀ t : Fin 4, ∀ i : Fin 23, ∀ j : Fin 12,
      i.val + j.val ≤ t.val + 15 + 1 → j.val ≤ i.val →
      stepGridVal (t.val + 15) i.val j.val = gridVal (t.val + 15 + 1) i.val j.val := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gridStep3 :
    ∀ t : Fin 3, ∀ i : Fin 23, ∀ j : Fin 12,
      i.val + j.val ≤ t.val + 19 + 1 → j.val ≤ i.val →
      stepGridVal (t.val + 19) i.val j.val = gridVal (t.val + 19 + 1) i.val j.val := by
  decide

lemma gridVal_step_ok (t i j : ℕ) (ht : t < 22) (hij : i + j ≤ t + 1) (hji : j ≤ i) :
    stepGridVal t i j = gridVal (t + 1) i j := by
  have hi : i < 23 := by omega
  have hj : j < 12 := by omega
  by_cases h0 : t < 8
  · exact gridStep0 ⟨t, h0⟩ ⟨i, hi⟩ ⟨j, hj⟩ hij hji
  by_cases h1 : t < 15
  · obtain ⟨u, rfl⟩ : ∃ u, t = u + 8 := ⟨t - 8, by omega⟩
    exact gridStep1 ⟨u, by omega⟩ ⟨i, hi⟩ ⟨j, hj⟩ hij hji
  by_cases h2 : t < 19
  · obtain ⟨u, rfl⟩ : ∃ u, t = u + 15 := ⟨t - 15, by omega⟩
    exact gridStep2 ⟨u, by omega⟩ ⟨i, hi⟩ ⟨j, hj⟩ hij hji
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 19 := ⟨t - 19, by omega⟩
  exact gridStep3 ⟨u, by omega⟩ ⟨i, hi⟩ ⟨j, hj⟩ hij hji

lemma natAbs_sub_one (k : ℕ) :
    ((k : ℤ) - 1).natAbs = if k = 0 then 1 else k - 1 := by
  cases k with
  | zero => rfl
  | succ k => simp

lemma cell_eq_gridVal (t : ℕ) (ht : t ≤ 22) (i j : ℤ) :
    cell 782 t i j = gridVal t i.natAbs j.natAbs := by
  induction t generalizing i j with
  | zero =>
    rw [cell_natAbs]
    set x := i.natAbs
    set y := j.natAbs
    by_cases h : 0 < x + y
    · rw [cell_outside 0 (x : ℤ) (y : ℤ) (by simpa using h)]
      simp [gridVal, h]
    · have hx : x = 0 := by omega
      have hy : y = 0 := by omega
      rw [hx, hy]
      decide
  | succ t ih =>
    rw [cell_natAbs]
    set x := i.natAbs
    set y := j.natAbs
    by_cases hout : t + 1 < x + y
    · rw [cell_outside (t + 1) (x : ℤ) (y : ℤ) (by simpa using hout)]
      simp [gridVal, hout]
    · have hle : x + y ≤ t + 1 := by omega
      suffices step : ∀ u v : ℕ, u + v ≤ t + 1 → v ≤ u →
          cell 782 (t + 1) (u : ℤ) (v : ℤ) = gridVal (t + 1) u v by
        rcases le_total y x with hyx | hxy
        · exact step x y hle hyx
        · rw [← swapCoordinates, ← gridVal_symm]
          exact step y x (by omega) hxy
      intro u v huv hvu
      rw [cell_succ, ih (by omega), ih (by omega), ih (by omega), ih (by omega), ih (by omega)]
      have hu1 : ((u : ℤ) + 1).natAbs = u + 1 := by omega
      have hv1 : ((v : ℤ) + 1).natAbs = v + 1 := by omega
      simp only [Int.natAbs_natCast, hu1, hv1, natAbs_sub_one]
      exact gridVal_step_ok t u v (by omega) huv hvu

/-! ### The edge band, for t ≥ 22: bit e of bandRow r y is the cell (t + 1 - e - y, y)
for t % 8 = r (e + 2y ≤ 16); tv r y k reads it at k = e + 2 and is OFF for k < 2. -/

private def bandRow : ℕ → ℕ → ℕ
  | 0, 0 => 422 | 0, 1 => 11044 | 0, 2 => 6804 | 0, 3 => 444 | 0, 4 => 292
  | 0, 5 => 68 | 0, 6 => 20 | 0, 7 => 4 | 1, 0 => 1006 | 1, 1 => 21578
  | 1, 2 => 5896 | 1, 3 => 472 | 1, 4 => 72 | 1, 5 => 40 | 1, 6 => 8
  | 2, 0 => 3454 | 2, 1 => 10900 | 2, 2 => 3090 | 2, 3 => 400 | 2, 4 => 16
  | 2, 5 => 80 | 2, 6 => 16 | 3, 0 => 4310 | 3, 1 => 21922 | 3, 2 => 4270
  | 3, 3 => 930 | 3, 4 => 160 | 3, 5 => 32 | 4, 0 => 8486 | 4, 1 => 10692
  | 4, 2 => 2516 | 4, 3 => 1476 | 4, 4 => 450 | 4, 5 => 64 | 5, 0 => 16622
  | 5, 1 => 31146 | 5, 2 => 4392 | 5, 3 => 264 | 5, 4 => 270 | 5, 5 => 2
  | 6, 0 => 510 | 6, 1 => 23540 | 6, 2 => 2674 | 6, 3 => 528 | 6, 4 => 62
  | 6, 5 => 4 | 6, 6 => 2 | 7, 0 => 470 | 7, 1 => 5570 | 7, 2 => 7246
  | 7, 3 => 1162 | 7, 4 => 214 | 7, 5 => 34 | 7, 6 => 14 | 7, 7 => 2
  | _, _ => 0

private def tv (r y k : ℕ) : Bool := if k < 2 then false else bit782 (bandRow r y) (k - 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma bandCert : ∀ r : Fin 8, ∀ y : Fin 9, ∀ e : Fin 17, e.val + 2 + 2 * y.val ≤ 18 →
    rule782 (tv r.val y.val (e.val + 1)) (tv r.val y.val e.val) (tv r.val y.val (e.val + 2))
      (tv r.val (y.val + 1) e.val)
      (if y.val = 0 then tv r.val 1 e.val else tv r.val (y.val - 1) (e.val + 2)) =
    tv ((r.val + 1) % 8) y.val (e.val + 2) := by
  decide

lemma tvEdge : ∀ r : Fin 8, tv r.val 0 17 = false ∧ tv r.val 0 18 = false := by
  decide

private def Inv (t : ℕ) : Prop :=
  ∀ (x j : ℤ) (y k : ℕ), j = y → x + y + k = t + 3 → k + 2 * y ≤ 18 →
    cell 782 t x j = tv (t % 8) y k

private def Mid (t : ℕ) : Prop := ∀ x : ℕ, 3 ≤ x → x + 17 ≤ t + 1 → cell 782 t x 0 = false

lemma inv_small (t : ℕ) (ht : 8 ≤ t) (x j : ℤ) (y k : ℕ) (hj : j = y)
    (hx : x + y + k = t + 3) (hb : k + 2 * y ≤ 18) (hk : k < 2) : cell 782 t x j = false :=
  cell_outside t x j (by subst hj; omega)

lemma inv_step (t : ℕ) (ht : 22 ≤ t) (ih : Inv t) : Inv (t + 1) := by
  intro x j y k hj hx hb
  by_cases hk : k < 2
  · rw [inv_small (t + 1) (by omega) x j y k hj (by omega) hb hk]
    simp [tv, hk]
  obtain ⟨e, rfl⟩ : ∃ e, k = e + 2 := ⟨k - 2, by omega⟩
  subst hj
  rw [cell_succ]
  have h1 := ih x y y (e + 1) rfl (by omega) (by omega)
  have h2 := ih (x + 1) y y e rfl (by omega) (by omega)
  have h3 := ih (x - 1) y y (e + 2) rfl (by omega) (by omega)
  have h4 := ih x ((y : ℤ) + 1) (y + 1) e (by omega) (by omega) (by omega)
  have h5 : cell 782 t x ((y : ℤ) - 1) =
      (if y = 0 then tv (t % 8) 1 e else tv (t % 8) (y - 1) (e + 2)) := by
    split_ifs with hy0
    · subst hy0
      rw [show ((0 : ℕ) : ℤ) - 1 = -1 by norm_num, reflectY]
      exact ih x 1 1 e (by norm_num) (by omega) (by omega)
    · exact ih x ((y : ℤ) - 1) (y - 1) (e + 2) (by omega) (by omega) (by omega)
  rw [h1, h2, h3, h4, h5, show (t + 1) % 8 = (t % 8 + 1) % 8 by omega]
  exact bandCert ⟨t % 8, Nat.mod_lt _ (by norm_num)⟩ ⟨y, by omega⟩ ⟨e, by omega⟩ hb

lemma mid_step (t : ℕ) (hI : Inv t) (hM : Mid t) (h2 : cell 782 t 2 0 = false) :
    Mid (t + 1) := by
  intro x hx3 hxt
  rw [cell_succ]
  have hr := tvEdge ⟨t % 8, Nat.mod_lt _ (by norm_num)⟩
  have c1 : cell 782 t (x : ℤ) 0 = false := by
    by_cases h : x + 17 ≤ t + 1
    · exact hM x hx3 h
    · rw [hI (x : ℤ) 0 0 18 (by simp) (by omega) (by omega)]
      exact hr.2
  have c2 : cell 782 t ((x : ℤ) + 1) 0 = false := by
    by_cases h : x + 1 + 17 ≤ t + 1
    · have := hM (x + 1) (by omega) h
      push_cast at this
      exact this
    · rcases (show t + 2 - x = 17 ∨ t + 2 - x = 18 by omega) with h' | h'
      · rw [hI ((x : ℤ) + 1) 0 0 17 (by simp) (by omega) (by omega)]
        exact hr.1
      · rw [hI ((x : ℤ) + 1) 0 0 18 (by simp) (by omega) (by omega)]
        exact hr.2
  have c3 : cell 782 t ((x : ℤ) - 1) 0 = false := by
    by_cases h : x = 3
    · subst h
      rw [show ((3 : ℕ) : ℤ) - 1 = 2 by norm_num]
      exact h2
    · have := hM (x - 1) (by omega) (by omega)
      rwa [show ((x - 1 : ℕ) : ℤ) = (x : ℤ) - 1 by omega] at this
  rw [c1, c2, c3, show (0 : ℤ) - 1 = -(0 + 1) by norm_num, reflectY]
  cases cell 782 t (x : ℤ) (0 + 1) <;> rfl

lemma inv_base_fin : ∀ y : Fin 9, ∀ k : Fin 19, 2 ≤ k.val → k.val + 2 * y.val ≤ 18 →
    gridVal 22 (25 - k.val - y.val) y.val = tv (22 % 8) y.val k.val := by
  decide

lemma inv_base : Inv 22 := by
  intro x j y k hj hx hb
  by_cases hk : k < 2
  · rw [inv_small 22 (by norm_num) x j y k hj hx hb hk]
    simp [tv, hk]
  · subst hj
    rw [cell_eq_gridVal 22 le_rfl, show x.natAbs = 25 - k - y by omega, Int.natAbs_natCast]
    exact inv_base_fin ⟨y, by omega⟩ ⟨k, by omega⟩ (show 2 ≤ k by omega) hb

lemma mid_base_fin : ∀ x : Fin 7, 3 ≤ x.val → gridVal 22 x.val 0 = false := by
  decide

lemma mid_base : Mid 22 := by
  intro x h3 h
  rw [cell_eq_gridVal 22 le_rfl, Int.natAbs_natCast, Int.natAbs_zero]
  exact mid_base_fin ⟨x, by omega⟩ h3

/-! ### The six-cell patch around the origin -/

lemma idempotent (c e w n s : Bool) :
    rule782 (rule782 c e w n s) e w n s = rule782 c e w n s := by
  cases c <;> cases e <;> cases w <;> cases n <;> cases s <;> rfl

lemma isolated (c : Bool) : rule782 c false false false false = c := by
  cases c <;> rfl

lemma paired (t : ℕ) (i j : ℤ) (h : ((t : ℤ) - i - j) % 2 = 0) :
    cell 782 (t + 1) i j = cell 782 t i j := by
  induction t generalizing i j with
  | zero =>
    have dead (x y : ℤ) (hp : (x + y) % 2 = 1) : cell 782 0 x y = false := by
      have hn : ¬(x = 0 ∧ y = 0) := by omega
      simp [cell, hn]
    rw [cell_succ, dead (i + 1) j (by omega), dead (i - 1) j (by omega),
      dead i (j + 1) (by omega), dead i (j - 1) (by omega), isolated]
  | succ t ih =>
    have he := ih (i + 1) j (by omega)
    have hw := ih (i - 1) j (by omega)
    have hn := ih i (j + 1) (by omega)
    have hs := ih i (j - 1) (by omega)
    rw [cell_succ (t + 1), he, hw, hn, hs, cell_succ t i j, idempotent]

lemma origin (t : ℕ) : cell 782 t 0 0 = true := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hn : cell 782 t 0 1 = cell 782 t 1 0 := swapCoordinates t 1 0
    have hw : cell 782 t (-1) 0 = cell 782 t 1 0 := cell_neg_i t 1 0
    have hs : cell 782 t 0 (-1) = cell 782 t 0 1 := reflectY t 0 1
    rw [cell_succ]
    norm_num only
    rw [ih, hw, hs, hn]
    cases cell 782 t 1 0 <;> rfl

private structure Patch where
  c10 : Bool
  c11 : Bool
  c20 : Bool
  c21 : Bool
  c22 : Bool
  c31 : Bool

private def readPatch (t : ℕ) : Patch :=
  ⟨cell 782 t 1 0, cell 782 t 1 1, cell 782 t 2 0, cell 782 t 2 1,
   cell 782 t 2 2, cell 782 t 3 1⟩

private def advance (odd : Bool) (p : Patch) (c32 c41 : Bool) : Patch :=
  if odd then
    ⟨p.c10, rule782 p.c11 p.c21 p.c10 p.c21 p.c10,
     rule782 p.c20 false p.c10 p.c21 p.c21, p.c21,
     rule782 p.c22 c32 p.c21 c32 p.c21,
     rule782 p.c31 c41 p.c21 c32 false⟩
  else
    ⟨rule782 p.c10 p.c20 true p.c11 p.c11, p.c11, p.c20,
     rule782 p.c21 p.c31 p.c11 p.c22 p.c20, p.c22, p.c31⟩

lemma read_advance (t : ℕ) (h3 : cell 782 t 3 0 = false) :
    readPatch (t + 1) =
      advance (decide (t % 2 = 1)) (readPatch t) (cell 782 t 3 2) (cell 782 t 4 1) := by
  have h01 := swapCoordinates t 1 0
  have h12 := swapCoordinates t 2 1
  have h23 := swapCoordinates t 3 2
  have h1m := reflectY t 1 1
  have h2m := reflectY t 2 1
  by_cases h : t % 2 = 1
  · simp only [readPatch, advance, h, decide_true, if_true]
    rw [paired t 1 0 (by omega), cell_succ t 1 1, cell_succ t 2 0, paired t 2 1 (by omega),
      cell_succ t 2 2, cell_succ t 3 1]
    norm_num only at *
    simp only [h01, h12, h23, h2m, h3]
  · simp only [readPatch, advance, h, decide_false, Bool.false_eq_true, if_false]
    rw [cell_succ t 1 0, paired t 1 1 (by omega), paired t 2 0 (by omega), cell_succ t 2 1,
      paired t 2 2 (by omega), paired t 3 1 (by omega)]
    norm_num only at *
    simp only [origin, h1m]

private def code (p : Patch) : ℕ :=
  p.c10.toNat + 2 * p.c11.toNat + 4 * p.c20.toNat + 8 * p.c21.toNat +
  16 * p.c22.toNat + 32 * p.c31.toNat

private def allowed (p : Patch) : Bool :=
  [2, 8, 9, 10, 11, 18, 24, 25, 27, 34, 40, 41, 43, 50].contains (code p)

lemma certificate :
    ∀ o a b c d e f : Bool, allowed ⟨a,b,c,d,e,f⟩ = true →
      c = false ∧ ∀ x y : Bool, allowed (advance o ⟨a,b,c,d,e,f⟩ x y) = true := by
  decide +kernel

lemma certified (o : Bool) (p : Patch) (hp : allowed p = true) :
    p.c20 = false ∧ ∀ x y : Bool, allowed (advance o p x y) = true := by
  cases p
  exact certificate o _ _ _ _ _ _ hp

lemma initial : allowed (readPatch 22) = true := by
  unfold readPatch
  simp only [cell_eq_gridVal 22 le_rfl]
  decide

lemma invariant (t : ℕ) (ht : 22 ≤ t) : allowed (readPatch t) = true ∧ Inv t ∧ Mid t := by
  induction t, ht using Nat.le_induction with
  | base => exact ⟨initial, inv_base, mid_base⟩
  | succ t ht ih =>
    have hc := certified (decide (t % 2 = 1)) _ ih.1
    refine ⟨?_, inv_step t ht ih.2.1, mid_step t ih.2.1 ih.2.2 hc.1⟩
    rw [read_advance t (ih.2.2 3 (by decide) (by omega))]
    exact hc.2 _ _

end OMA.A284025H1Proof

theorem OMA.solution : OMA.R_oeis_a284025_R1_H1_R1.H1 := fun t ht =>
  (OMA.A284025H1Proof.invariant t (by omega)).2.2 3 (by decide) (by omega)
