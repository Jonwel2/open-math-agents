import OMAReductions.R_oeis_a284027_R1_H2_R1

/-!
An active axial cell forces its off-axis neighbour to be active (step H1 of
reductions/oeis-a284027.R1.H2.R1.lean).

Six cells suffice: (1,0), (1,1), (2,0), (2,1), (2,2) and (3,1), with (3,2) and (4,1)
as free exterior inputs, the origin always ON and the third axis cell OFF (Middle).
One list of fourteen patch codes is closed under the update at both parities, and
every listed patch has (2,0) OFF and (1,0) ON only together with (2,1) ON.

Credit: the update, reflection and parity lemmas and the moving-axis induction are
those of the merged proof proofs/oeis-a284027.R1.H1.lean by @thehalvo, with the band
certificates of @qu1r0ra and @thehalvo in the merged reductions. Apache License 2.0.
-/

open OMA.S_oeis_a284027 OMA.R_oeis_a284027_R1

namespace Rule782Core

private def update (c e w n s : Bool) : Bool :=
  (782 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat))

private theorem evolve (t : ℕ) (i j : ℤ) :
    cell 782 (t + 1) i j = update (cell 782 t i j) (cell 782 t (i + 1) j)
      (cell 782 t (i - 1) j) (cell 782 t i (j + 1)) (cell 782 t i (j - 1)) := rfl

private theorem idempotent (c e w n s : Bool) :
    update (update c e w n s) e w n s = update c e w n s := by
  cases c <;> cases e <;> cases w <;> cases n <;> cases s <;> rfl

private theorem isolated (c : Bool) : update c false false false false = c := by
  cases c <;> rfl

private theorem paired (t : ℕ) (i j : ℤ) (h : ((t : ℤ) - i - j) % 2 = 0) :
    cell 782 (t + 1) i j = cell 782 t i j := by
  induction t generalizing i j with
  | zero =>
    have dead (x y : ℤ) (hp : (x + y) % 2 = 1) : cell 782 0 x y = false := by
      have hn : ¬(x = 0 ∧ y = 0) := by omega
      simp [cell, hn]
    rw [evolve, dead (i + 1) j (by omega), dead (i - 1) j (by omega),
      dead i (j + 1) (by omega), dead i (j - 1) (by omega), isolated]
  | succ t ih =>
    have he := ih (i + 1) j (by omega)
    have hw := ih (i - 1) j (by omega)
    have hn := ih i (j + 1) (by omega)
    have hs := ih i (j - 1) (by omega)
    rw [evolve (t + 1), he, hw, hn, hs, evolve t i j, idempotent]

private theorem origin (t : ℕ) : cell 782 t 0 0 = true := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hn : cell 782 t 0 1 = cell 782 t 1 0 := cell_swap t 1 0
    have hw : cell 782 t (-1) 0 = cell 782 t 1 0 := cell_neg_i t 1 0
    have hs : cell 782 t 0 (-1) = cell 782 t 0 1 := cell_neg_j t 0 1
    rw [evolve]
    change update (cell 782 t 0 0) (cell 782 t 1 0) (cell 782 t (-1) 0)
      (cell 782 t 0 1) (cell 782 t 0 (-1)) = true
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
    ⟨p.c10, update p.c11 p.c21 p.c10 p.c21 p.c10,
     update p.c20 false p.c10 p.c21 p.c21, p.c21,
     update p.c22 c32 p.c21 c32 p.c21,
     update p.c31 c41 p.c21 c32 false⟩
  else
    ⟨update p.c10 p.c20 true p.c11 p.c11, p.c11, p.c20,
     update p.c21 p.c31 p.c11 p.c22 p.c20, p.c22, p.c31⟩

private theorem read_advance (t : ℕ) (h3 : cell 782 t 3 0 = false) :
    readPatch (t + 1) =
      advance (decide (t % 2 = 1)) (readPatch t) (cell 782 t 3 2) (cell 782 t 4 1) := by
  have h01 := cell_swap t 1 0
  have h12 := cell_swap t 2 1
  have h23 := cell_swap t 3 2
  have h1m := cell_neg_j t 1 1
  have h2m := cell_neg_j t 2 1
  by_cases h : t % 2 = 1
  · simp only [readPatch, advance, h, decide_true, if_true]
    rw [paired t 1 0 (by omega), evolve t 1 1, evolve t 2 0, paired t 2 1 (by omega),
      evolve t 2 2, evolve t 3 1]
    norm_num only at *
    simp only [h01, h12, h23, h2m, h3]
  · simp only [readPatch, advance, h, decide_false, Bool.false_eq_true, if_false]
    rw [evolve t 1 0, paired t 1 1 (by omega), paired t 2 0 (by omega), evolve t 2 1,
      paired t 2 2 (by omega), paired t 3 1 (by omega)]
    norm_num only at *
    simp only [origin, h1m]

private def code (p : Patch) : ℕ :=
  p.c10.toNat + 2 * p.c11.toNat + 4 * p.c20.toNat + 8 * p.c21.toNat +
  16 * p.c22.toNat + 32 * p.c31.toNat

private def allowed (p : Patch) : Bool :=
  [2, 8, 9, 10, 11, 18, 24, 25, 27, 34, 40, 41, 43, 50].contains (code p)

private theorem certificate :
    ∀ o a b c d e f : Bool, allowed ⟨a,b,c,d,e,f⟩ = true →
      (a = true → d = true) ∧ c = false ∧
        ∀ x y : Bool, allowed (advance o ⟨a,b,c,d,e,f⟩ x y) = true := by
  decide +kernel

private theorem certified (o : Bool) (p : Patch) (hp : allowed p = true) :
    (p.c10 = true → p.c21 = true) ∧ p.c20 = false ∧
      ∀ x y : Bool, allowed (advance o p x y) = true := by
  cases p
  exact certificate o _ _ _ _ _ _ hp

private def Middle (t : ℕ) : Prop :=
  ∀ x : ℕ, 3 ≤ x → x + 17 ≤ t + 1 → cell 782 t x 0 = false

private theorem middle_next (t : ℕ) (ht : 22 ≤ t) (hm : Middle t) (h2 : cell 782 t 2 0 = false) :
    Middle (t + 1) := by
  apply mid_step t _ hm h2
  clear hm h2
  induction t, ht using Nat.le_induction with
  | base => exact inv_base
  | succ t ht ih => exact inv_step t ht ih

private theorem initial : allowed (readPatch 22) = true := by
  unfold readPatch
  simp only [cell_eq_gridVal 22 le_rfl]
  decide

private theorem invariant (t : ℕ) (ht : 22 ≤ t) :
    allowed (readPatch t) = true ∧ Middle t := by
  induction t, ht using Nat.le_induction with
  | base => exact ⟨initial, mid_base⟩
  | succ t ht ih =>
    have hc := certified (decide (t % 2 = 1)) _ ih.1
    refine ⟨?_, middle_next t ht ih.2 hc.2.1⟩
    rw [read_advance t (ih.2 3 (by decide) (by omega))]
    exact hc.2.2 _ _

end Rule782Core

theorem OMA.solution : OMA.R_oeis_a284027_R1_H2_R1.H1 := fun t ht =>
  (Rule782Core.certified true _ (Rule782Core.invariant t ht).1).1
