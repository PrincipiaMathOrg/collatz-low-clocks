import Mathlib
import Collatz.Community.Ledger.MixedTieMenuSoundness
import Collatz.Community.Ledger.MixedTieMenuActual

/-!
# Soundness of the negative-endpoint search (statement (H) of n-25e7723694)

`MixedTieMenuCertificate.negative w` is the checker's conservative backwards search for exit
states `(h,N)` with `N < 0` of a visitor that entered the block `w` with `N > 0`.
Here we prove it is sound: if a visitor evolves along `w` by the checker's `step` from an odd
`N₀ > 0`, and its exit `N` is negative, then its exit state is listed by `negative w`
(provided the search emitted no poison pair and `c_m ≥ 0`). The key quantity is
`A_i = 2^{h_i} c_i - N_i`, which satisfies `2^e A_{i+1} = 3 A_i + 1`, `A_0 < 0` and hence
`A_i < M_i = (3/2)^i - 1`. With `negative_menu` this gives `exit_sign`: on every menu word the
exit has `N > 0` or `(h,N) = (1,-1)`.
-/

namespace MixedTieNegativeSoundness
open MixedTieMenuCertificate

/-! ### The checker's step, inverted -/

theorem v2_spec : ∀ (f : ℕ) (B : ℤ), B ≠ 0 → v2 f B < f →
    ∃ N', B = 2 ^ (v2 f B) * N' ∧ Odd N'
  | 0, _, _, h => absurd h (by simp [v2])
  | f + 1, B, hB, h => by
    by_cases h2 : B % 2 = 0
    · have hv : v2 (f+1) B = v2 f (B / 2) + 1 := by simp [v2, h2]
      rw [hv] at h ⊢
      have hB2 : B / 2 ≠ 0 := by omega
      obtain ⟨N', hN', ho⟩ := v2_spec f (B / 2) hB2 (by omega)
      refine ⟨N', ?_, ho⟩
      rw [pow_succ, mul_comm ((2:ℤ) ^ _) 2, mul_assoc, ← hN']
      omega
    · have hv : v2 (f+1) B = 0 := by simp [v2, h2]
      rw [hv]
      exact ⟨B, by simp, Int.odd_iff.mpr (by omega)⟩

theorem step_inv {k h h' : ℕ} {N N' : ℤ} (hs : step k h N = some (h', N')) :
    ∃ e, 1 ≤ e ∧ e ≤ (L k).d + h ∧ h' = (L k).d + h - e ∧
      3 * N - 1 + 2 ^ h * bOf (L k) = 2 ^ e * N' ∧ Odd N' := by
  unfold step at hs
  dsimp only at hs
  split_ifs at hs with hB he
  obtain ⟨M, hM, hodd⟩ := v2_spec ((L k).d + h + 1) (3 * N - 1 + 2 ^ h * bOf (L k)) hB (by omega)
  generalize v2 ((L k).d + h + 1) (3 * N - 1 + 2 ^ h * bOf (L k)) = e at hM he hs
  rw [hM, Int.mul_ediv_cancel_left _ (pow_ne_zero _ two_ne_zero)] at hs
  simp only [Option.some.injEq, Prod.mk.injEq] at hs
  obtain ⟨rfl, rfl⟩ := hs
  exact ⟨e, he.1, he.2, rfl, hM, hodd⟩

/-! ### `c`-values and `M_j` -/

theorem cvals_zero (w : List ℕ) (c : ℚ) : (cvals w c).getD 0 0 = c := by
  cases w <;> rfl

theorem cvals_succ : ∀ (w : List ℕ) (c : ℚ) (i : ℕ), i < w.length →
    (cvals w c).getD (i+1) 0 = (3 * (cvals w c).getD i 0 + (bOf (L (w.getD i 0)) : ℚ)) /
      ((2 ^ (L (w.getD i 0)).d : ℕ) : ℚ)
  | [], _, _, h => absurd h (by simp)
  | k :: ks, c, 0, _ => by
    simp only [cvals, List.getD_cons_succ, List.getD_cons_zero, cvals_zero]
  | k :: ks, c, i + 1, h => by
    simp only [cvals, List.getD_cons_succ]
    exact cvals_succ ks _ i (by simpa using h)

theorem Mv_succ (i : ℕ) : 2 * Mv (i+1) = 3 * Mv i + 1 := by
  unfold Mv; push_cast; field_simp; ring

theorem Mv_nonneg : ∀ i, 0 ≤ Mv i
  | 0 => by simp [Mv]
  | i + 1 => by have := Mv_succ i; have := Mv_nonneg i; linarith

/-! ### The search loops -/

theorem eloop_sound {P : ℕ → ℚ → Bool} {d h : ℕ} {A M : ℚ} (e : ℕ) (hA : 0 < A)
    (hlt : ((2 ^ e : ℕ) : ℚ) * A < 3 * M + 1)
    (hP : P (h + e - d) ((((2 ^ e : ℕ) : ℚ) * A - 1) / 3) = true) :
    ∀ f e0, e0 ≤ e → eloop P d h A M f e0 = true
  | 0, _, _ => by simp [eloop]
  | f + 1, e0, he0 => by
    have hle : ((2 ^ e0 : ℕ) : ℚ) * A < 3 * M + 1 := by
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ hA.le) hlt
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) he0
    simp only [eloop, if_pos hle]
    rw [Bool.or_eq_true]
    rcases Nat.eq_or_lt_of_le he0 with rfl | hlt'
    · exact Or.inl hP
    · exact Or.inr (eloop_sound e hA hlt hP f (e0 + 1) hlt')

theorem nloop_mem {w : List ℕ} {c : List ℚ} {m h : ℕ} {cm : ℚ} {N : ℤ}
    (hA : ((2 ^ h : ℕ) : ℚ) * cm - N < Mv m)
    (hp : possible w c m h (((2 ^ h : ℕ) : ℚ) * cm - N) = true) :
    ∀ f N0, (1000, (0:ℤ)) ∉ nloop w c m h cm f N0 → N ≤ N0 → 2 ∣ (N0 - N) →
      (h, N) ∈ nloop w c m h cm f N0
  | 0, _, hpo, _, _ => by simp [nloop] at hpo
  | f + 1, N0, hpo, hle, hdvd => by
    have hA0 : ((2 ^ h : ℕ) : ℚ) * cm - N0 < Mv m := by
      have : (N : ℚ) ≤ N0 := by exact_mod_cast hle
      linarith
    simp only [nloop, if_pos hA0] at hpo ⊢
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rw [if_pos hp]; exact List.mem_append_left _ (List.mem_singleton_self _)
    · refine List.mem_append_right _ (nloop_mem hA hp f (N0 - 2)
        (fun hx => hpo (List.mem_append_right _ hx)) (by omega) ?_)
      obtain ⟨k, hk⟩ := hdvd
      exact ⟨k - 1, by omega⟩

theorem hloop_sub {w : List ℕ} {c : List ℚ} {m h : ℕ} {cm : ℚ} (hcm : 0 ≤ cm)
    (hcond : ((2 ^ h : ℕ) : ℚ) * cm + 1 < Mv m) :
    ∀ f h0, (1000, (0:ℤ)) ∉ hloop w c m cm f h0 → h0 ≤ h →
      ∀ x ∈ nloop w c m h cm 64 (-1), x ∈ hloop w c m cm f h0
  | 0, _, hpo, _ => by simp [hloop] at hpo
  | f + 1, h0, hpo, hle => by
    have hc0 : ((2 ^ h0 : ℕ) : ℚ) * cm + 1 < Mv m := by
      have : ((2 ^ h0 : ℕ) : ℚ) ≤ ((2 ^ h : ℕ) : ℚ) := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) hle
      nlinarith
    simp only [hloop, if_pos hc0] at hpo ⊢
    intro x hx
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact List.mem_append_left _ hx
    · exact List.mem_append_right _ (hloop_sub hcm hcond f (h0 + 1)
        (fun hy => hpo (List.mem_append_right _ hy)) hlt x hx)

theorem pre_eq {c : List ℚ} {i h : ℕ} {A : ℚ} {N : ℤ}
    (hN : ((2 ^ h : ℕ) : ℚ) * c.getD i 0 - A = (N : ℚ)) (hodd : Odd N) (hA : A < Mv i) :
    pre c i h A = if A ≤ 0 then some true else none := by
  unfold pre
  simp only [hN, Rat.den_intCast, Rat.num_intCast, Int.odd_iff.mp hodd, ne_eq,
    not_true_eq_false, or_self, if_false, if_neg (not_le.mpr hA)]

/-! ### The visitor along a word -/

section Visitor
variable (w : List ℕ) (Q : ℕ → ℕ × ℤ)

/-- `A_i = 2^{h_i} c_i - N_i`. -/
def Aa (i : ℕ) : ℚ := ((2 ^ (Q i).1 : ℕ) : ℚ) * (cvals w 0).getD i 0 - (Q i).2

variable {w Q}
variable (hstep : ∀ i < w.length, step (w.getD i 0) (Q i).1 (Q i).2 = some (Q (i+1)))
include hstep

theorem odd_all (hodd0 : Odd (Q 0).2) : ∀ i ≤ w.length, Odd (Q i).2
  | 0, _ => hodd0
  | i + 1, hi => by
    have hs := hstep i (by omega)
    rw [show Q (i+1) = ((Q (i+1)).1, (Q (i+1)).2) from rfl] at hs
    obtain ⟨_, _, _, _, _, ho⟩ := step_inv hs
    exact ho

theorem A_rec (i : ℕ) (hi : i < w.length) :
    ∃ e, 1 ≤ e ∧ e ≤ (L (w.getD i 0)).d + (Q i).1 ∧
      (Q (i+1)).1 = (L (w.getD i 0)).d + (Q i).1 - e ∧
      ((2 ^ e : ℕ) : ℚ) * Aa w Q (i+1) = 3 * Aa w Q i + 1 := by
  have hs := hstep i hi
  rw [show Q (i+1) = ((Q (i+1)).1, (Q (i+1)).2) from rfl] at hs
  obtain ⟨e, he1, he2, hh, hB, _⟩ := step_inv hs
  refine ⟨e, he1, he2, hh, ?_⟩
  set d := (L (w.getD i 0)).d
  set b := bOf (L (w.getD i 0))
  have key : (2:ℚ) ^ e * (2:ℚ) ^ (Q (i+1)).1 = (2:ℚ) ^ d * (2:ℚ) ^ (Q i).1 := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have hB' : 3 * ((Q i).2 : ℚ) - 1 + (2:ℚ) ^ (Q i).1 * (b : ℚ) = (2:ℚ) ^ e * ((Q (i+1)).2 : ℚ) := by
    exact_mod_cast hB
  have hd : (2:ℚ) ^ d ≠ 0 := pow_ne_zero _ two_ne_zero
  unfold Aa
  rw [cvals_succ w 0 i hi]
  push_cast
  calc (2:ℚ) ^ e * ((2:ℚ) ^ (Q (i+1)).1 * ((3 * (cvals w 0).getD i 0 + b) / 2 ^ d)
        - (Q (i+1)).2)
      = ((2:ℚ) ^ e * (2:ℚ) ^ (Q (i+1)).1) * ((3 * (cvals w 0).getD i 0 + b) / 2 ^ d)
        - (2:ℚ) ^ e * (Q (i+1)).2 := by ring
    _ = ((2:ℚ) ^ d * (2:ℚ) ^ (Q i).1) * ((3 * (cvals w 0).getD i 0 + b) / 2 ^ d)
        - (3 * ((Q i).2 : ℚ) - 1 + (2:ℚ) ^ (Q i).1 * (b : ℚ)) := by rw [key, hB']
    _ = 3 * ((2:ℚ) ^ (Q i).1 * (cvals w 0).getD i 0 - (Q i).2) + 1 := by
        field_simp; ring

theorem A_lt (hpos : 0 < (Q 0).2) : ∀ i ≤ w.length, Aa w Q i < Mv i
  | 0, _ => by
    have : (0 : ℚ) < (Q 0).2 := by exact_mod_cast hpos
    have h0 : Mv 0 = 0 := by simp [Mv]
    unfold Aa
    rw [h0, cvals_zero]
    simp only [mul_zero, zero_sub]
    linarith
  | i + 1, hi => by
    obtain ⟨e, he1, _, _, hrec⟩ := A_rec hstep i (by omega)
    have ih := A_lt hpos i (by omega)
    have hs := Mv_succ i
    have h2 : (2 : ℚ) ≤ ((2 ^ e : ℕ) : ℚ) := by
      exact_mod_cast (show 2 ≤ 2 ^ e from by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he1)
    have hn := Mv_nonneg i
    by_cases hA : Aa w Q (i+1) ≤ 0
    · linarith
    · push Not at hA
      nlinarith

theorem possible_sound (hpos : 0 < (Q 0).2) (hodd0 : Odd (Q 0).2) :
    ∀ i ≤ w.length, possible w (cvals w 0) i (Q i).1 (Aa w Q i) = true
  | 0, hi => by
    have hN : ((2 ^ (Q 0).1 : ℕ) : ℚ) * (cvals w 0).getD 0 0 - Aa w Q 0 = ((Q 0).2 : ℚ) := by
      unfold Aa; ring
    simp only [possible]
    rw [pre_eq hN hodd0 (A_lt hstep hpos 0 hi)]
    split_ifs <;> rfl
  | i + 1, hi => by
    have hN : ((2 ^ (Q (i+1)).1 : ℕ) : ℚ) * (cvals w 0).getD (i+1) 0 - Aa w Q (i+1)
        = ((Q (i+1)).2 : ℚ) := by unfold Aa; ring
    have hlt := A_lt hstep hpos (i+1) hi
    simp only [possible]
    rw [pre_eq hN (odd_all hstep hodd0 (i+1) hi) hlt]
    by_cases hA : Aa w Q (i+1) ≤ 0
    · rw [if_pos hA]
    · rw [if_neg hA]
      dsimp only
      push Not at hA
      obtain ⟨e, he1, he2, hh, hrec⟩ := A_rec hstep i (by omega)
      have ih := possible_sound hpos hodd0 i (by omega)
      have hlti := A_lt hstep hpos i (by omega)
      refine eloop_sound e hA (by rw [hrec]; linarith) ?_ 64 _ (by omega)
      have e1 : (Q (i+1)).1 + e - (L (w.getD i 0)).d = (Q i).1 := by omega
      have e2 : (((2 ^ e : ℕ) : ℚ) * Aa w Q (i+1) - 1) / 3 = Aa w Q i := by
        rw [hrec]; ring
      rw [e1, e2]; exact ih

/-- **Soundness of the negative-endpoint search.** A visitor entering `w` with odd `N₀ > 0`
that exits with `N < 0` has its exit state listed by `negative w`. -/
theorem negative_sound (hpos : 0 < (Q 0).2) (hodd0 : Odd (Q 0).2)
    (hcm : 0 ≤ (cvals w 0).getD w.length 0) (hpo : (1000, (0:ℤ)) ∉ negative w)
    (hneg : (Q w.length).2 < 0) : Q w.length ∈ negative w := by
  have hodd := odd_all hstep hodd0 w.length le_rfl
  have hle : (Q w.length).2 ≤ -1 := by omega
  have hlt := A_lt hstep hpos w.length le_rfl
  have hp := possible_sound hstep hpos hodd0 w.length le_rfl
  have hle' : ((Q w.length).2 : ℚ) ≤ -1 := by exact_mod_cast hle
  have hcond : ((2 ^ (Q w.length).1 : ℕ) : ℚ) * (cvals w 0).getD w.length 0 + 1 < Mv w.length := by
    unfold Aa at hlt; linarith
  unfold negative at hpo ⊢
  dsimp only at hpo ⊢
  apply hloop_sub hcm hcond 64 0 hpo (Nat.zero_le _)
  have hdvd : (2:ℤ) ∣ (-1 - (Q w.length).2) := by
    obtain ⟨k, hk⟩ := hodd; exact ⟨-k - 1, by omega⟩
  have hmem := nloop_mem (w := w) (c := cvals w 0) (m := w.length) (h := (Q w.length).1)
    (cm := (cvals w 0).getD w.length 0) (N := (Q w.length).2) hlt hp 64 (-1)
    (fun hx => hpo (hloop_sub hcm hcond 64 0 hpo (Nat.zero_le _) _ hx)) hle hdvd
  exact hmem

/-- **(H) on actual visitors.** On every menu word, a visitor entering with odd `N > 0`
exits with `N > 0` or in the state `(h,N) = (1,-1)`. -/
theorem exit_sign (hw : w ∈ menu.map Prod.fst) (hpos : 0 < (Q 0).2) (hodd0 : Odd (Q 0).2) :
    0 < (Q w.length).2 ∨ (Q w.length = (1, -1) ∧ negative w ≠ []) := by
  have hodd := odd_all hstep hodd0 w.length le_rfl
  rcases lt_or_ge 0 (Q w.length).2 with h | h
  · exact Or.inl h
  right
  have hneg : (Q w.length).2 < 0 := by
    rcases eq_or_lt_of_le h with h0 | h0
    · rw [h0] at hodd; exact absurd hodd (by decide)
    · exact h0
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw
  have hcm := menu_c_pos p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
  rcases negative_menu p hp with h1 | ⟨h1, _, _⟩
  · have := negative_sound hstep hpos hodd0 hcm.le (by rw [h1]; simp) hneg
    rw [h1] at this; simp at this
  · have := negative_sound hstep hpos hodd0 hcm.le (by rw [h1]; simp) hneg
    rw [h1] at this ⊢; exact ⟨by simpa using this, by simp⟩

end Visitor

/-! ### On a menu trace -/

open MixedTieMenuSoundness in
/-- For an actual letter trace, if the block `word ks j' m` lies in the menu, every visitor
(launched at `t`, `j ≤ t ≤ j'`) alive at the block's start with odd `N > 0` leaves it with
`N > 0` or in state `(1,-1)`. -/
theorem trace_exit_sign {j : ℕ} {ks : ℕ → ℕ} {P : ℕ → ℕ → ℕ × ℤ} {F A : ℕ → ℝ}
    (tr : Trace j ks P F A) {j' m t : ℕ} (hw : word ks j' m ∈ menu.map Prod.fst)
    (hjt : j ≤ t) (htj : t ≤ j') (hpos : 0 < (P t j').2) (hodd0 : Odd (P t j').2) :
    0 < (P t (j'+m)).2 ∨ (P t (j'+m) = (1, -1) ∧ negative (word ks j' m) ≠ []) := by
  have hlen : (word ks j' m).length = m := by simp [word]
  have := exit_sign (w := word ks j' m) (Q := fun i => P t (j'+i)) (fun i hi => by
    rw [hlen] at hi
    have hg : (word ks j' m).getD i 0 = ks (j'+i) := by
      simp [word, List.getD_eq_getElem?_getD, hi]
    rw [hg]; exact tr.hstep t (j'+i) hjt (by omega)) hw (by simpa using hpos)
      (by simpa using hodd0)
  rw [hlen] at this
  exact this

/-! ### The sign invariant along the dynamic partition -/

/-- Finite facts about the letters and the menu, by kernel evaluation. -/
theorem adverse_iff : ∀ k < 12, (bOf (L k) < 0 ↔ k ∈ [7, 9, 11]) := by decide +kernel

theorem x_cases : ∀ k < 12, (L k).x = 1 ∨ (L k).x = 2 := by decide +kernel

theorem menu_last : ∀ w ∈ menu.map Prod.fst, w ≠ [] ∧
    (negative w ≠ [] → (L (w.getD (w.length - 1) 0)).y = 1) := by decide +kernel

/-- The next state after a negative state is good. -/
def good (k : ℕ) (u : ℕ × ℤ) : Bool :=
  decide (0 < u.2 ∨ (u = (0, -1) ∧ (L k).y = 2) ∨ (u = (1, -1) ∧ ((L k).y = 2 → (L k).d = 2)))

/-- The three-state letter checks of `verify()`, in the form used here. -/
theorem neg_table : ∀ k ∈ List.range 12, ∀ h ∈ [0, 1], (h = 0 → (L k).x = 2) → ¬(h = 0 ∧ k = 11) →
    ¬(h = 1 ∧ (L k).x = 2 ∧ ((L k).t = true ∨ k = 7)) →
    (step k h (-1)).all (good k) = true := by decide +kernel

open MixedTieMenuSoundness

theorem trace_odd {j : ℕ} {ks : ℕ → ℕ} {P : ℕ → ℕ → ℕ × ℤ} {F A : ℕ → ℝ}
    (tr : Trace j ks P F A) : ∀ i, Odd (P j (j+i)).2
  | 0 => by simp [tr.hlaunch]
  | i + 1 => by
    have hs := tr.hstep j (j+i) le_rfl (by omega)
    rw [show P j (j+i+1) = ((P j (j+i+1)).1, (P j (j+i+1)).2) from rfl] at hs
    obtain ⟨_, _, _, _, _, ho⟩ := step_inv hs
    rw [← add_assoc]; exact ho

/-- The dynamic partition of n-25e7723694 (iii): from the launch date `j`, an adverse letter
read with `N > 0` opens a menu block; every other date is a single step. -/
inductive Bdry (j : ℕ) (ks : ℕ → ℕ) (P : ℕ → ℕ → ℕ × ℤ) : ℕ → Prop
  | start : Bdry j ks P j
  | single {k : ℕ} : Bdry j ks P k → ¬(ks k ∈ [7, 9, 11] ∧ 0 < (P j k).2) → Bdry j ks P (k+1)
  | block {k m : ℕ} : Bdry j ks P k → ks k ∈ [7, 9, 11] → 0 < (P j k).2 →
      word ks k m ∈ menu.map Prod.fst → Bdry j ks P (k+m)

/-- The invariant carried at boundaries. -/
def SInv (j : ℕ) (ks : ℕ → ℕ) (P : ℕ → ℕ → ℕ × ℤ) (k : ℕ) : Prop :=
  0 < (P j k).2 ∨ (P j k = (0, -1) ∧ (L (ks k)).x = 2) ∨
    (P j k = (1, -1) ∧ ((L (ks k)).x = 2 → j < k ∧ (L (ks (k-1))).d = 2))

/-- **sign_invariant** (n-25e7723694 (iii)), with the two exclusions that need the paired
cost (F) and the visitor test (C) as explicit hypotheses: the visitor launched at `j` is, at
every boundary of the dynamic partition, positive or in one of the states `(0,-1)`, `(1,-1)`. -/
theorem sign_invariant {j : ℕ} {ks : ℕ → ℕ} {P : ℕ → ℕ → ℕ × ℤ} {F A : ℕ → ℝ}
    (tr : Trace j ks P F A)
    (h11 : ∀ k, j ≤ k → P j k = (0, -1) → ks k ≠ 11)
    (h7 : ∀ k, j ≤ k → P j k = (1, -1) → ks k ≠ 7) :
    ∀ k, Bdry j ks P k → j ≤ k ∧ SInv j ks P k := by
  intro k hk
  induction hk with
  | start => exact ⟨le_rfl, Or.inl (by simp [tr.hlaunch])⟩
  | @single k _ hnot ih =>
    obtain ⟨hjk, hI⟩ := ih
    refine ⟨by omega, ?_⟩
    have hs := tr.hstep j k le_rfl hjk
    have hK := tr.hlt12 k
    have hlink := tr.hlink k
    rcases hI with hp | ⟨he, hx⟩ | ⟨he, hx⟩
    · -- positive, non-adverse letter
      left
      have hb : 0 ≤ bOf (L (ks k)) := by
        by_contra hneg
        exact hnot ⟨(adverse_iff _ hK).mp (by omega), hp⟩
      rw [show P j (k+1) = ((P j (k+1)).1, (P j (k+1)).2) from rfl] at hs
      obtain ⟨e, _, _, _, hB, _⟩ := step_inv hs
      have h1 : 0 < 3 * (P j k).2 - 1 + 2 ^ (P j k).1 * bOf (L (ks k)) := by
        have := mul_nonneg (pow_nonneg (show (0:ℤ) ≤ 2 by norm_num) (P j k).1) hb
        omega
      rw [hB] at h1
      exact pos_of_mul_pos_right h1 (pow_nonneg (by norm_num) _)
    · -- state (0,-1)
      have hall := neg_table (ks k) (List.mem_range.mpr hK) 0 (by simp) (fun _ => hx)
        (fun h => h11 k hjk he h.2) (by rintro ⟨h, -⟩; omega)
      have hs' : step (ks k) 0 (-1) = some (P j (k+1)) := by rw [he] at hs; exact hs
      rw [hs'] at hall
      simp only [Option.all_some, good, decide_eq_true_eq] at hall
      rcases hall with h | ⟨h1, hy⟩ | ⟨h1, hy⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨h1, by rw [← hlink]; exact hy⟩)
      · exact Or.inr (Or.inr ⟨h1, fun hx2 => ⟨by omega, by
          rw [show k + 1 - 1 = k from rfl]; exact hy (by rw [hlink]; exact hx2)⟩⟩)
    · -- state (1,-1)
      have hcond : ¬(1 = 1 ∧ (L (ks k)).x = 2 ∧ ((L (ks k)).t = true ∨ ks k = 7)) := by
        rintro ⟨-, hx2, ht | h7'⟩
        · obtain ⟨hjk', hd⟩ := hx hx2
          have := tr.hflag k hjk' ht
          omega
        · exact h7 k hjk he h7'
      have hall := neg_table (ks k) (List.mem_range.mpr hK) 1 (by simp) (fun h => absurd h (by norm_num))
        (by rintro ⟨h, -⟩; omega) hcond
      have hs' : step (ks k) 1 (-1) = some (P j (k+1)) := by rw [he] at hs; exact hs
      rw [hs'] at hall
      simp only [Option.all_some, good, decide_eq_true_eq] at hall
      rcases hall with h | ⟨h1, hy⟩ | ⟨h1, hy⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨h1, by rw [← hlink]; exact hy⟩)
      · exact Or.inr (Or.inr ⟨h1, fun hx2 => ⟨by omega, by
          rw [show k + 1 - 1 = k from rfl]; exact hy (by rw [hlink]; exact hx2)⟩⟩)
  | @block k m _ hadv hpos hw ih =>
    obtain ⟨hjk, -⟩ := ih
    refine ⟨by omega, ?_⟩
    have hodd : Odd (P j k).2 := by
      have := trace_odd tr (k - j); rwa [show j + (k - j) = k by omega] at this
    obtain ⟨hne, hlast⟩ := menu_last _ hw
    have hlen : (word ks k m).length = m := by simp [word]
    have hm : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with rfl | h
      · exact absurd (show word ks k 0 = [] by simp [word]) hne
      · exact h
    rcases trace_exit_sign tr hw le_rfl hjk hpos hodd with h | ⟨h1, hneg⟩
    · exact Or.inl h
    · right; right
      refine ⟨h1, fun hx2 => ?_⟩
      have hy := hlast hneg
      rw [hlen] at hy
      have hg : (word ks k m).getD (m - 1) 0 = ks (k + (m - 1)) := by
        simp [word, List.getD_eq_getElem?_getD, show m - 1 < m by omega]
      rw [hg] at hy
      have hl := tr.hlink (k + (m - 1))
      rw [show k + (m - 1) + 1 = k + m by omega] at hl
      omega

/-- Consequence: at every boundary, `N > 0` or `(h,N) ∈ {(1,-1),(0,-1)}`. -/
theorem sign_at_boundary {j : ℕ} {ks : ℕ → ℕ} {P : ℕ → ℕ → ℕ × ℤ} {F A : ℕ → ℝ}
    (tr : Trace j ks P F A)
    (h11 : ∀ k, j ≤ k → P j k = (0, -1) → ks k ≠ 11)
    (h7 : ∀ k, j ≤ k → P j k = (1, -1) → ks k ≠ 7) {k : ℕ} (hk : Bdry j ks P k) :
    0 < (P j k).2 ∨ P j k = (1, -1) ∨ P j k = (0, -1) := by
  rcases (sign_invariant tr h11 h7 k hk).2 with h | ⟨h, _⟩ | ⟨h, _⟩
  · exact Or.inl h
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

end MixedTieNegativeSoundness
