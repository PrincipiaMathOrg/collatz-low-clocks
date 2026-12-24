import Mathlib
import Collatz.Community.Ledger.MixedTieEPosFirstGroup

/-!
# The sign invariant with F bounds: `E_pos_of_boundary` without `h7` and `h11`

Formalizes n-1d380d083f (@jackrichardson). On an honest trace (`MixedTieMenuSoundness.Trace`):

* `F_gt_three`: if the visitor launched at `j` is in state `(1,-3)` at date `k+1`, then
  `F (k+1) > 3` (its test gives `A > 2`, the fresh launch's test gives `A + 1 ≤ F`);
* `no_eleven`: letter 11 is never read in state `(0,-1)` (the cap gives `F (k+1) ≤ 5/2`);
* `sign_invariant_F`: at every boundary of `MixedTieNegativeSoundness.Bdry` the visitor is
  positive, or in `(0,-1)` with `x = 2`, `F ≤ 7`, or in `(1,-1)` with `x = 1`, `F ≤ 5`, or in
  `(1,-1)` with `x = 2`, previous `d = 2`, `F ≤ 7/2`. Risky-block exits get `F ≤ 5` by iterating
  `F ↦ (3F-1)/2^d` from the cap `F ≤ 7` at the block's adverse first letter (`risky_Fit`);
* `no_seven_at_boundary`: letter 7 is never read in state `(1,-1)` at a boundary;
* `sign_at_boundary_F`, and `E_pos_of_boundary_of_trace`, `E_pos_first_group_of_trace`:
  the statements of `MixedTieEPosFirstGroup` with the hypotheses `h7` and `h11` removed.
-/

namespace MixedTieSignInvariantF
open MixedTieMenuCertificate MixedTieMenuSoundness MixedTieNegativeSoundness

set_option maxRecDepth 100000

/-! ### Transition tables from the negative states (kernel evaluation of `step`) -/

/-- From `(0,-1)` with `x = 2`. -/
theorem tbl0 : ∀ k < 12, (L k).x = 2 → (step k 0 (-1)).all (fun u => decide (0 < u.2 ∨
    (u = (1, -1) ∧ (L k).y = 1 ∧ (L k).d = 2) ∨ (u = (1, -3) ∧ (L k).d = 3))) = true := by
  decide +kernel

/-- From `(1,-1)` with `x = 1`. -/
theorem tbl1 : ∀ k < 12, (L k).x = 1 → (step k 1 (-1)).all (fun u => decide (0 < u.2 ∨
    (u = (0, -1) ∧ (L k).y = 2 ∧ (L k).d = 1) ∨ (u = (1, -1) ∧ (L k).y = 2 ∧ (L k).d = 2))) =
    true := by
  decide +kernel

/-- From `(1,-1)` with `x = 2` and an unflagged letter. -/
theorem tbl2 : ∀ k < 12, (L k).x = 2 → (L k).t = false → (step k 1 (-1)).all (fun u =>
    decide (0 < u.2 ∨ (u = (0, -1) ∧ (L k).y = 2 ∧ (L k).d = 1) ∨
      (u = (1, -3) ∧ (L k).d = 2))) = true := by
  decide +kernel

theorem step_11 : step 11 0 (-1) = some (1, -3) := by decide +kernel
theorem step_7 : step 7 1 (-1) = some (1, -3) := by decide +kernel
theorem d_11 : (L 11).d = 3 := by decide +kernel
theorem d_7 : (L 7).d = 2 := by decide +kernel
theorem x_7 : (L 7).x = 2 := by decide +kernel

theorem f1_13 : f1 (1, -3) = 2 := by norm_num [f1]
theorem f2_01 : f2 (0, 1) = 0 := by norm_num [f2]

theorem phi_mono (d : ℕ) {x c : ℝ} (h : x ≤ c) :
    (3 * x - 1) / (2:ℝ) ^ d ≤ (3 * c - 1) / (2:ℝ) ^ d := by
  gcongr

/-! ### Iterated F bound along a word -/

/-- `F ↦ (3F-1)/2^d` iterated along a word. -/
def Fit (w : List ℕ) (c : ℚ) : ℚ :=
  w.foldl (fun F k => (3 * F - 1) / ((2 ^ (L k).d : ℕ) : ℚ)) c

theorem Fit_snoc (w : List ℕ) (k : ℕ) (c : ℚ) :
    Fit (w ++ [k]) c = (3 * Fit w c - 1) / ((2 ^ (L k).d : ℕ) : ℚ) := by
  simp only [Fit, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- The five risky words exit with `F ≤ 5` from `F ≤ 7` (values 5, 53/16, 397/128, 397/128,
77/64). -/
theorem risky_list : ∀ w ∈ [[7,0,3,0,3,0,3], [7,0,3,0,3,4,1,3], [7,0,3,4,1,3,0,3],
    [7,4,1,3,0,3], [11,2,0,3]], Fit w 7 ≤ 5 := by
  decide +kernel

theorem risky_Fit (w : List ℕ) (hw : w ∈ menu.map Prod.fst) (hneg : negative w ≠ []) :
    Fit w 7 ≤ 5 := by
  have hmem : w ∈ (menu.filter fun p => !(negative p.1).isEmpty).map Prod.fst := by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw
    refine List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, ?_⟩, rfl⟩
    rcases hq : negative p.1 with _ | ⟨a, l⟩
    · exact absurd hq hneg
    · simp
  rw [risky_words] at hmem
  exact risky_list w hmem

variable {j : ℕ} {ks : ℕ → ℕ} {P : ℕ → ℕ → ℕ × ℤ} {F A : ℕ → ℝ}

theorem F_le_Fit (tr : Trace j ks P F A) (k : ℕ) (c : ℚ) (hc : F k ≤ (c : ℝ)) :
    ∀ m, F (k+m) ≤ ((Fit (word ks k m) c : ℚ) : ℝ)
  | 0 => by simpa [Fit, word] using hc
  | m + 1 => by
    have ih := F_le_Fit tr k c hc m
    rw [show k + (m + 1) = k + m + 1 by omega, tr.hFsucc, word_succ, Fit_snoc]
    push_cast
    gcongr

/-! ### The key inequality -/

/-- A visitor of the launch `j` in state `(1,-3)` at date `k+1` forces `F (k+1) > 3`. -/
theorem F_gt_three (tr : Trace j ks P F A) {k : ℕ} (hjk : j ≤ k) (h : P j (k+1) = (1, -3)) :
    3 < F (k+1) := by
  have h1 := (tr.htest j (k+1) le_rfl (by omega)).1
  have h2 := (tr.htest (k+1) (k+1) (by omega) le_rfl).2
  rw [h, f1_13] at h1
  rw [tr.hlaunch, f2_01] at h2
  push_cast at h1 h2
  linarith

/-- **h11 holds on every trace**: letter 11 is never read in state `(0,-1)`. -/
theorem no_eleven (tr : Trace j ks P F A) : ∀ k, j ≤ k → P j k = (0, -1) → ks k ≠ 11 := by
  intro k hjk he h11
  have hs := tr.hstep j k le_rfl hjk
  have hs' : step (ks k) 0 (-1) = some (P j (k+1)) := by rw [he] at hs; exact hs
  rw [h11, step_11] at hs'
  have h1 : P j (k+1) = (1, -3) := (Option.some.inj hs').symm
  have hc := tr.hcap k hjk (by omega)
  have h3 := F_gt_three tr hjk h1
  have : F (k+1) ≤ 5/2 := by
    calc F (k+1) = (3 * F k - 1) / (2:ℝ) ^ (L (ks k)).d := tr.hFsucc k
      _ ≤ (3 * 7 - 1) / (2:ℝ) ^ (L (ks k)).d := phi_mono _ hc
      _ = 5/2 := by rw [h11, d_11]; norm_num
  linarith

/-! ### The strengthened sign invariant -/

/-- The invariant of n-1d380d083f §4. -/
def SInvF (j : ℕ) (ks : ℕ → ℕ) (P : ℕ → ℕ → ℕ × ℤ) (F : ℕ → ℝ) (k : ℕ) : Prop :=
  0 < (P j k).2 ∨ (P j k = (0, -1) ∧ (L (ks k)).x = 2 ∧ F k ≤ 7) ∨
    (P j k = (1, -1) ∧ (L (ks k)).x = 1 ∧ F k ≤ 5) ∨
    (P j k = (1, -1) ∧ (L (ks k)).x = 2 ∧ j < k ∧ (L (ks (k-1))).d = 2 ∧ F k ≤ 7/2)

/-- **sign_invariant with F bounds**: no hypotheses beyond the trace. -/
theorem sign_invariant_F (tr : Trace j ks P F A) :
    ∀ k, Bdry j ks P k → j ≤ k ∧ SInvF j ks P F k := by
  intro k hk
  induction hk with
  | start => exact ⟨le_rfl, Or.inl (by simp [tr.hlaunch])⟩
  | @single k _ hnot ih =>
    obtain ⟨hjk, hI⟩ := ih
    refine ⟨by omega, ?_⟩
    have hs := tr.hstep j k le_rfl hjk
    have hK := tr.hlt12 k
    have hlink := tr.hlink k
    rcases hI with hp | ⟨he, hx, hF⟩ | ⟨he, hx, hF⟩ | ⟨he, hx, hjk', hdp, hF⟩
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
    · -- state (0,-1), x = 2, F ≤ 7
      have hs' : step (ks k) 0 (-1) = some (P j (k+1)) := by rw [he] at hs; exact hs
      have hall := tbl0 (ks k) hK hx
      rw [hs'] at hall
      simp only [Option.all_some, decide_eq_true_eq] at hall
      rcases hall with h | ⟨h1, hy, hd⟩ | ⟨h1, hd⟩
      · exact Or.inl h
      · right; right; left
        refine ⟨h1, by rw [← hlink]; exact hy, ?_⟩
        calc F (k+1) = (3 * F k - 1) / (2:ℝ) ^ (L (ks k)).d := tr.hFsucc k
          _ ≤ (3 * 7 - 1) / (2:ℝ) ^ (L (ks k)).d := phi_mono _ hF
          _ = 5 := by rw [hd]; norm_num
      · exfalso
        have h3 := F_gt_three tr hjk h1
        have : F (k+1) ≤ 5/2 := by
          calc F (k+1) = (3 * F k - 1) / (2:ℝ) ^ (L (ks k)).d := tr.hFsucc k
            _ ≤ (3 * 7 - 1) / (2:ℝ) ^ (L (ks k)).d := phi_mono _ hF
            _ = 5/2 := by rw [hd]; norm_num
        linarith
    · -- state (1,-1), x = 1, F ≤ 5
      have hs' : step (ks k) 1 (-1) = some (P j (k+1)) := by rw [he] at hs; exact hs
      have hall := tbl1 (ks k) hK hx
      rw [hs'] at hall
      simp only [Option.all_some, decide_eq_true_eq] at hall
      rcases hall with h | ⟨h1, hy, hd⟩ | ⟨h1, hy, hd⟩
      · exact Or.inl h
      · right; left
        refine ⟨h1, by rw [← hlink]; exact hy, ?_⟩
        calc F (k+1) = (3 * F k - 1) / (2:ℝ) ^ (L (ks k)).d := tr.hFsucc k
          _ ≤ (3 * 5 - 1) / (2:ℝ) ^ (L (ks k)).d := phi_mono _ hF
          _ = 7 := by rw [hd]; norm_num
      · right; right; right
        refine ⟨h1, by rw [← hlink]; exact hy, by omega,
          by rw [show k + 1 - 1 = k from rfl]; exact hd, ?_⟩
        calc F (k+1) = (3 * F k - 1) / (2:ℝ) ^ (L (ks k)).d := tr.hFsucc k
          _ ≤ (3 * 5 - 1) / (2:ℝ) ^ (L (ks k)).d := phi_mono _ hF
          _ = 7/2 := by rw [hd]; norm_num
    · -- state (1,-1), x = 2, previous d = 2, F ≤ 7/2
      have ht : (L (ks k)).t = false := by
        cases htk : (L (ks k)).t
        · rfl
        · exact absurd (tr.hflag k hjk' htk) (by omega)
      have hs' : step (ks k) 1 (-1) = some (P j (k+1)) := by rw [he] at hs; exact hs
      have hall := tbl2 (ks k) hK hx ht
      rw [hs'] at hall
      simp only [Option.all_some, decide_eq_true_eq] at hall
      rcases hall with h | ⟨h1, hy, hd⟩ | ⟨h1, hd⟩
      · exact Or.inl h
      · right; left
        refine ⟨h1, by rw [← hlink]; exact hy, ?_⟩
        calc F (k+1) = (3 * F k - 1) / (2:ℝ) ^ (L (ks k)).d := tr.hFsucc k
          _ ≤ (3 * (7/2) - 1) / (2:ℝ) ^ (L (ks k)).d := phi_mono _ hF
          _ = 19/4 := by rw [hd]; norm_num
          _ ≤ 7 := by norm_num
      · exfalso
        have h3 := F_gt_three tr hjk h1
        have : F (k+1) ≤ 19/8 := by
          calc F (k+1) = (3 * F k - 1) / (2:ℝ) ^ (L (ks k)).d := tr.hFsucc k
            _ ≤ (3 * (7/2) - 1) / (2:ℝ) ^ (L (ks k)).d := phi_mono _ hF
            _ = 19/8 := by rw [hd]; norm_num
        linarith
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
    · right; right; left
      refine ⟨h1, ?_, ?_⟩
      · have hy := hlast hneg
        rw [hlen] at hy
        have hg : (word ks k m).getD (m - 1) 0 = ks (k + (m - 1)) := by
          simp [word, List.getD_eq_getElem?_getD, show m - 1 < m by omega]
        rw [hg] at hy
        have hl := tr.hlink (k + (m - 1))
        rw [show k + (m - 1) + 1 = k + m by omega] at hl
        omega
      · have hc := tr.hcap k hjk (by simp at hadv; omega)
        have hFit := F_le_Fit tr k 7 (by push_cast; exact hc) m
        have h5 := risky_Fit (word ks k m) hw hneg
        have h5' : ((Fit (word ks k m) 7 : ℚ) : ℝ) ≤ 5 := by exact_mod_cast h5
        linarith

/-- Consequence: at every boundary, `N > 0` or `(h,N) ∈ {(1,-1),(0,-1)}`, with no exclusion
hypotheses. -/
theorem sign_at_boundary_F (tr : Trace j ks P F A) {k : ℕ} (hk : Bdry j ks P k) :
    0 < (P j k).2 ∨ P j k = (1, -1) ∨ P j k = (0, -1) := by
  rcases (sign_invariant_F tr k hk).2 with h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · exact Or.inl h
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inl h)

/-- **h7 at boundaries**: letter 7 is never read in state `(1,-1)` at a boundary. -/
theorem no_seven_at_boundary (tr : Trace j ks P F A) {k : ℕ} (hk : Bdry j ks P k)
    (he : P j k = (1, -1)) : ks k ≠ 7 := by
  intro h7
  obtain ⟨hjk, hI⟩ := sign_invariant_F tr k hk
  rcases hI with hp | ⟨he', -, -⟩ | ⟨-, hx, -⟩ | ⟨-, -, -, -, hF⟩
  · rw [he] at hp; simp at hp
  · rw [he] at he'; simp at he'
  · rw [h7] at hx; have := x_7; omega
  · have hs := tr.hstep j k le_rfl hjk
    have hs' : step (ks k) 1 (-1) = some (P j (k+1)) := by rw [he] at hs; exact hs
    rw [h7, step_7] at hs'
    have h1 : P j (k+1) = (1, -3) := (Option.some.inj hs').symm
    have h3 := F_gt_three tr hjk h1
    have : F (k+1) ≤ 19/8 := by
      calc F (k+1) = (3 * F k - 1) / (2:ℝ) ^ (L (ks k)).d := tr.hFsucc k
        _ ≤ (3 * (7/2) - 1) / (2:ℝ) ^ (L (ks k)).d := phi_mono _ hF
        _ = 19/8 := by rw [h7, d_7]; norm_num
    linarith

end MixedTieSignInvariantF

namespace CollatzConjecture.MixedTieSignF

open Finset Function Erdos1135.Tao CollatzConjecture.HLPhaseBudget
  CollatzConjecture.MixedTieVisitorBridge CollatzConjecture.MixedTieVisitorTest
  CollatzConjecture.MixedTieMenuActual MixedTieNegativeSoundness

variable {a : ℕ} {b : ℤ} {n d : Seq}

/-- **E > 0 at a boundary**, without `h7` and `h11`: at every boundary `g` of the dynamic
partition from the chain start with height at least 2, `E_g > 0`. -/
theorem E_pos_of_boundary_of_trace (r : Row a b n d) {i₀ : ℕ} (hs : Summable (vw n i₀))
    {X : Seq} (hXu : ∀ k, At a b n (i₀+k) (X k) 0) {ks : ℕ → ℕ} (hL : Letters X d i₀ ks)
    (hcap : ∀ k, 6 ≤ ks k → vF n i₀ k ≤ 7)
    {g : ℕ} (hg : Bdry 0 ks (pair d i₀ X) g) (hh : 2 ≤ height d i₀ (X 0) 0 g) :
    0 < vE n d i₀ (X 0) 0 (fun k => (X k : ℤ)) g := by
  have tr := actual_trace r hs hXu hL hcap 0
  have hp1 := MixedTieEPosFirstGroup.pair_zero_fst d i₀ X g
  rcases MixedTieSignInvariantF.sign_at_boundary_F tr hg with h | h | h
  · have hN : (0:ℝ) < (((pair d i₀ X 0 g).2 : ℤ) : ℝ) := by exact_mod_cast h
    rw [MixedTieEPosFirstGroup.pair_zero_snd] at hN
    unfold vE
    exact div_pos (mul_pos (vw_pos r i₀ g) hN) (by positivity)
  · rw [h] at hp1; simp at hp1; omega
  · rw [h] at hp1; simp at hp1; omega

/-- `E_pos_first_group` without `h7` and `h11`. -/
theorem E_pos_first_group_of_trace (r : Row a b n d) {i₀ : ℕ} (hs : Summable (vw n i₀))
    {X : Seq} (hXu : ∀ k, At a b n (i₀+k) (X k) 0) {ks : ℕ → ℕ} (hL : Letters X d i₀ ks)
    (hcap : ∀ k, 6 ≤ ks k → vF n i₀ k ≤ 7)
    {g : ℕ → ℕ} (hg : Bdry 0 ks (pair d i₀ X) (g 0)) (hh : 6 ≤ height d i₀ (X 0) 0 (g 0)) :
    0 < vE n d i₀ (X 0) 0 (fun k => (X k : ℤ)) (g 0) :=
  E_pos_of_boundary_of_trace r hs hXu hL hcap hg (by omega)

end CollatzConjecture.MixedTieSignF
