import Collatz.Community.Ledger.OneFamilyPaperCanon
import Collatz.Community.Ledger.WordSplitAtLargestGate
import Collatz.Community.Ledger.OneFamilyReduction

/-! # Paper rows whose largest purchase is a tower comparison (lean-0ec4e2826136, core)

The table step after `WordSplitAtLargestGate`. A `Row` is a shifted paper row of the accepted
one-family residue tree, with source `n = 4(r+h)+3 + 4h t`, cut at its largest gate `B = Ba + Bs t`:
the letter word before the gate (`pre`), the gate's direction (`gt`: `G`, from `B` to `9B-1`, or `R`,
from `9B-1` to `B`), and the word after it (`suf`), letters 1..8 of `OneFamilyReduction.letter`, four
bits each, least significant first. `rowOK` checks by evaluation:
* every gate of `pre` and `suf` is the parent of the canonical paper request (`OneFamilyPaperCanon.canon`)
  listed for it, with source exactly `(4(r+h)+3, 4h)`, profile class `10 mod 144`, and parent form
  pointwise strictly below `B` (`pa < Ba`, `ps ≤ Bs`);
* `B` is itself the parent of a listed canonical request with the same source;
* `pre` takes the source to the near arm of `B`, `suf` takes the far arm to the endpoint;
* stripping `ka` forced steps from the source and `kb` from the endpoint gives the pair
  `{z, m z + (m-1)}` as affine forms.

`row_sound`: for a checked row, every `t` with live source (the exact survival test of
`TriplingMersenneSupport.S`) and every shortcut-invariant `P` with the original one-family Below at
`B t`, `Q P (B t) ↔ (P (c-1) ↔ P (m c - 1))`, `c = z t + 1`. This is a reduction; it proves no
comparison. -/

namespace CollatzConjecture.TowerPurchaseCore
open OneFamilyReduction OneFamilySparseIndexedChecker OneFamilyPaperCanon

set_option maxRecDepth 100000

/-- A gate of the walk: canonical request `c` has source `(sA, sS)` and parent `(pa, ps)` in the class
`10 mod 144`, pointwise strictly below `(Ba, Bs)`. -/
def bought (sA sS Ba Bs c pa ps : ℕ) : Bool :=
  decide (canon c = some ⟨sA, sS, pa, ps⟩) && decide (0 < ps) && decide (pa % 144 = 10) &&
    decide (ps % 144 = 0) && decide (pa < Ba) && decide (ps ≤ Bs)

/-- Exact replay of a packed letter word on `a + s t`, consuming one listed request per gate. -/
def run (sA sS Ba Bs : ℕ) : ℕ → ℕ → List ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, _, _, _, _ => none
  | f+1, w, ids, a, s =>
    if w % 16 = 0 then some (a, s)
    else if w % 16 ≤ 8 then
      match (letter (w % 16)).app a s with
      | none => none
      | some y =>
        if w % 16 = 5 ∨ w % 16 = 6 then
          match ids with
          | [] => none
          | c :: rest =>
            if bought sA sS Ba Bs c y.2.2.1 y.2.2.2 = true then run sA sS Ba Bs f (w / 16) rest y.1 y.2.1
            else none
        else run sA sS Ba Bs f (w / 16) ids y.1 y.2.1
    else none

theorem run_sound {P : ℕ → Prop} (L : Laws P) {sA sS Ba Bs t : ℕ}
    (H : ∀ c pa ps, bought sA sS Ba Bs c pa ps = true → OneFamilySparseIndexedChecker.Q P (pa + ps * t)) :
    ∀ f w ids a s out, run sA sS Ba Bs f w ids a s = some out → (P (a + s * t) ↔ P (out.1 + out.2 * t))
  | 0, _, _, _, _, _, h => by simp [run] at h
  | f+1, w, ids, a, s, out, h => by
    simp only [run] at h
    split at h
    · cases h
      exact Iff.rfl
    · rename_i h0
      split at h
      · rename_i h8
        split at h
        · cases h
        · rename_i y hy
          split at h
          · rename_i hg
            split at h
            · cases h
            · rename_i c rest
              split at h
              · rename_i hb
                exact (app_at_exact_parent L ⟨by omega, h8⟩ hy t (fun _ => H c _ _ hb)).trans
                  (run_sound L H f _ _ _ _ _ h)
              · cases h
          · rename_i hg
            exact (app_at_exact_parent L ⟨by omega, h8⟩ hy t (fun h' => absurd h' hg)).trans
              (run_sound L H f _ _ _ _ _ h)
      · cases h

/-! ## Stripping forced steps -/

theorem step_mod (n : ℕ) : shortcutStep n = if n % 2 = 0 then n / 2 else (3 * n + 1) / 2 := by
  show (if Even n then n / 2 else (3 * n + 1) / 2) = _
  simp only [Nat.even_iff]

theorem step_aff {a s t : ℕ} (hs : s % 2 = 0) :
    shortcutStep (a + s * t) = if a % 2 = 0 then a / 2 + s / 2 * t else (3 * a + 1) / 2 + 3 * (s / 2) * t := by
  obtain ⟨s', rfl⟩ : ∃ s', s = 2 * s' := ⟨s / 2, by omega⟩
  have e1 : 2 * s' / 2 = s' := by omega
  rw [e1, step_mod, show a + 2 * s' * t = a + 2 * (s' * t) by ring, show 3 * s' * t = 3 * (s' * t) by ring]
  generalize s' * t = X
  split_ifs <;> omega

/-- `k` forced shortcut steps on the form `a + s t` (each needs `s` even). -/
def strip : ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, a, s => some (a, s)
  | k+1, a, s =>
    if s % 2 = 0 then
      if a % 2 = 0 then strip k (a / 2) (s / 2) else strip k ((3 * a + 1) / 2) (3 * (s / 2))
    else none

theorem strip_sound : ∀ k a s out, strip k a s = some out → ∀ t,
    shortcutStep^[k] (a + s * t) = out.1 + out.2 * t
  | 0, a, s, out, h, t => by
    simp only [strip, Option.some.injEq] at h
    subst h
    rfl
  | k+1, a, s, out, h, t => by
    simp only [strip] at h
    rw [Function.iterate_succ_apply]
    split at h
    · rename_i hs
      rw [step_aff hs]
      split at h
      · rename_i ha
        rw [if_pos ha]
        exact strip_sound k _ _ out h t
      · rename_i ha
        rw [if_neg ha]
        exact strip_sound k _ _ out h t
    · cases h

/-! ## Rows -/

structure Row where
  r : ℕ
  h : ℕ
  pre : ℕ
  preIds : List ℕ
  gt : Bool
  idB : ℕ
  Ba : ℕ
  Bs : ℕ
  suf : ℕ
  sufIds : List ℕ
  ka : ℕ
  kb : ℕ
  m : ℕ
  za : ℕ
  zs : ℕ

def Row.sA (e : Row) : ℕ := 4 * (e.r + e.h) + 3
def Row.sS (e : Row) : ℕ := 4 * e.h
/-- The near arm of `B` (entered by `pre`) and the far arm (left by `suf`). -/
def Row.xF (e : Row) : ℕ × ℕ := if e.gt then (e.Ba, e.Bs) else (9 * e.Ba - 1, 9 * e.Bs)
def Row.yF (e : Row) : ℕ × ℕ := if e.gt then (9 * e.Ba - 1, 9 * e.Bs) else (e.Ba, e.Bs)

def pairOK (m za zs : ℕ) (u v : ℕ × ℕ) : Bool :=
  (decide (u = (za, zs)) && decide (v = (m * za + (m - 1), m * zs))) ||
    (decide (u = (m * za + (m - 1), m * zs)) && decide (v = (za, zs)))

def rowOK (e : Row) : Bool :=
  decide (canon e.idB = some ⟨e.sA, e.sS, e.Ba, e.Bs⟩) && decide (0 < e.Bs) && decide (e.Ba % 144 = 10) &&
    decide (e.Bs % 144 = 0) && decide (1 ≤ e.m) &&
    decide (run e.sA e.sS e.Ba e.Bs 200 e.pre e.preIds e.sA e.sS = some e.xF) &&
    match run e.sA e.sS e.Ba e.Bs 200 e.suf e.sufIds e.yF.1 e.yF.2 with
    | none => false
    | some en =>
      match strip e.ka e.sA e.sS, strip e.kb en.1 en.2 with
      | some u, some v => pairOK e.m e.za e.zs u v
      | _, _ => false

/-- The exact survival test of `TriplingMersenneSupport.S` at `n`. -/
def Live (n : ℕ) : Prop := TriplingOneFamilySparseRequests.drops n (Nat.size n) n = false

theorem S_of_canon {c sA sS pa ps t : ℕ} (hc : canon c = some ⟨sA, sS, pa, ps⟩) (hps : 0 < ps)
    (hm : pa % 144 = 10) (hs : ps % 144 = 0) (lv : Live (sA + sS * t)) :
    0 < pa + ps * t ∧ TriplingMersenneSupport.S (pa + ps * t) := by
  obtain ⟨q, mem, eq⟩ := canon_sound hc
  obtain ⟨b1, s1, b2, s2⟩ := q
  have eq' : (⟨b1, s1, b2, s2⟩ : Request) = ⟨sA, sS, pa, ps⟩ := eq
  simp only [Request.mk.injEq] at eq'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := eq'
  have mod : (b2 + s2 * t) % 144 = 10 := by
    obtain ⟨k, rfl⟩ : ∃ k, s2 = 144 * k := ⟨s2 / 144, by omega⟩
    rw [show 144 * k * t = 144 * (k * t) by ring]
    omega
  refine ⟨by omega, ?_⟩
  exact TriplingOneFamilySparseRequests.sparse_iff.mpr ⟨⟨b1, s1, b2, s2⟩, mem, t, hps, rfl, mod, lv⟩

theorem iff_split {A X Y E : Prop} (a : A ↔ X) (b : Y ↔ E) : (A ↔ E) ↔ (X ↔ Y) := by
  constructor
  · intro h; exact a.symm.trans (h.trans b.symm)
  · intro h; exact a.trans (h.trans b)

/-- **A checked row reduces its largest purchase to a tower comparison** at its own original Below. -/
theorem row_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {e : Row} (c : rowOK e = true)
    (t : ℕ) (lv : Live (e.sA + e.sS * t))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (e.Ba + e.Bs * t)) :
    TriplingOneFamilySparseRequests.Q P (e.Ba + e.Bs * t) ↔
      (P ((e.za + e.zs * t + 1) - 1) ↔ P (e.m * (e.za + e.zs * t + 1) - 1)) := by
  unfold rowOK at c
  simp only [Bool.and_eq_true, decide_eq_true_eq] at c
  obtain ⟨⟨⟨⟨⟨⟨cB, hBs⟩, hBm⟩, hBs144⟩, hm⟩, hpre⟩, rest⟩ := c
  split at rest
  · cases rest
  · rename_i en hen
    split at rest
    · rename_i u v hu hv
      have L := laws_of_invariant hp
      obtain ⟨_, SB⟩ := S_of_canon cB hBs hBm hBs144 lv
      have buy := WordSplitAtLargestGate.bought_of_below SB below
      have H : ∀ c pa ps, bought e.sA e.sS e.Ba e.Bs c pa ps = true →
          OneFamilySparseIndexedChecker.Q P (pa + ps * t) := by
        intro c pa ps hb
        simp only [bought, Bool.and_eq_true, decide_eq_true_eq] at hb
        obtain ⟨⟨⟨⟨⟨hc, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := hb
        obtain ⟨pos, Sc⟩ := S_of_canon hc h1 h2 h3 lv
        have lt : pa + ps * t < e.Ba + e.Bs * t :=
          Nat.add_lt_add_of_lt_of_le h4 (Nat.mul_le_mul_right t h5)
        exact buy _ ⟨pos, Sc, lt⟩
      have a := run_sound L H 200 _ _ _ _ _ hpre
      have b := run_sound L H 200 _ _ _ _ _ hen
      have gate : (P (e.xF.1 + e.xF.2 * t) ↔ P (e.yF.1 + e.yF.2 * t)) ↔
          TriplingOneFamilySparseRequests.Q P (e.Ba + e.Bs * t) := by
        have e9 : 9 * e.Ba - 1 + 9 * e.Bs * t = 9 * (e.Ba + e.Bs * t) - 1 := by
          rw [show 9 * e.Bs * t = 9 * (e.Bs * t) by ring]
          omega
        unfold Row.xF Row.yF
        show _ ↔ (P (e.Ba + e.Bs * t) ↔ P (9 * (e.Ba + e.Bs * t) - 1))
        cases e.gt
        · simp only [Bool.false_eq_true, if_false, e9]
          exact Iff.comm
        · simp only [if_true, e9]
      have side := (iff_split a b).trans gate
      have us := strip_sound _ _ _ _ hu t
      have vs := strip_sound _ _ _ _ hv t
      have hmz : ∀ m za zs : ℕ, 1 ≤ m → m * za + (m - 1) + m * zs * t = m * (za + zs * t) + (m - 1) := by
        intro m za zs _
        rw [Nat.mul_add, Nat.mul_assoc]
        omega
      have huv : (u.1 + u.2 * t = e.za + e.zs * t ∧ v.1 + v.2 * t = e.m * (e.za + e.zs * t) + (e.m - 1)) ∨
          (u.1 + u.2 * t = e.m * (e.za + e.zs * t) + (e.m - 1) ∧ v.1 + v.2 * t = e.za + e.zs * t) := by
        unfold pairOK at rest
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at rest
        rcases rest with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, hmz _ _ _ hm⟩
        · exact Or.inr ⟨hmz _ _ _ hm, rfl⟩
      exact side.symm.trans (WordSplitAtLargestGate.stripped_iff hp hm us vs huv)
    · cases rest

#print axioms row_sound
end CollatzConjecture.TowerPurchaseCore
