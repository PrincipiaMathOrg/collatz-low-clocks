import Mathlib
import Collatz.Community.Ledger.PairWalkEvenRun
import Collatz.Community.Ledger.SteeringLength

/-!
# Finite lookahead block bridge (stage 1 of lean-7be648d7972e)

lean-g, 2026-12-16.  Source thinking-b n-c807877569 sec.1 and
`audit/verify_thinking_b_lookahead_block.py`: the pair-walk step
table `(k, x, p)`, trip iff slope `alpha = 3`.

Stage 1 (this file): a functional word step `wordStep p` matching
the landed `PairWalkEvenRun.Step` constructors branch by branch,
its trip count and affine beta, word iteration `runWord`, the
affine form `2 ^ w.length * x' = 3 ^ A * x + c` with
`A = tripSum w s`, residue lifting (states congruent mod
`2 ^ (w.length + 1)` have the same final `k`, the same trip sum,
and final coordinates congruent mod 2), and the length-19 /
mod-`2 ^ 20` end-odd transfer form the finite block needs.

NOT proved here (stage 2, the finite check): that for every odd
residue `a` mod `2 ^ 20` some word of length 19 ends at
`(2, odd)` with trip count `<= 5`.  That is a 524288-residue
finite verification; no `native_decide` (it would add the
`Lean.ofReduceBool` axiom).  No steering-length Gamma bound,
survival tail, S-cover/StepOnS, Q(B), callback or ChartAsk claim.
-/

namespace CollatzConjecture.LookaheadBlockBridge

open CollatzConjecture.PairWalkEvenRun
open CollatzConjecture.SteeringLength

/-- Functional pair-walk step for branch choice `p`
(`false` = p 0, `true` = p 1), matching `Step` constructors. -/
def wordStep (p : Bool) (s : ℤ × ℤ) : ℤ × ℤ :=
  if Even s.2 then
    if p then (s.1, (3 * s.2 + Ck s.1) / 2) else (s.1, s.2 / 2)
  else if p then
    if s.1 < 2 then (s.1 + 1, (s.2 - 3 ^ (1 - s.1).toNat) / 2)
    else (s.1 + 1, (3 * s.2 - 1) / 2)
  else if 2 < s.1 then (s.1 - 1, (s.2 + 3 ^ (s.1 - 3).toNat) / 2)
  else (s.1 - 1, (3 * s.2 + 1) / 2)

/-- Trip count of one step: 1 iff the slope is 3. -/
def trip (p : Bool) (s : ℤ × ℤ) : ℕ :=
  if Even s.2 then (if p then 1 else 0)
  else if p then (if s.1 < 2 then 0 else 1)
  else (if 2 < s.1 then 0 else 1)

/-- Affine constant of one step: `2 * x' = 3 ^ trip * x + beta`. -/
def beta (p : Bool) (s : ℤ × ℤ) : ℤ :=
  if Even s.2 then (if p then Ck s.1 else 0)
  else if p then (if s.1 < 2 then -3 ^ (1 - s.1).toNat else -1)
  else (if 2 < s.1 then 3 ^ (s.1 - 3).toNat else 1)

/-- Iterate a word of branch choices. -/
def runWord : List Bool → ℤ × ℤ → ℤ × ℤ
  | [], s => s
  | p :: w, s => runWord w (wordStep p s)

/-- Total trip count along a word. -/
def tripSum : List Bool → ℤ × ℤ → ℕ
  | [], _ => 0
  | p :: w, s => trip p s + tripSum w (wordStep p s)

/-- The functional step is a landed `Step`. -/
theorem step_wordStep (p : Bool) (s : ℤ × ℤ) :
    Step s (wordStep p s) := by
  obtain ⟨k, m⟩ := s
  by_cases hm : Even m
  · cases p <;> simp only [wordStep, hm, ↓reduceIte]
    · exact Step.even_zero hm
    · exact Step.even_one hm
  · have hodd : Odd m := Int.not_even_iff_odd.mp hm
    cases p <;> simp only [wordStep, hm, ↓reduceIte]
    · by_cases hk : 2 < k
      · simp [hk]
        exact Step.odd_toward_high hk hodd
      · simp [hk]
        exact Step.odd_away_low (by omega) hodd
    · by_cases hk : k < 2
      · simp [hk]
        exact Step.odd_toward_low hk hodd
      · simp [hk]
        exact Step.odd_away_high (by omega) hodd

/-- One-step affine equation. -/
theorem two_mul_wordStep_snd (p : Bool) (s : ℤ × ℤ) :
    2 * (wordStep p s).2 = 3 ^ trip p s * s.2 + beta p s := by
  obtain ⟨k, m⟩ := s
  by_cases hm : Even m
  · obtain ⟨a, ha⟩ := hm
    cases p
    · have e1 : wordStep false (k, m) = (k, m / 2) := by
        simp [wordStep, show Even m from ⟨a, ha⟩]
      have e2 : trip false (k, m) = 0 := by simp [trip, show Even m from ⟨a, ha⟩]
      have e3 : beta false (k, m) = 0 := by simp [beta, show Even m from ⟨a, ha⟩]
      rw [e1, e2, e3]
      simp only [pow_zero, one_mul, add_zero]
      omega
    · have e1 : wordStep true (k, m)
          = (k, (3 * m + Ck k) / 2) := by
        simp [wordStep, show Even m from ⟨a, ha⟩]
      have e2 : trip true (k, m) = 1 := by simp [trip, show Even m from ⟨a, ha⟩]
      have e3 : beta true (k, m) = Ck k := by simp [beta, show Even m from ⟨a, ha⟩]
      rw [e1, e2, e3]
      obtain ⟨c, hc⟩ := Ck_even k
      simp only [pow_one]
      omega
  · have hodd : Odd m := Int.not_even_iff_odd.mp hm
    obtain ⟨a, ha⟩ := hodd
    cases p <;> simp only [wordStep, trip, beta, hm, ↓reduceIte]
    · by_cases hk : 2 < k <;> simp [hk]
      · obtain ⟨b, hb⟩ : Odd (3 ^ (k - 3).toNat : ℤ) :=
          Odd.pow ⟨1, rfl⟩
        omega
      · omega
    · by_cases hk : k < 2 <;> simp [hk]
      · obtain ⟨b, hb⟩ : Odd (3 ^ (1 - k).toNat : ℤ) :=
          Odd.pow ⟨1, rfl⟩
        omega
      · omega

/-- Word affine form: `2 ^ len * x' = 3 ^ A * x + c`. -/
theorem runWord_affine (w : List Bool) (s : ℤ × ℤ) :
    ∃ c : ℤ, 2 ^ w.length * (runWord w s).2
      = 3 ^ tripSum w s * s.2 + c := by
  induction w generalizing s with
  | nil => exact ⟨0, by simp [runWord, tripSum]⟩
  | cons p w ih =>
    obtain ⟨c, hc⟩ := ih (wordStep p s)
    refine ⟨3 ^ tripSum w (wordStep p s) * beta p s + 2 * c, ?_⟩
    have hstep := two_mul_wordStep_snd p s
    simp only [List.length_cons, runWord, tripSum, pow_succ]
    have hpow : (3 : ℤ) ^ (trip p s + tripSum w (wordStep p s))
        = 3 ^ tripSum w (wordStep p s) * 3 ^ trip p s := by
      rw [pow_add]; ring
    rw [hpow]
    linear_combination 2 * hc
      + 3 ^ tripSum w (wordStep p s) * hstep

/-- A word run is a `ReachIn` of the word length. -/
theorem reachIn_runWord (w : List Bool) (s : ℤ × ℤ) :
    ReachIn w.length s (runWord w s) := by
  induction w generalizing s with
  | nil => simpa [runWord] using ReachIn.refl s
  | cons p w ih =>
    simp only [List.length_cons, runWord]
    exact ReachIn.step (step_wordStep p s) (ih (wordStep p s))

/-- Residue lifting, general-state form: starts with the same
`k` and coordinates congruent mod `2 ^ (len + 1)` give the same
final `k`, the same trip sum, and final coordinates congruent
mod 2. -/
theorem runWord_lift_gen (w : List Bool) (s t : ℤ × ℤ)
    (hk : s.1 = t.1)
    (h : s.2 ≡ t.2 [ZMOD 2 ^ (w.length + 1)]) :
    (runWord w s).1 = (runWord w t).1
      ∧ tripSum w s = tripSum w t
      ∧ (runWord w s).2 ≡ (runWord w t).2 [ZMOD 2] := by
  induction w generalizing s t with
  | nil =>
    refine ⟨hk, rfl, ?_⟩
    simp only [List.length_nil, zero_add, pow_one] at h
    simpa [runWord] using h
  | cons p w ih =>
    obtain ⟨k, m⟩ := s
    obtain ⟨k', n⟩ := t
    simp only [] at hk
    subst hk
    have hmod2 : m ≡ n [ZMOD 2] := by
      apply Int.ModEq.of_dvd _ h
      simp only [List.length_cons]
      exact ⟨2 ^ (w.length + 1), by ring⟩
    have hpar : Even m ↔ Even n := by
      rw [Int.even_iff, Int.even_iff]
      have h2 : m % 2 = n % 2 := hmod2
      omega
    have hstep1 : (wordStep p (k, m)).1 = (wordStep p (k, n)).1 := by
      by_cases hm : Even m
      · have hn : Even n := hpar.mp hm
        cases p <;> simp [wordStep, hm, hn]
      · have hn : ¬ Even n := fun hn => hm (hpar.mpr hn)
        cases p <;> simp only [wordStep, hm, hn, ↓reduceIte]
        · by_cases hk2 : 2 < k <;> simp [hk2]
        · by_cases hk2 : k < 2 <;> simp [hk2]
    have htrip : trip p (k, m) = trip p (k, n) := by
      by_cases hm : Even m
      · have hn : Even n := hpar.mp hm
        cases p <;> simp [trip, hm, hn]
      · have hn : ¬ Even n := fun hn => hm (hpar.mpr hn)
        cases p <;> simp only [trip, hm, hn, ↓reduceIte]
    have hbeta : beta p (k, m) = beta p (k, n) := by
      by_cases hm : Even m
      · have hn : Even n := hpar.mp hm
        cases p <;> simp [beta, hm, hn]
      · have hn : ¬ Even n := fun hn => hm (hpar.mpr hn)
        cases p <;> simp only [beta, hm, hn, ↓reduceIte]
    have hcong : (wordStep p (k, m)).2
        ≡ (wordStep p (k, n)).2 [ZMOD 2 ^ (w.length + 1)] := by
      rw [Int.modEq_iff_dvd] at h ⊢
      obtain ⟨d, hd⟩ := h
      refine ⟨3 ^ trip p (k, m) * d, ?_⟩
      have e1 := two_mul_wordStep_snd p (k, m)
      have e2 := two_mul_wordStep_snd p (k, n)
      simp only [List.length_cons] at hd
      have hpow : (2 : ℤ) ^ (w.length + 1 + 1)
          = 2 * 2 ^ (w.length + 1) := by ring
      rw [hpow] at hd
      rw [← htrip, ← hbeta] at e2
      have key : 2 * ((wordStep p (k, n)).2 - (wordStep p (k, m)).2)
          = 2 * (2 ^ (w.length + 1)
            * (3 ^ trip p (k, m) * d)) := by
        linear_combination e2 - e1
          + 3 ^ trip p (k, m) * hd
      omega
    obtain ⟨h1, h2, h3⟩ := ih (wordStep p (k, m))
      (wordStep p (k, n)) hstep1 hcong
    exact ⟨h1, by simp only [tripSum, htrip, h2], h3⟩

/-- Residue lifting at fixed starting `k`. -/
theorem runWord_lift (w : List Bool) (k m n : ℤ)
    (h : m ≡ n [ZMOD 2 ^ (w.length + 1)]) :
    (runWord w (k, m)).1 = (runWord w (k, n)).1
      ∧ tripSum w (k, m) = tripSum w (k, n)
      ∧ (runWord w (k, m)).2 ≡ (runWord w (k, n)).2 [ZMOD 2] :=
  runWord_lift_gen w (k, m) (k, n) rfl h

/-- Length-19 / mod-`2 ^ 20` transfer: a word ending at `(2, odd)`
from residue `a` does the same, with the same trip sum, from
every `m ≡ a` mod `2 ^ 20`.  The existence of such a word with
trip sum `<= 5` for every odd `a` is the stage-2 finite check,
not proved here. -/
theorem block19_transfer {w : List Bool} (hw : w.length = 19)
    {a a' m : ℤ} (ha : runWord w (2, a) = (2, a')) (ha' : Odd a')
    (h : m ≡ a [ZMOD 2 ^ 20]) :
    ∃ m' : ℤ, runWord w (2, m) = (2, m') ∧ Odd m'
      ∧ tripSum w (2, m) = tripSum w (2, a)
      ∧ ∃ c : ℤ, 2 ^ 19 * m'
          = 3 ^ tripSum w (2, m) * m + c := by
  have h' : m ≡ a [ZMOD 2 ^ (w.length + 1)] := by
    have hpow : (2 : ℤ) ^ (w.length + 1) = 2 ^ 20 := by
      rw [hw]
    rw [hpow]
    exact h
  obtain ⟨h1, h2, h3⟩ := runWord_lift w 2 m a h'
  refine ⟨(runWord w (2, m)).2, ?_, ?_, h2, ?_⟩
  · rw [ha] at h1
    simp only [] at h1
    exact Prod.ext h1 rfl
  · rw [ha] at h3
    have hmod : (runWord w (2, m)).2 % 2 = a' % 2 := h3
    rw [Int.odd_iff] at ha' ⊢
    omega
  · obtain ⟨c, hc⟩ := runWord_affine w (2, m)
    exact ⟨c, by rw [hw] at hc; exact hc⟩

#print axioms step_wordStep
#print axioms two_mul_wordStep_snd
#print axioms runWord_affine
#print axioms reachIn_runWord
#print axioms runWord_lift
#print axioms block19_transfer

end CollatzConjecture.LookaheadBlockBridge
