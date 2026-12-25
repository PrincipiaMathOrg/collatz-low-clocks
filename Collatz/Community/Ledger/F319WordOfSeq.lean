import Mathlib
import Collatz.Community.Ledger.F319GminTable

/-!
[lean-h] Stage4 draft (DO NOT SUBMIT until F319GminTable
lands): witness position sequence -> word bridge.
A nondecreasing sequence with entries <= 4 is the even
positions of an explicit word with the same evens count,
and correct-model feasibility transfers seq -> word.
Combined with gmin_lower_d* / gmin_witness_d* this gives
gmin(d) as a word minimum.  Step-on-S/Gamma NOT
established; ancestor representation remains caller
obligation.
-/

namespace CollatzConjecture.F319WordOfSeq

open CollatzConjecture.F319ConcreteWord
open CollatzConjecture.F319PRecurrence
open CollatzConjecture.F319GminCert
open CollatzConjecture.F319GminTable

/-- Word with even positions `L`, odd count starting
at `b`: pad odds up to each position, then an even. -/
def wordOfSeqFrom (b : ℕ) : List ℕ → List Bool
  | [] => []
  | x :: L =>
      List.replicate (x - b) true
        ++ false :: wordOfSeqFrom x L

def wordOfSeq (L : List ℕ) : List Bool :=
  wordOfSeqFrom 0 L

theorem evens_replicate_true (k : ℕ) :
    evens (List.replicate k true) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, evens, ih]

theorem evens_wordOfSeqFrom (b : ℕ) (L : List ℕ) :
    evens (wordOfSeqFrom b L) = L.length := by
  induction L generalizing b with
  | nil => rfl
  | cons x L ih =>
    simp only [wordOfSeqFrom, List.length_cons]
    rw [evens_append, evens_replicate_true]
    simp [evens, ih]

theorem evenPosFrom_replicate_true_append (k b : ℕ)
    (W : List Bool) :
    evenPosFrom b (List.replicate k true ++ W)
      = evenPosFrom (b + k) W := by
  induction k generalizing b with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ]
    simp only [List.cons_append, evenPosFrom]
    have h := ih (b := b + 1)
    rw [h, show b + 1 + k = b + (k + 1) by omega]

theorem evenPositions_wordOfSeq (L : List ℕ)
    (hpair : L.Pairwise (· ≤ ·)) :
    evenPositions (wordOfSeq L) = L := by
  have key : ∀ (b : ℕ) (L : List ℕ),
      L.Pairwise (· ≤ ·) → (∀ x ∈ L, b ≤ x) →
      evenPosFrom b (wordOfSeqFrom b L) = L := by
    intro b L
    induction L generalizing b with
    | nil => intro _ _; rfl
    | cons x L ih =>
      intro hpair hb
      rw [List.pairwise_cons] at hpair
      have hbx : b ≤ x := hb x (by simp)
      have htail : ∀ y ∈ L, x ≤ y := hpair.1
      simp only [wordOfSeqFrom]
      rw [evenPosFrom_replicate_true_append]
      have hbx' : b + (x - b) = x := by omega
      rw [hbx']
      simp only [evenPosFrom]
      rw [ih (b := x) hpair.2 htail]
  exact key 0 L hpair (fun x _ => Nat.zero_le x)

theorem feasibleWordC_wordOfSeq {d : ℕ} {L : List ℕ}
    (hpair : L.Pairwise (· ≤ ·))
    (hle : ∀ x ∈ L, x ≤ 4)
    (hfeas : FeasibleSeqC (zcellC d) (targetC d) L) :
    FeasibleWordC (zcellC d) (targetC d) (wordOfSeq L)
      ∧ evens (wordOfSeq L) = L.length := by
  obtain ⟨hres, hpart⟩ := hfeas
  have hfilter : L.filter (· < 5) = L := by
    apply List.filter_eq_self.mpr
    intro x hx
    have h4 := hle x hx
    simp [show x < 5 by omega]
  refine ⟨⟨?_, ?_⟩, evens_wordOfSeqFrom 0 L⟩
  · have hpos : evenPosFrom 0 (wordOfSeq L) = L :=
      evenPositions_wordOfSeq L hpair
    have h := residueFrom_eq_seq_filter (wordOfSeq L)
      (b := 0) (i := 0)
    rw [hpos, hfilter] at h
    rw [h]
    exact hres
  · intro c hc
    have hpos : evenPosFrom 0 (wordOfSeq L) = L :=
      evenPositions_wordOfSeq L hpair
    have h := partialFrom_eq_seq_filter c hc (wordOfSeq L)
      (b := 0) (i := 0)
    rw [hpos, hfilter] at h
    rw [h]
    exact hpart c hc

end CollatzConjecture.F319WordOfSeq
