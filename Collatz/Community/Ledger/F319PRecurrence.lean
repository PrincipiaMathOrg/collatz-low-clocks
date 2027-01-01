import Mathlib
import Collatz.Community.Ledger.F319ConcreteWord

/-!
[lean-h] Stage2 draft (DO NOT SUBMIT until F319ConcreteWord
lands): correct P-recurrence for f319 ancestor words.
Sequential: odd P -> 2P, even P -> 2P + 3^b (b = odds so
far).  Hence an even contributes 3^b * 2^(suffix length),
and r = P / 2^a has term 3^b / 2^(b + evens_before + 1),
NOT 3^b / 2^(b+1) (risk note n-ed7d1293e4).
Step-on-S/Gamma NOT established.
-/

namespace CollatzConjecture.F319PRecurrence

open CollatzConjecture.F319ConcreteWord

/-- Final P for a word, odd count starting at b.
Head recursion: odd first letter leaves P=0 for the rest;
even first letter contributes 3^b doubled by every later
letter, plus the rest. -/
def pvalFrom : ℕ → List Bool → ℕ
  | _, [] => 0
  | b, true :: W => pvalFrom (b + 1) W
  | b, false :: W => 2 ^ W.length * 3 ^ b + pvalFrom b W

def pval (W : List Bool) : ℕ := pvalFrom 0 W

/-- Even data: (odd count before, suffix length after). -/
def evenDataFrom : ℕ → List Bool → List (ℕ × ℕ)
  | _, [] => []
  | b, true :: W => evenDataFrom (b + 1) W
  | b, false :: W => (b, W.length) :: evenDataFrom b W

theorem pvalFrom_eq_sum (b : ℕ) (W : List Bool) :
    pvalFrom b W
      = ((evenDataFrom b W).map
          (fun p => 3 ^ p.1 * 2 ^ p.2)).sum := by
  induction W generalizing b with
  | nil => rfl
  | cons a W ih =>
    cases a with
    | true => simpa [pvalFrom, evenDataFrom] using ih (b := b + 1)
    | false =>
      simp only [pvalFrom, evenDataFrom, List.map_cons,
        List.sum_cons]
      rw [ih]
      ring

theorem evenDataFrom_length (b : ℕ) (W : List Bool) :
    (evenDataFrom b W).length = evens W := by
  induction W generalizing b with
  | nil => rfl
  | cons a W ih =>
    cases a <;> simp [evenDataFrom, evens, ih]

theorem pvalFrom_append_replicate_true (b : ℕ)
    (W : List Bool) (k : ℕ) :
    pvalFrom b (W ++ List.replicate k true)
      = 2 ^ k * pvalFrom b W := by
  induction W generalizing b with
  | nil =>
    simp only [List.nil_append]
    induction k generalizing b with
    | zero => simp [pvalFrom]
    | succ k ih =>
      rw [List.replicate_succ]
      show pvalFrom (b + 1) (List.replicate k true) = _
      rw [ih]
      simp [pvalFrom]
  | cons a W ih =>
    cases a with
    | true => simpa [pvalFrom] using ih (b := b + 1)
    | false =>
      simp only [List.cons_append, pvalFrom, List.length_append,
        List.length_replicate]
      rw [ih, pow_add]
      ring

/-- The first components of the even data are exactly the
Stage1 even positions: the bridge between the P-sum and
the position-list feasibility of F319ConcreteWord. -/
theorem evenDataFrom_map_fst (b : ℕ) (W : List Bool) :
    (evenDataFrom b W).map Prod.fst = evenPosFrom b W := by
  induction W generalizing b with
  | nil => rfl
  | cons a W ih =>
    cases a with
    | true =>
      simpa [evenDataFrom, evenPosFrom] using ih (b := b + 1)
    | false =>
      simp only [evenDataFrom, evenPosFrom, List.map_cons]
      rw [ih]

theorem evenData_map_fst (W : List Bool) :
    (evenDataFrom 0 W).map Prod.fst = evenPositions W :=
  evenDataFrom_map_fst 0 W

theorem odds_append (W V : List Bool) :
    odds (W ++ V) = odds W + odds V := by
  induction W with
  | nil => simp [odds]
  | cons a W ih => cases a <;> simp [odds, ih] <;> omega

theorem evens_append (W V : List Bool) :
    evens (W ++ V) = evens W + evens V := by
  induction W with
  | nil => simp [evens]
  | cons a W ih => cases a <;> simp [evens, ih] <;> omega

theorem odds_add_evens (W : List Bool) :
    odds W + evens W = W.length := by
  induction W with
  | nil => rfl
  | cons a W ih => cases a <;> simp [odds, evens] <;> omega

/-- Append composition: the second word's contributions are
unchanged, the first word's are doubled once per letter of
the second, and the odd count carries over.  This is the
splitting lemma a consumer needs to assemble P over word
segments; `pvalFrom_append_replicate_true` is the special
case `V = replicate k true` (where the second term is 0). -/
theorem pvalFrom_append (b : ℕ) (W V : List Bool) :
    pvalFrom b (W ++ V)
      = 2 ^ V.length * pvalFrom b W
        + pvalFrom (b + odds W) V := by
  induction W generalizing b with
  | nil => simp [pvalFrom, odds]
  | cons a W ih =>
    cases a with
    | true =>
      have h := ih (b := b + 1)
      have hodd : b + odds (true :: W) = (b + 1) + odds W := by
        simp only [odds]; omega
      simp only [List.cons_append, pvalFrom]
      rw [h, hodd]
    | false =>
      have h := ih (b := b)
      have hodd : odds (false :: W) = odds W := rfl
      simp only [List.cons_append, pvalFrom,
        List.length_append]
      rw [h, hodd, pow_add]
      ring

/-- Correct required-residue term: an even letter at
odd-count `b` with `i` evens before it contributes
`3^b * 2^-(b+i+1)`, not `3^b * 2^-(b+1)` (the Stage1
`term`, under which the paper `gmin` table is false:
d=8 has a feasible list of length 4, paper 9; d=14
length 2, paper 7).  With `termC`, exact search over
nondecreasing sequences in `{0,1,2,3,4}` reproduces
the paper `gmin(d)` for every even `d = 0..20`
(audit/lean-h-ba63-gmin-correct.py).  Sortedness is
essential: unrestricted sequences give smaller minima. -/
def termC (m b i : ℕ) : ZMod (3 ^ m) :=
  (3 : ZMod (3 ^ m)) ^ b
    * ((2 : ZMod (3 ^ m))⁻¹) ^ (b + i + 1)

theorem termC_eq_zero_of_le {m b i : ℕ} (h : m ≤ b) :
    termC m b i = 0 := by
  obtain ⟨k, rfl⟩ := exists_add_of_le h
  unfold termC
  rw [pow_add]
  have e : (3 : ZMod (3 ^ m)) ^ m = 0 := by
    have e2 : (3 : ZMod (3 ^ m)) ^ m
        = ((3 ^ m : ℕ) : ZMod (3 ^ m)) := by
      push_cast
      ring
    rw [e2, ZMod.natCast_self]
  rw [e, zero_mul, zero_mul]

/-- Correct residue of a word, odd count starting at
`b`, evens-before count starting at `i`. -/
def residueFrom (b i : ℕ) : List Bool → ZMod (3 ^ 5)
  | [] => 0
  | true :: W => residueFrom (b + 1) i W
  | false :: W => termC 5 b i + residueFrom b (i + 1) W

/-- Correct partial residue at level `c`, mod `3^(c+1)`:
evens with odd-count `<= c` contribute. -/
def partialFrom (c b i : ℕ) : List Bool → ZMod (3 ^ (c + 1))
  | [] => 0
  | true :: W => partialFrom c (b + 1) i W
  | false :: W =>
      (if b ≤ c then termC (c + 1) b i else 0)
        + partialFrom c b (i + 1) W

/-- Correct residue of a position sequence, evens-before
count starting at `i` (sequence order is word order). -/
def residueSeqFrom (i : ℕ) : List ℕ → ZMod (3 ^ 5)
  | [] => 0
  | b :: L => termC 5 b i + residueSeqFrom (i + 1) L

def partialSeqFrom (c i : ℕ) : List ℕ → ZMod (3 ^ (c + 1))
  | [] => 0
  | b :: L =>
      (if b ≤ c then termC (c + 1) b i else 0)
        + partialSeqFrom c (i + 1) L

/-- Feasibility of a position sequence in the correct
model.  The finite `gmin` check ranges over
nondecreasing such sequences with entries `<= 4`. -/
def FeasibleSeqC (zcell : ZMod (3 ^ 5))
    (target : (c : ℕ) → ZMod (3 ^ (c + 1)))
    (L : List ℕ) : Prop :=
  residueSeqFrom 0 L = zcell
    ∧ ∀ c < 4, partialSeqFrom c 0 L = target c

/-- Feasibility of a word in the correct model. -/
def FeasibleWordC (zcell : ZMod (3 ^ 5))
    (target : (c : ℕ) → ZMod (3 ^ (c + 1)))
    (W : List Bool) : Prop :=
  residueFrom 0 0 W = zcell
    ∧ ∀ c < 4, partialFrom c 0 0 W = target c

theorem residueFrom_eq_zero_of_ge (W : List Bool) :
    ∀ {b i : ℕ}, 5 ≤ b → residueFrom b i W = 0 := by
  induction W with
  | nil => intro b i h; rfl
  | cons a W ih =>
    intro b i h
    cases a with
    | true =>
      simp only [residueFrom]
      exact ih (by omega)
    | false =>
      simp [residueFrom, termC_eq_zero_of_le h, ih h]

theorem partialFrom_eq_zero_of_gt (c : ℕ) (W : List Bool) :
    ∀ {b i : ℕ}, c < b → partialFrom c b i W = 0 := by
  induction W with
  | nil => intro b i h; rfl
  | cons a W ih =>
    intro b i h
    cases a with
    | true =>
      simp only [partialFrom]
      exact ih (by omega)
    | false =>
      simp [partialFrom, ih h, show ¬ b ≤ c by omega]

theorem filter_evenPosFrom_eq_nil_of_ge (W : List Bool) :
    ∀ {b : ℕ}, 5 ≤ b →
      (evenPosFrom b W).filter (· < 5) = [] := by
  induction W with
  | nil => intro b h; rfl
  | cons a W ih =>
    intro b h
    cases a with
    | true => exact ih (by omega)
    | false =>
      rw [show evenPosFrom b (false :: W)
            = b :: evenPosFrom b W from rfl,
        List.filter_cons_of_neg (by simp [show ¬ b < 5 by omega])]
      exact ih h

/-- Deleting late evens (`b >= 5`, a suffix of the
position sequence) preserves the correct residue:
indices of surviving evens are unchanged. -/
theorem residueFrom_eq_seq_filter (W : List Bool) :
    ∀ {b i : ℕ}, residueFrom b i W
      = residueSeqFrom i
          ((evenPosFrom b W).filter (· < 5)) := by
  induction W with
  | nil =>
    intro b i
    simp [residueFrom, residueSeqFrom, evenPosFrom]
  | cons a W ih =>
    intro b i
    cases a with
    | true =>
      simp only [residueFrom, evenPosFrom]
      exact ih
    | false =>
      by_cases hb : b < 5
      · have e2 : (evenPosFrom b (false :: W)).filter (· < 5)
            = b :: (evenPosFrom b W).filter (· < 5) := by
          simp [evenPosFrom, hb]
        rw [e2]
        simp only [residueFrom, residueSeqFrom]
        rw [ih]
      · have h5 : 5 ≤ b := by omega
        rw [residueFrom_eq_zero_of_ge _ h5,
          filter_evenPosFrom_eq_nil_of_ge _ h5]
        rfl

theorem partialFrom_eq_seq_filter (c : ℕ) (hc : c < 4)
    (W : List Bool) :
    ∀ {b i : ℕ}, partialFrom c b i W
      = partialSeqFrom c i
          ((evenPosFrom b W).filter (· < 5)) := by
  induction W with
  | nil =>
    intro b i
    simp [partialFrom, partialSeqFrom, evenPosFrom]
  | cons a W ih =>
    intro b i
    cases a with
    | true =>
      simp only [partialFrom, evenPosFrom]
      exact ih
    | false =>
      by_cases hb : b < 5
      · have e2 : (evenPosFrom b (false :: W)).filter (· < 5)
            = b :: (evenPosFrom b W).filter (· < 5) := by
          simp [evenPosFrom, hb]
        rw [e2]
        simp only [partialFrom, partialSeqFrom]
        rw [ih]
      · rw [partialFrom_eq_zero_of_gt c _ (by omega),
          filter_evenPosFrom_eq_nil_of_ge _ (by omega)]
        rfl

theorem evenPosFrom_pairwise (W : List Bool) :
    ∀ {b : ℕ}, (evenPosFrom b W).Pairwise (· ≤ ·)
      ∧ ∀ x ∈ evenPosFrom b W, b ≤ x := by
  induction W with
  | nil =>
    intro b
    exact ⟨List.Pairwise.nil, by simp [evenPosFrom]⟩
  | cons a W ih =>
    intro b
    cases a with
    | true =>
      obtain ⟨hp, hb⟩ := ih (b := b + 1)
      exact ⟨hp, fun x hx =>
        le_trans (by omega) (hb x hx)⟩
    | false =>
      obtain ⟨hp, hb⟩ := ih (b := b)
      refine ⟨?_, ?_⟩
      · show (b :: evenPosFrom b W).Pairwise (· ≤ ·)
        rw [List.pairwise_cons]
        exact ⟨hb, hp⟩
      · intro x hx
        simp only [evenPosFrom, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact le_rfl
        · exact hb x hx

theorem pairwise_filter_lt_five (L : List ℕ)
    (h : L.Pairwise (· ≤ ·)) :
    (L.filter (· < 5)).Pairwise (· ≤ ·) := by
  induction L with
  | nil => exact h
  | cons a L ih =>
    rw [List.pairwise_cons] at h
    by_cases ha : a < 5
    · rw [List.filter_cons_of_pos (by simp [ha]), List.pairwise_cons]
      exact ⟨fun x hx => h.1 x (List.mem_filter.mp hx).1,
        ih h.2⟩
    · rw [List.filter_cons_of_neg (by simp [ha])]
      exact ih h.2

/-- Correct-model `gmin` finite reduction: if no
nondecreasing position sequence in `{0,1,2,3,4}` of
length `< g` is feasible, then no word with fewer
than `g` evens is feasible.  This replaces the Stage1
`gmin_lower_bound`, whose `term` does not reproduce
the paper table. -/
theorem gmin_lower_bound_C {zcell : ZMod (3 ^ 5)}
    {target : (c : ℕ) → ZMod (3 ^ (c + 1))} {g : ℕ}
    (hfin : ∀ L : List ℕ, L.Pairwise (· ≤ ·) →
      (∀ b ∈ L, b ≤ 4) → L.length < g →
      ¬ FeasibleSeqC zcell target L)
    {W : List Bool} (hW : evens W < g) :
    ¬ FeasibleWordC zcell target W := by
  intro hfeas
  obtain ⟨hres, hpart⟩ := hfeas
  apply hfin ((evenPositions W).filter (· < 5))
  · exact pairwise_filter_lt_five _
      (evenPosFrom_pairwise W (b := 0)).1
  · intro b hb
    have hb5 : b < 5 :=
      of_decide_eq_true (List.mem_filter.mp hb).2
    omega
  · have hlen : ((evenPositions W).filter (· < 5)).length
        ≤ evens W := by
      calc ((evenPositions W).filter (· < 5)).length
          ≤ (evenPositions W).length :=
            List.length_filter_le _ _
        _ = evens W := length_evenPositions W
    omega
  · refine ⟨?_, ?_⟩
    · convert hres using 1
      exact (residueFrom_eq_seq_filter W).symm
    · intro c hc
      convert hpart c hc using 1
      exact (partialFrom_eq_seq_filter c hc W).symm

/-- Congruence form of feasibility at the final stage:
some residue r in the cell with 2^a r = P (mod 3^u),
a = length, u = odds.  Intermediate odd divisibility is
a separate caller obligation. -/
def FinalCongruence (zcell : ZMod (3 ^ 5)) (W : List Bool) : Prop :=
  ∃ r : ℕ, (r : ZMod (3 ^ 5)) = zcell
    ∧ (2 ^ W.length * r : ZMod (3 ^ odds W))
        = (pval W : ZMod (3 ^ odds W))

end CollatzConjecture.F319PRecurrence
