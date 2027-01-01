import Mathlib
import Collatz.Community.Ledger.CycleDescentCount

/-! # `m`-cycles as parity words

The literature states cycle results for *`m`-cycles*: cycles whose parity word, read from the
start of an odd run, is `1^{k₁} 0^{l₁} … 1^{k_m} 0^{l_m}` with all runs nonempty (Steiner's
circuits are `m = 1`; Simons–de Weger 2005 treat `m ≤ 68`). The ledger counts *descents*
(`CycleDescents.descents`). This file joins the two:

* `descents_blockWord`: an orbit segment with parity word `1^{k₁} 0^{l₁} … 1^{k_m} 0^{l_m}` has
  exactly `m` descents;
* `no_m_cycle_of_descent_bound`: a lower bound `N` for the descents of every nontrivial cycle
  excludes nontrivial `m`-cycles with `m < N`, in the parity-word form;
* `no_m_cycle_le_thirteen`: there is no nontrivial `m`-cycle with `m ≤ 13` (unconditional, from
  `CycleDescents.fourteen_le_descents`);
* `steiner_circuit`: Steiner's theorem (1977) in its usual form: a cycle that is one run of odd
  points followed by one run of even points is the cycle of `1`.

`parityWord` and `blockWord` are the standard encodings (`true` = odd).
-/

namespace CollatzConjecture.MCycleWords

open CollatzConjecture CycleDescents

/-- The first `L` parities of the shortcut orbit of `x` (`true` = odd). -/
def parityWord (x L : ℕ) : List Bool :=
  (List.range L).map fun i => !decide (Even (shortcutStep^[i] x))

/-- The parity word `1^{k₁} 0^{l₁} … 1^{k_m} 0^{l_m}` with run lengths `ks`, `ls`. -/
def blockWord (ks ls : List ℕ) : List Bool :=
  (List.zipWith (fun k l => List.replicate k true ++ List.replicate l false) ks ls).flatten

theorem parityWord_succ (x L : ℕ) :
    parityWord x (L + 1) = (!decide (Even x)) :: parityWord (shortcutStep x) L := by
  unfold parityWord
  first
    | (rw [List.range_succ_eq_map, List.map_cons, List.map_map]; rfl)
    | simp [List.range_succ_eq_map, Function.comp_def, Function.iterate_succ_apply]

theorem blockWord_cons (k l : ℕ) (ks ls : List ℕ) :
    blockWord (k :: ks) (l :: ls) =
      List.replicate k true ++ (List.replicate l false ++ blockWord ks ls) := by
  simp only [blockWord, List.zipWith_cons_cons, List.flatten_cons, List.append_assoc]

/-- A parity word starting with `k` ones: the first `k` points are odd. -/
theorem odd_prefix : ∀ (k x L : ℕ) (t : List Bool),
    parityWord x (k + L) = List.replicate k true ++ t →
    (∀ i < k, shortcutStep^[i] x % 2 = 1) ∧ parityWord (shortcutStep^[k] x) L = t := by
  intro k
  induction k with
  | zero =>
    intro x L t h
    rw [Nat.zero_add, List.replicate_zero, List.nil_append] at h
    exact ⟨fun i hi => absurd hi (Nat.not_lt_zero i), h⟩
  | succ k ih =>
    intro x L t h
    have e : k + 1 + L = (k + L) + 1 := by omega
    rw [e, parityWord_succ, List.replicate_succ, List.cons_append, List.cons.injEq] at h
    obtain ⟨hhead, htail⟩ := h
    obtain ⟨h1, h2⟩ := ih (shortcutStep x) L t htail
    have hx : x % 2 = 1 := by
      by_cases he : Even x
      · simp [he] at hhead
      · rw [Nat.even_iff] at he
        omega
    refine ⟨fun i hi => ?_, h2⟩
    cases i with
    | zero => exact hx
    | succ i => exact h1 i (by omega)

/-- A parity word starting with `l` zeros: the first `l` points are even. -/
theorem even_prefix : ∀ (l x L : ℕ) (t : List Bool),
    parityWord x (l + L) = List.replicate l false ++ t →
    (∀ i < l, shortcutStep^[i] x % 2 = 0) ∧ parityWord (shortcutStep^[l] x) L = t := by
  intro l
  induction l with
  | zero =>
    intro x L t h
    rw [Nat.zero_add, List.replicate_zero, List.nil_append] at h
    exact ⟨fun i hi => absurd hi (Nat.not_lt_zero i), h⟩
  | succ l ih =>
    intro x L t h
    have e : l + 1 + L = (l + L) + 1 := by omega
    rw [e, parityWord_succ, List.replicate_succ, List.cons_append, List.cons.injEq] at h
    obtain ⟨hhead, htail⟩ := h
    obtain ⟨h1, h2⟩ := ih (shortcutStep x) L t htail
    have hx : x % 2 = 0 := by
      by_cases he : Even x
      · exact Nat.even_iff.1 he
      · simp [he] at hhead
    refine ⟨fun i hi => ?_, h2⟩
    cases i with
    | zero => exact hx
    | succ i => exact h1 i (by omega)

/-- The first block of a block word. -/
theorem first_block {x k l : ℕ} {ks ls : List ℕ}
    (hword : parityWord x ((k :: ks).sum + (l :: ls).sum) = blockWord (k :: ks) (l :: ls)) :
    (∀ i < k, shortcutStep^[i] x % 2 = 1) ∧
      (∀ i < l, shortcutStep^[i] (shortcutStep^[k] x) % 2 = 0) ∧
      parityWord (shortcutStep^[l] (shortcutStep^[k] x)) (ks.sum + ls.sum) =
        blockWord ks ls := by
  have esum : (k :: ks).sum + (l :: ls).sum = k + (l + (ks.sum + ls.sum)) := by
    simp only [List.sum_cons]
    omega
  rw [esum, blockWord_cons] at hword
  obtain ⟨hodd, hword1⟩ := odd_prefix k x _ _ hword
  obtain ⟨hev, hword2⟩ := even_prefix l _ _ _ hword1
  exact ⟨hodd, hev, hword2⟩

/-- A run of `k ≥ 1` odd points followed by an even point has exactly one descent. -/
theorem descents_odd_run : ∀ (k x : ℕ), 0 < k → (∀ i < k, shortcutStep^[i] x % 2 = 1) →
    shortcutStep^[k] x % 2 = 0 → descents k x = 1 := by
  intro k
  induction k with
  | zero => intro x h; omega
  | succ k ih =>
    intro x _ hodd hev
    have hx : x % 2 = 1 := hodd 0 (by omega)
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hT : shortcutStep x % 2 = 0 := hev
      have h1 : (if x % 2 = 1 ∧ shortcutStep x % 2 = 0 then 1 else 0) = 1 := if_pos ⟨hx, hT⟩
      show (if x % 2 = 1 ∧ shortcutStep x % 2 = 0 then 1 else 0) +
        descents 0 (shortcutStep x) = 1
      rw [h1]
      rfl
    · have hT : shortcutStep x % 2 = 1 := hodd 1 (by omega)
      have ih' := ih (shortcutStep x) hk (fun i hi => hodd (i + 1) (by omega)) hev
      have hneg : ¬(x % 2 = 1 ∧ shortcutStep x % 2 = 0) := fun h => by
        have h' := h.2
        omega
      have h0 : (if x % 2 = 1 ∧ shortcutStep x % 2 = 0 then 1 else 0) = 0 := if_neg hneg
      show (if x % 2 = 1 ∧ shortcutStep x % 2 = 0 then 1 else 0) +
        descents k (shortcutStep x) = 1
      calc (if x % 2 = 1 ∧ shortcutStep x % 2 = 0 then 1 else 0) + descents k (shortcutStep x)
          = 0 + 1 := by rw [h0, ih']
        _ = 1 := rfl

/-- **Descents of a block word.** An orbit segment with parity word
`1^{k₁} 0^{l₁} … 1^{k_m} 0^{l_m}` (all runs nonempty) has exactly `m` descents. -/
theorem descents_blockWord : ∀ (ks ls : List ℕ) (x : ℕ), ks.length = ls.length →
    (∀ k ∈ ks, 0 < k) → (∀ l ∈ ls, 0 < l) →
    parityWord x (ks.sum + ls.sum) = blockWord ks ls →
    descents (ks.sum + ls.sum) x = ks.length := by
  intro ks
  induction ks with
  | nil =>
    intro ls x hlen _ _ _
    cases ls with
    | nil => simp [descents]
    | cons l ls => simp at hlen
  | cons k ks ih =>
    intro ls x hlen hk hl hword
    cases ls with
    | nil => simp at hlen
    | cons l ls =>
      have hk0 : 0 < k := hk k (by simp)
      have hl0 : 0 < l := hl l (by simp)
      have hlen' : ks.length = ls.length := by simpa using hlen
      have hk' : ∀ a ∈ ks, 0 < a := fun a ha => hk a (List.mem_cons_of_mem _ ha)
      have hl' : ∀ a ∈ ls, 0 < a := fun a ha => hl a (List.mem_cons_of_mem _ ha)
      obtain ⟨hodd, hev, hword2⟩ := first_block hword
      have ih' := ih ls (shortcutStep^[l] (shortcutStep^[k] x)) hlen' hk' hl' hword2
      have hTk : shortcutStep^[k] x % 2 = 0 := hev 0 hl0
      have h1 : descents k x = 1 := descents_odd_run k x hk0 hodd hTk
      have h2 : descents l (shortcutStep^[k] x) = 0 := descents_even_run l _ hev
      have esum : (k :: ks).sum + (l :: ls).sum = k + (l + (ks.sum + ls.sum)) := by
        simp only [List.sum_cons]
        omega
      rw [esum, descents_add, descents_add, h1, h2, ih', List.length_cons]
      omega

/-- A nonempty block word starts at an odd point and has positive length. -/
theorem odd_of_blockWord {x : ℕ} {ks ls : List ℕ} (hlen : ks.length = ls.length)
    (hm : 1 ≤ ks.length) (hk : ∀ k ∈ ks, 0 < k)
    (hword : parityWord x (ks.sum + ls.sum) = blockWord ks ls) :
    x % 2 = 1 ∧ 0 < ks.sum + ls.sum := by
  cases ks with
  | nil => simp at hm
  | cons k ks =>
    cases ls with
    | nil => simp at hlen
    | cons l ls =>
      have hk0 : 0 < k := hk k (by simp)
      obtain ⟨hodd, -, -⟩ := first_block hword
      have hx : x % 2 = 1 := hodd 0 hk0
      refine ⟨hx, ?_⟩
      simp only [List.sum_cons]
      omega

/-- **From descents to `m`-cycles.** If every nontrivial cycle through an odd point has at least
`N` descents, there is no nontrivial `m`-cycle with `m < N`: an `x` whose first
`∑ kᵢ + ∑ lᵢ` parities are `1^{k₁} 0^{l₁} … 1^{k_m} 0^{l_m}` and which returns is `1`. -/
theorem no_m_cycle_of_descent_bound {N : ℕ}
    (hN : ∀ x k : ℕ, x % 2 = 1 → x ≠ 1 → 0 < k → shortcutStep^[k] x = x → N ≤ descents k x)
    (x : ℕ) (ks ls : List ℕ) (hlen : ks.length = ls.length) (hm : 1 ≤ ks.length)
    (hmN : ks.length < N) (hk : ∀ k ∈ ks, 0 < k) (hl : ∀ l ∈ ls, 0 < l)
    (hword : parityWord x (ks.sum + ls.sum) = blockWord ks ls)
    (hcyc : shortcutStep^[ks.sum + ls.sum] x = x) : x = 1 := by
  by_contra hx1
  have hd := descents_blockWord ks ls x hlen hk hl hword
  obtain ⟨hodd, hpos⟩ := odd_of_blockWord hlen hm hk hword
  have h := hN x (ks.sum + ls.sum) hodd hx1 hpos hcyc
  omega

/-- **No nontrivial `m`-cycle with `m ≤ 13`**, in the parity-word form. -/
theorem no_m_cycle_le_thirteen (x : ℕ) (ks ls : List ℕ) (hlen : ks.length = ls.length)
    (hm : 1 ≤ ks.length) (hm13 : ks.length ≤ 13) (hk : ∀ k ∈ ks, 0 < k)
    (hl : ∀ l ∈ ls, 0 < l) (hword : parityWord x (ks.sum + ls.sum) = blockWord ks ls)
    (hcyc : shortcutStep^[ks.sum + ls.sum] x = x) : x = 1 :=
  no_m_cycle_of_descent_bound (N := 14)
    (fun _ _ hx hx1 hk hc => fourteen_le_descents hx hx1 hk hc)
    x ks ls hlen hm (by omega) hk hl hword hcyc

/-- **Steiner 1977.** A cycle consisting of `k ≥ 1` odd points followed by `l ≥ 1` even points
is the cycle of `1`. -/
theorem steiner_circuit (x k l : ℕ) (hk : 0 < k) (hl : 0 < l)
    (hodd : ∀ i < k, ¬ Even (shortcutStep^[i] x))
    (heven : ∀ i, k ≤ i → i < k + l → Even (shortcutStep^[i] x))
    (hcyc : shortcutStep^[k + l] x = x) : x = 1 := by
  by_contra hx1
  have hodd' : ∀ i < k, shortcutStep^[i] x % 2 = 1 := fun i hi => by
    have h := hodd i hi
    rw [Nat.even_iff] at h
    omega
  have heven' : ∀ i < l, shortcutStep^[i] (shortcutStep^[k] x) % 2 = 0 := fun i hi => by
    have h := Nat.even_iff.1 (heven (k + i) (by omega) (by omega))
    rwa [Nat.add_comm, Function.iterate_add_apply] at h
  have hx : x % 2 = 1 := hodd' 0 hk
  have hTk : shortcutStep^[k] x % 2 = 0 := heven' 0 hl
  have h1 : descents k x = 1 := descents_odd_run k x hk hodd' hTk
  have h2 : descents l (shortcutStep^[k] x) = 0 := descents_even_run l _ heven'
  have h14 := fourteen_le_descents hx hx1 (Nat.add_pos_left hk l) hcyc
  rw [descents_add, h1, h2] at h14
  omega

end CollatzConjecture.MCycleWords
