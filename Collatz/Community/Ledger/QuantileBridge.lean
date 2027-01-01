set_option maxRecDepth 10000
/- Quantile (order-statistic) catalogue bridge for
shortcut-invariant predicates.

MedianBridge (n-c15c151a97) gives a median member of a
nonempty catalogue list; ExtremalBridge (n-a19e1ff1d5) gives
count-maximal/minimal members.  This file is the plain finite
order-statistic principle interpolating them: for every rank
`k` below the list length there is a member `p` that is a
`k`-quantile below `M`, i.e. at least `k + 1` catalogues have
covered count `<= count p M` and at least `length - k` have
covered count `>= count p M`.  The counting infrastructure
(`count`, `numLE`, `numGE`, least-threshold) follows
MedianBridge; the quantile statements are new.

* `exists_quantile`: every rank `k < cs.length` is realised
  by a member.  Guarded-40 form included.
* `lt_count_of_numLE_le` / `count_lt_of_numGE_lt`: threshold
  bounds -- if at most `k` counts are `<= A` then every
  `k`-quantile count exceeds `A`, and dually.
* `quantile_zero_min` / `quantile_last_max`: rank `0` is a
  count-minimum and rank `length - 1` a count-maximum, the
  extremal endpoints.
* `full_tail_of_quantile_full`: a full-count `k`-quantile
  means at least `length - k` catalogues are full-count.
* `quantile_short_gap`: a short quantile leaves a concrete
  uncovered residue, with at least `k + 1` catalogues at most
  as covered, hence also short.
* Quantile manufactures no coverage: at `M = 3`, `{1,2}` is
  a rank-1 quantile of `[{0}, {1,2}, {0,1,2}]` and is not
  full (`quantile_not_full`); the empty catalogue is a
  rank-0 quantile of `[{}, {0,1,2}]`
  (`quantile_empty_example`).

Payment assembly `q_of_quantile_full_paid`: a quantile
catalogue that is full below `M`, with its covered classes
paid, pays every parameter, with Guarded (`82 + 576 * u`,
including the 40-class form) and affine Unified-style row
forms.  Exhibiting a concrete catalogue list, a full
quantile, and its class payments remains the work; being a
quantile alone pays nothing.

`Paid B` is the mixed-mode payment disjunction of
MixedCatalogueBridge (arrival / equal-clock merged / helper),
and `hinv` is an explicit binder on every theorem that needs
it (no `variable (inv ...)`).

This is an assembly/interface lemma only.  It exhibits no
catalogue for a concrete Guarded/Unified family, pays no
residue class, does not prove Guarded 40/40 or Unified 40/40,
discharges neither callback, and does not prove Collatz. -/


namespace QuantileBridge

/-- Shortcut Collatz step. -/
def T (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- `iter k n` is the k-fold shortcut iterate. -/
def iter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => T (iter k n)

/-- The comparison statement for a buyer index `B`. -/
def Q (P : Nat → Prop) (B : Nat) : Prop :=
  P B ↔ P (9 * B - 1)

/-- The three catalogue payment modes for one buyer `B`
(as in MixedCatalogueBridge). -/
def Paid (B : Nat) : Prop :=
  ((∃ a : Nat, iter a B = 1) ∧ (∃ b : Nat, iter b (9 * B - 1) = 1)) ∨
  (∃ k : Nat, iter k B = iter k (9 * B - 1)) ∨
  (∃ H a c b d : Nat,
    iter a B = iter c H ∧ iter b (9 * B - 1) = iter d H)

/-- Every parameter of family `f` in residue class `r` mod `M`
is paid. -/
def ClassPaid (f : Nat → Nat) (r M : Nat) : Prop :=
  ∀ u : Nat, u % M = r → Paid (f u)

theorem p_iter {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) (k n : Nat) :
    P n ↔ P (iter k n) := by
  induction k with
  | zero => exact Iff.rfl
  | succ k ih =>
    show P n ↔ P (T (iter k n))
    exact ih.trans (hinv (iter k n))

theorem q_of_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {B : Nat} (h : Paid B) :
    Q P B := by
  rcases h with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ | ⟨k, hk⟩ | ⟨H, a, c, b, d, ha, hb⟩
  · have hb' := p_iter hinv b (9 * B - 1)
    rw [hb] at hb'
    exact (p_iter hinv a B).trans (by rw [ha]; exact hb'.symm)
  · exact (p_iter hinv k B).trans
      (by rw [hk]; exact (p_iter hinv k (9 * B - 1)).symm)
  · have hb' := p_iter hinv b (9 * B - 1)
    rw [hb] at hb'
    exact (p_iter hinv a B).trans
      (by rw [ha]
          exact ((p_iter hinv c H).symm.trans
            ((p_iter hinv d H).trans hb'.symm)))

/-- `count p L` is the number of residues `r < L` with `p r`. -/
def count (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | L + 1 => count p L + (if p L then 1 else 0)

theorem count_le (p : Nat → Bool) (L : Nat) : count p L ≤ L := by
  induction L with
  | zero => exact Nat.zero_le _
  | succ L ih =>
    show count p L + (if p L then 1 else 0) ≤ L + 1
    split <;> omega

theorem count_eq_of_all {p : Nat → Bool} {L : Nat}
    (h : ∀ r : Nat, r < L → p r = true) : count p L = L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    show count p L + (if p L then 1 else 0) = L + 1
    rw [ih (fun r hr => h r (by omega)), h L (by omega)]
    simp

theorem exists_false_of_count_lt {p : Nat → Bool} {L : Nat}
    (h : count p L < L) : ∃ r : Nat, r < L ∧ p r = false := by
  rcases Classical.em (∃ r : Nat, r < L ∧ p r = false) with hex | hex
  · exact hex
  · exfalso
    have hall : ∀ r : Nat, r < L → p r = true := by
      intro r hr
      cases hp : p r with
      | true => rfl
      | false => exact absurd ⟨r, hr, hp⟩ hex
    rw [count_eq_of_all hall] at h
    omega

/-- `numLE M k cs` is the number of catalogues in `cs` whose
covered count below `M` is at most `k`. -/
def numLE (M k : Nat) : List (Nat → Bool) → Nat
  | [] => 0
  | q :: cs => (if count q M ≤ k then 1 else 0) + numLE M k cs

/-- `numGE M k cs` is the number of catalogues in `cs` whose
covered count below `M` is at least `k`. -/
def numGE (M k : Nat) : List (Nat → Bool) → Nat
  | [] => 0
  | q :: cs => (if k ≤ count q M then 1 else 0) + numGE M k cs

theorem numLE_le_length (M k : Nat) :
    ∀ cs : List (Nat → Bool), numLE M k cs ≤ cs.length := by
  intro cs
  induction cs with
  | nil => exact Nat.zero_le _
  | cons a cs ih =>
    show (if count a M ≤ k then 1 else 0) + numLE M k cs ≤
      (a :: cs).length
    simp only [List.length_cons]
    split <;> omega

theorem numGE_le_length (M k : Nat) :
    ∀ cs : List (Nat → Bool), numGE M k cs ≤ cs.length := by
  intro cs
  induction cs with
  | nil => exact Nat.zero_le _
  | cons a cs ih =>
    show (if k ≤ count a M then 1 else 0) + numGE M k cs ≤
      (a :: cs).length
    simp only [List.length_cons]
    split <;> omega

theorem numLE_mono {M k k' : Nat} (h : k ≤ k') :
    ∀ cs : List (Nat → Bool), numLE M k cs ≤ numLE M k' cs := by
  intro cs
  induction cs with
  | nil => exact Nat.zero_le _
  | cons a cs ih =>
    show (if count a M ≤ k then 1 else 0) + numLE M k cs ≤
      (if count a M ≤ k' then 1 else 0) + numLE M k' cs
    by_cases h1 : count a M ≤ k <;>
      by_cases h2 : count a M ≤ k' <;> simp [h1, h2] <;> omega

theorem numGE_antitone {M k k' : Nat} (h : k ≤ k') :
    ∀ cs : List (Nat → Bool), numGE M k' cs ≤ numGE M k cs := by
  intro cs
  induction cs with
  | nil => exact Nat.zero_le _
  | cons a cs ih =>
    show (if k' ≤ count a M then 1 else 0) + numGE M k' cs ≤
      (if k ≤ count a M then 1 else 0) + numGE M k cs
    by_cases h1 : k' ≤ count a M <;>
      by_cases h2 : k ≤ count a M <;> simp [h1, h2] <;> omega

/-- If every catalogue in `cs` has count at most `k` below
`M`, then `numLE M k cs` is the whole list length. -/
theorem numLE_eq_length {M k : Nat} :
    ∀ cs : List (Nat → Bool),
      (∀ q : Nat → Bool, q ∈ cs → count q M ≤ k) →
      numLE M k cs = cs.length := by
  intro cs
  induction cs with
  | nil => intro _; rfl
  | cons a cs ih =>
    intro h
    show (if count a M ≤ k then 1 else 0) + numLE M k cs =
      (a :: cs).length
    rw [if_pos (h a List.mem_cons_self),
      ih (fun q hq => h q (List.mem_cons_of_mem a hq))]
    simp only [List.length_cons]; omega

/-- If every catalogue in `cs` has count at least `k` below
`M`, then `numGE M k cs` is the whole list length. -/
theorem numGE_eq_length {M k : Nat} :
    ∀ cs : List (Nat → Bool),
      (∀ q : Nat → Bool, q ∈ cs → k ≤ count q M) →
      numGE M k cs = cs.length := by
  intro cs
  induction cs with
  | nil => intro _; rfl
  | cons a cs ih =>
    intro h
    show (if k ≤ count a M then 1 else 0) + numGE M k cs =
      (a :: cs).length
    rw [if_pos (h a List.mem_cons_self),
      ih (fun q hq => h q (List.mem_cons_of_mem a hq))]
    simp only [List.length_cons]; omega

/-- Counts at most `k` and counts at least `k + 1` partition
the list. -/
theorem numLE_add_numGE_succ (M k : Nat) :
    ∀ cs : List (Nat → Bool),
      numLE M k cs + numGE M (k + 1) cs = cs.length := by
  intro cs
  induction cs with
  | nil => rfl
  | cons a cs ih =>
    show ((if count a M ≤ k then 1 else 0) + numLE M k cs) +
        ((if k + 1 ≤ count a M then 1 else 0) +
          numGE M (k + 1) cs) = (a :: cs).length
    simp only [List.length_cons]
    by_cases h1 : count a M ≤ k <;>
      by_cases h2 : k + 1 ≤ count a M <;> simp [h1, h2] <;> omega

/-- Below a strict threshold gap the two tallies are disjoint:
counts at most `A` plus counts at least `B`, for `A < B`, is
at most the list length. -/
theorem numLE_add_numGE_le_of_lt {M A B : Nat} (hAB : A < B) :
    ∀ cs : List (Nat → Bool),
      numLE M A cs + numGE M B cs ≤ cs.length := by
  intro cs
  induction cs with
  | nil => exact Nat.zero_le _
  | cons a cs ih =>
    show ((if count a M ≤ A then 1 else 0) + numLE M A cs) +
        ((if B ≤ count a M then 1 else 0) + numGE M B cs) ≤
      (a :: cs).length
    simp only [List.length_cons]
    by_cases h1 : count a M ≤ A <;>
      by_cases h2 : B ≤ count a M <;> simp [h1, h2] <;> omega

/-- If no catalogue in `cs` has count exactly `k + 1` below
`M`, the `numLE` tally does not jump from `k` to `k + 1`. -/
theorem numLE_succ_eq_of_none {M k : Nat} :
    ∀ cs : List (Nat → Bool),
      (∀ q : Nat → Bool, q ∈ cs → count q M ≠ k + 1) →
      numLE M (k + 1) cs = numLE M k cs := by
  intro cs
  induction cs with
  | nil => intro _; rfl
  | cons a cs ih =>
    intro h
    show (if count a M ≤ k + 1 then 1 else 0) +
        numLE M (k + 1) cs =
      (if count a M ≤ k then 1 else 0) + numLE M k cs
    rw [ih (fun q hq => h q (List.mem_cons_of_mem a hq))]
    have ha := h a List.mem_cons_self
    by_cases h1 : count a M ≤ k + 1 <;>
      by_cases h2 : count a M ≤ k <;> simp [h1, h2] <;> omega

/-- A jump of the `numLE` tally from `k` to `k + 1` exhibits
a catalogue of count exactly `k + 1`. -/
theorem exists_mem_count_succ_of_numLE_lt {M k : Nat}
    {cs : List (Nat → Bool)}
    (h : numLE M k cs < numLE M (k + 1) cs) :
    ∃ q : Nat → Bool, q ∈ cs ∧ count q M = k + 1 := by
  rcases Classical.em
      (∃ q : Nat → Bool, q ∈ cs ∧ count q M = k + 1) with
    hex | hex
  · exact hex
  · exfalso
    have hnone : ∀ q : Nat → Bool, q ∈ cs →
        count q M ≠ k + 1 := by
      intro q hq hcount
      exact hex ⟨q, hq, hcount⟩
    rw [numLE_succ_eq_of_none cs hnone] at h
    omega

/-- Least witness below a bound, for an arbitrary predicate. -/
theorem exists_least {P : Nat → Prop} :
    ∀ m : Nat, (∃ j : Nat, j ≤ m ∧ P j) →
      ∃ k : Nat, k ≤ m ∧ P k ∧ ∀ j : Nat, j < k → ¬ P j := by
  intro m
  induction m with
  | zero =>
    rintro ⟨j, hj, hP⟩
    have hj0 : j = 0 := by omega
    subst hj0
    exact ⟨0, Nat.zero_le _, hP, fun j hj => by omega⟩
  | succ m ih =>
    rintro ⟨j, hj, hP⟩
    rcases Classical.em (∃ i : Nat, i ≤ m ∧ P i) with hex | hex
    · rcases ih hex with ⟨k, hk, hPk, hleast⟩
      exact ⟨k, by omega, hPk, hleast⟩
    · have hjm : j = m + 1 := by
        rcases Classical.em (j = m + 1) with hjm | hjm
        · exact hjm
        · exact absurd ⟨j, by omega, hP⟩ hex
      subst hjm
      refine ⟨m + 1, Nat.le_refl _, hP, ?_⟩
      intro i hi hPi
      exact hex ⟨i, by omega, hPi⟩



/-- A member whose count is at most `k` is counted by
`numLE`. -/
theorem one_le_numLE_of_mem {M k : Nat} :
    ∀ cs : List (Nat → Bool), ∀ q : Nat → Bool,
      q ∈ cs → count q M ≤ k → 1 ≤ numLE M k cs := by
  intro cs
  induction cs with
  | nil => intro q hq; cases hq
  | cons a cs ih =>
    intro q hq hcount
    show 1 ≤ (if count a M ≤ k then 1 else 0) + numLE M k cs
    cases hq with
    | head => rw [if_pos hcount]; omega
    | tail _ hq =>
      have := ih q hq hcount
      split <;> omega

/-- A member whose count is at least `k` is counted by
`numGE`. -/
theorem one_le_numGE_of_mem {M k : Nat} :
    ∀ cs : List (Nat → Bool), ∀ q : Nat → Bool,
      q ∈ cs → k ≤ count q M → 1 ≤ numGE M k cs := by
  intro cs
  induction cs with
  | nil => intro q hq; cases hq
  | cons a cs ih =>
    intro q hq hcount
    show 1 ≤ (if k ≤ count a M then 1 else 0) + numGE M k cs
    cases hq with
    | head => rw [if_pos hcount]; omega
    | tail _ hq =>
      have := ih q hq hcount
      split <;> omega

/-- `p` is a rank-`k` quantile catalogue of `cs` below `M`:
at least `k + 1` catalogues have count at most `count p M`
and at least `cs.length - k` have count at least
`count p M`. -/
def Quantile (cs : List (Nat → Bool)) (M k : Nat)
    (p : Nat → Bool) : Prop :=
  p ∈ cs ∧ k < cs.length ∧
    k + 1 ≤ numLE M (count p M) cs ∧
    cs.length - k ≤ numGE M (count p M) cs

/-- **Order-statistic principle**: every rank below the list
length is realised by a quantile member. -/
theorem exists_quantile (cs : List (Nat → Bool)) (M k : Nat)
    (hk : k < cs.length) :
    ∃ p : Nat → Bool, Quantile cs M k p := by
  have hPM : k < numLE M M cs := by
    rw [numLE_eq_length cs (fun q _ => count_le q M)]
    exact hk
  rcases exists_least (P := fun t => k < numLE M t cs)
      M ⟨M, Nat.le_refl _, hPM⟩ with ⟨t, -, hPt, hleast⟩
  cases t with
  | zero =>
    -- More than `k` counts are `<= 0`, so some count is 0.
    have hex : ∃ p : Nat → Bool, p ∈ cs ∧ count p M = 0 := by
      rcases Classical.em
          (∃ p : Nat → Bool, p ∈ cs ∧ count p M = 0) with
        hex | hex
      · exact hex
      · exfalso
        have hnone : ∀ q : Nat → Bool, q ∈ cs →
            count q M ≠ 0 := by
          intro q hq hcount
          exact hex ⟨q, hq, hcount⟩
        have hnum : numLE M 0 cs = 0 := by
          have hpart : numLE M 0 cs + numGE M 1 cs = cs.length :=
            numLE_add_numGE_succ M 0 cs
          have hge : numGE M 1 cs = cs.length :=
            numGE_eq_length cs (fun q hq => by
              have := hnone q hq
              omega)
          omega
        omega
    rcases hex with ⟨p, hp, hcount⟩
    refine ⟨p, hp, hk, ?_, ?_⟩
    · rw [hcount]; omega
    · rw [hcount, numGE_eq_length cs (fun q _ => Nat.zero_le _)]
      omega
  | succ j =>
    have hnotj : ¬ k < numLE M j cs := hleast j (by omega)
    have hjump : numLE M j cs < numLE M (j + 1) cs := by
      omega
    rcases exists_mem_count_succ_of_numLE_lt hjump with
      ⟨p, hp, hcount⟩
    refine ⟨p, hp, hk, ?_, ?_⟩
    · rw [hcount]; omega
    · rw [hcount]
      have hpart := numLE_add_numGE_succ M j cs
      omega

/-- Guarded-40 order-statistic principle. -/
theorem exists_quantile40 (cs : List (Nat → Bool)) (k : Nat)
    (hk : k < cs.length) :
    ∃ p : Nat → Bool, Quantile cs 40 k p :=
  exists_quantile cs 40 k hk

/-- If at most `k` counts are at most `A`, every rank-`k`
quantile count exceeds `A`. -/
theorem lt_count_of_numLE_le {cs : List (Nat → Bool)}
    {M k A : Nat} {p : Nat → Bool}
    (hq : Quantile cs M k p) (hA : numLE M A cs ≤ k) :
    A < count p M := by
  rcases Classical.em (A < count p M) with hlt | hlt
  · exact hlt
  · exfalso
    have hmono := numLE_mono (M := M) (k := count p M)
      (k' := A) (by omega) cs
    have hqLE := hq.2.2.1
    omega

/-- If fewer than `length - k` counts are at least `A`,
every rank-`k` quantile count is below `A`. -/
theorem count_lt_of_numGE_lt {cs : List (Nat → Bool)}
    {M k A : Nat} {p : Nat → Bool}
    (hq : Quantile cs M k p)
    (hA : numGE M A cs < cs.length - k) :
    count p M < A := by
  rcases Classical.em (count p M < A) with hlt | hlt
  · exact hlt
  · exfalso
    have hanti := numGE_antitone (M := M) (k := A)
      (k' := count p M) (by omega) cs
    have hqGE := hq.2.2.2
    omega

/-- Guarded-40 threshold bound, at-most form. -/
theorem lt_count40_of_numLE_le {cs : List (Nat → Bool)}
    {k A : Nat} {p : Nat → Bool}
    (hq : Quantile cs 40 k p) (hA : numLE 40 A cs ≤ k) :
    A < count p 40 :=
  lt_count_of_numLE_le hq hA

/-- Guarded-40 threshold bound, at-least form. -/
theorem count40_lt_of_numGE_lt {cs : List (Nat → Bool)}
    {k A : Nat} {p : Nat → Bool}
    (hq : Quantile cs 40 k p)
    (hA : numGE 40 A cs < cs.length - k) :
    count p 40 < A :=
  count_lt_of_numGE_lt hq hA

/-- Rank `0` is a count-minimum: every catalogue count is at
least the quantile count. -/
theorem quantile_zero_min {cs : List (Nat → Bool)}
    {M : Nat} {p : Nat → Bool} (hq : Quantile cs M 0 p) :
    ∀ q : Nat → Bool, q ∈ cs → count p M ≤ count q M := by
  intro q hqmem
  rcases Classical.em (count p M ≤ count q M) with hle | hle
  · exact hle
  · exfalso
    have hdisj := numLE_add_numGE_le_of_lt (M := M)
      (A := count q M) (B := count p M) (by omega) cs
    have hqGE := hq.2.2.2
    have hmem : 1 ≤ numLE M (count q M) cs :=
      one_le_numLE_of_mem cs q hqmem (Nat.le_refl _)
    omega

/-- Rank `length - 1` is a count-maximum: every catalogue
count is at most the quantile count. -/
theorem quantile_last_max {cs : List (Nat → Bool)}
    {M : Nat} {p : Nat → Bool}
    (hq : Quantile cs M (cs.length - 1) p) :
    ∀ q : Nat → Bool, q ∈ cs → count q M ≤ count p M := by
  intro q hqmem
  rcases Classical.em (count q M ≤ count p M) with hle | hle
  · exact hle
  · exfalso
    have hdisj := numLE_add_numGE_le_of_lt (M := M)
      (A := count p M) (B := count q M) (by omega) cs
    have hqLE := hq.2.2.1
    have hlen := hq.2.1
    have hmem : 1 ≤ numGE M (count q M) cs :=
      one_le_numGE_of_mem cs q hqmem (Nat.le_refl _)
    omega

/-- A full-count rank-`k` quantile means at least
`length - k` catalogues are full-count below `M`. -/
theorem full_tail_of_quantile_full {cs : List (Nat → Bool)}
    {M k : Nat} {p : Nat → Bool} (hq : Quantile cs M k p)
    (hfull : count p M = M) :
    cs.length - k ≤ numGE M M cs := by
  have h := hq.2.2.2
  rw [hfull] at h
  exact h

/-- An empty-count rank-`k` quantile means at least `k + 1`
catalogues are empty-count below `M`. -/
theorem empty_head_of_quantile_empty {cs : List (Nat → Bool)}
    {M k : Nat} {p : Nat → Bool} (hq : Quantile cs M k p)
    (hempty : count p M = 0) :
    k + 1 ≤ numLE M 0 cs := by
  have h := hq.2.2.1
  rw [hempty] at h
  exact h

/-- A short quantile leaves a concrete uncovered residue,
and at least `k + 1` catalogues are at most as covered as
it is, hence also short of `M`. -/
theorem quantile_short_gap {cs : List (Nat → Bool)}
    {M k : Nat} {p : Nat → Bool} (hq : Quantile cs M k p)
    (hshort : count p M < M) :
    (∃ r : Nat, r < M ∧ p r = false) ∧
      k + 1 ≤ numLE M (count p M) cs :=
  ⟨exists_false_of_count_lt hshort, hq.2.2.1⟩

/-- Guarded-40 short-quantile gap. -/
theorem quantile40_short_gap {cs : List (Nat → Bool)}
    {k : Nat} {p : Nat → Bool} (hq : Quantile cs 40 k p)
    (hshort : count p 40 < 40) :
    (∃ r : Nat, r < 40 ∧ p r = false) ∧
      k + 1 ≤ numLE 40 (count p 40) cs :=
  quantile_short_gap hq hshort

/-- Quantile is not full: at `M = 3` the catalogue `{1,2}`
is a rank-1 quantile of `[{0}, {1,2}, {0,1,2}]`, although
it is not full.  Being a quantile manufactures no
coverage. -/
theorem quantile_not_full :
    Quantile [(fun r => decide (r = 0)),
        (fun r => decide (r = 1 ∨ r = 2)),
        (fun r => decide (r < 3))] 3 1
        (fun r => decide (r = 1 ∨ r = 2)) ∧
      ¬ ∀ r : Nat, r < 3 →
        (fun r => decide (r = 1 ∨ r = 2)) r = true := by
  refine ⟨⟨List.mem_cons_of_mem _ List.mem_cons_self,
      by decide, by decide, by decide⟩, ?_⟩
  intro hfull
  have h0 := hfull 0 (by decide)
  revert h0; decide

/-- The empty catalogue can be a rank-0 quantile: at
`M = 3` it is one for `[{}, {0,1,2}]` and is not full. -/
theorem quantile_empty_example :
    Quantile [(fun _ => false), (fun r => decide (r < 3))]
        3 0 (fun _ => false) ∧
      ¬ ∀ r : Nat, r < 3 → (fun _ => false) r = true := by
  refine ⟨⟨List.mem_cons_self, by decide, by decide,
      by decide⟩, ?_⟩
  intro hfull
  have h0 := hfull 0 (by decide)
  revert h0; decide

/-- Payment assembly: a quantile catalogue that is full
below `M`, with its covered classes paid, pays every
parameter. -/
theorem q_of_quantile_full_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {f : Nat → Nat} {cs : List (Nat → Bool)} {M k : Nat}
    {p : Nat → Bool} (hM : 0 < M)
    (_hq : Quantile cs M k p)
    (hfull : ∀ r : Nat, r < M → p r = true)
    (hp : ∀ r : Nat, r < M → p r = true → ClassPaid f r M) :
    ∀ v : Nat, Q P (f v) := by
  intro v
  have hr : v % M < M := Nat.mod_lt v hM
  exact q_of_paid hinv (hp (v % M) hr (hfull (v % M) hr) v rfl)

/-- Guarded form: family `82 + 576 * v`. -/
theorem q_guarded_of_quantile_full_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {cs : List (Nat → Bool)} {M k : Nat} {p : Nat → Bool}
    (hM : 0 < M) (hq : Quantile cs M k p)
    (hfull : ∀ r : Nat, r < M → p r = true)
    (hp : ∀ r : Nat, r < M → p r = true →
      ClassPaid (fun v => 82 + 576 * v) r M) :
    ∀ v : Nat, Q P (82 + 576 * v) :=
  q_of_quantile_full_paid hinv hM hq hfull hp

/-- Guarded-40 form. -/
theorem q_guarded40_of_quantile_full_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {cs : List (Nat → Bool)} {k : Nat} {p : Nat → Bool}
    (hq : Quantile cs 40 k p)
    (hfull : ∀ r : Nat, r < 40 → p r = true)
    (hp : ∀ r : Nat, r < 40 → p r = true →
      ClassPaid (fun v => 82 + 576 * v) r 40) :
    ∀ v : Nat, Q P (82 + 576 * v) :=
  q_of_quantile_full_paid hinv (by decide) hq hfull hp

/-- Affine Unified-style row form: family `a + b * v`. -/
theorem q_affine_of_quantile_full_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {a b : Nat} {cs : List (Nat → Bool)} {M k : Nat}
    {p : Nat → Bool} (hM : 0 < M) (hq : Quantile cs M k p)
    (hfull : ∀ r : Nat, r < M → p r = true)
    (hp : ∀ r : Nat, r < M → p r = true →
      ClassPaid (fun v => a + b * v) r M) :
    ∀ v : Nat, Q P (a + b * v) :=
  q_of_quantile_full_paid hinv hM hq hfull hp

/-- Gap localization for a short quantile: the concrete gap
residue is a class this assembly does not pay, and at least
`k + 1` catalogues are also short. -/
theorem exists_unpaid_gap_of_quantile_short
    {_f : Nat → Nat} {cs : List (Nat → Bool)} {M k : Nat}
    {p : Nat → Bool} (hq : Quantile cs M k p)
    (hshort : count p M < M) :
    (∃ r : Nat, r < M ∧ p r = false) ∧
      k + 1 ≤ numLE M (count p M) cs :=
  quantile_short_gap hq hshort

end QuantileBridge
