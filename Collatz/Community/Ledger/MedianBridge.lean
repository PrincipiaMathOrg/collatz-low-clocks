set_option maxRecDepth 10000
/- Median catalogue bridge for shortcut-invariant predicates.

ExtremalBridge (n-a19e1ff1d5) gives count-maximal/minimal and
inclusion-maximal/minimal members of a nonempty catalogue list;
MajorityBridge and CyclicAveragingBridge (n-8fe918eb3d) treat
majority catalogues and shift averaging.  This file is the plain
finite median principle for a nonempty list `cs` of residue
catalogues below `M`:

* `exists_median`: some catalogue `p` in `cs` is a median
  below `M`: at least half of the list has covered count
  `<= count p M` and at least half has covered count
  `>= count p M` (`Median`, stated with doubled counts so no
  division is needed).  The proof takes the least threshold
  `k` with at least half the counts `<= k`; the jump of
  `numLE` at `k` exhibits a member of count exactly `k`, and
  minimality of `k` puts at least half the counts `>= k`.
* `count_le_of_majority_le` / `le_count_of_majority_ge`: a
  strict majority of counts `<= A` forces every median count
  `<= A`, and dually for `>= A`.  Guarded-40 forms included.
* `half_full_of_median_full` / `half_empty_of_median_empty`:
  a full (resp. empty) median means at least half the list is
  full-count (resp. empty-count) below `M`.
* `median_short_gap`: a short median leaves a concrete
  uncovered residue, and at least half the list is at most as
  covered as it is, hence also short.
* Median manufactures no coverage: at `M = 3` the catalogue
  `{1,2}` is a median of `[{0}, {1,2}, {0,1,2}]` and is not
  full (`median_not_full`), and the empty catalogue is a
  median of `[{}, {0,1,2}]` (`median_empty_example`).

Payment assembly `q_of_median_full_paid`: a median catalogue
that is full below `M`, with its covered classes paid, pays
every parameter, with Guarded (`82 + 576 * u`, including the
40-class form) and affine Unified-style row forms.  Exhibiting
a concrete catalogue list, a full median, and its class
payments remains the work; being a median alone pays nothing.

`Paid B` is the mixed-mode payment disjunction of
MixedCatalogueBridge (arrival / equal-clock merged / helper),
and `hinv` is an explicit binder on every theorem that needs
it (no `variable (inv ...)`).

This is an assembly/interface lemma only.  It exhibits no
catalogue for a concrete Guarded/Unified family, pays no
residue class, does not prove Guarded 40/40 or Unified 40/40,
discharges neither callback, and does not prove Collatz. -/


namespace MedianBridge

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

/-- `p` is a median catalogue of `cs` below `M`: at least
half the list has count at most `count p M` and at least
half has count at least `count p M`. -/
def Median (cs : List (Nat → Bool)) (M : Nat)
    (p : Nat → Bool) : Prop :=
  p ∈ cs ∧ cs.length ≤ 2 * numLE M (count p M) cs ∧
    cs.length ≤ 2 * numGE M (count p M) cs

/-- **Median principle**: every nonempty list of catalogues
has a median member below `M`. -/
theorem exists_median (cs : List (Nat → Bool)) (M : Nat)
    (hne : cs ≠ []) :
    ∃ p : Nat → Bool, Median cs M p := by
  have hlen : 0 < cs.length := by
    cases cs with
    | nil => exact absurd rfl hne
    | cons a cs => simp [List.length_cons]
  have hPM : cs.length ≤ 2 * numLE M M cs := by
    rw [numLE_eq_length cs (fun q _ => count_le q M)]
    omega
  rcases exists_least (P := fun k => cs.length ≤ 2 * numLE M k cs)
      M ⟨M, Nat.le_refl _, hPM⟩ with ⟨k, -, hPk, hleast⟩
  cases k with
  | zero =>
    -- At least half the counts are `<= 0`, so some count is 0.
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
          -- Every count is `>= 1`, so the tally at 0 is empty:
          -- use the partition identity at `k = 0`.
          have hpart : numLE M 0 cs + numGE M 1 cs = cs.length :=
            numLE_add_numGE_succ M 0 cs
          have hge : numGE M 1 cs = cs.length :=
            numGE_eq_length cs (fun q hq => by
              have := hnone q hq
              omega)
          omega
        omega
    rcases hex with ⟨p, hp, hcount⟩
    refine ⟨p, hp, ?_, ?_⟩
    · rw [hcount]; exact hPk
    · rw [hcount, numGE_eq_length cs (fun q _ => Nat.zero_le _)]
      omega
  | succ j =>
    have hnotj : ¬ cs.length ≤ 2 * numLE M j cs :=
      hleast j (by omega)
    have hjump : numLE M j cs < numLE M (j + 1) cs := by
      omega
    rcases exists_mem_count_succ_of_numLE_lt hjump with
      ⟨p, hp, hcount⟩
    refine ⟨p, hp, ?_, ?_⟩
    · rw [hcount]; exact hPk
    · rw [hcount]
      have hpart := numLE_add_numGE_succ M j cs
      omega

/-- Guarded-40 median principle. -/
theorem exists_median40 (cs : List (Nat → Bool))
    (hne : cs ≠ []) :
    ∃ p : Nat → Bool, Median cs 40 p :=
  exists_median cs 40 hne

/-- A strict majority of counts at most `A` forces every
median count to be at most `A`. -/
theorem count_le_of_majority_le {cs : List (Nat → Bool)}
    {M A : Nat} {p : Nat → Bool} (hmed : Median cs M p)
    (hmaj : cs.length < 2 * numLE M A cs) :
    count p M ≤ A := by
  rcases Classical.em (count p M ≤ A) with hle | hle
  · exact hle
  · exfalso
    have hdisj := numLE_add_numGE_le_of_lt (M := M)
      (A := A) (B := count p M) (by omega) cs
    have hmedGE := hmed.2.2
    omega

/-- A strict majority of counts at least `A` forces every
median count to be at least `A`. -/
theorem le_count_of_majority_ge {cs : List (Nat → Bool)}
    {M A : Nat} {p : Nat → Bool} (hmed : Median cs M p)
    (hmaj : cs.length < 2 * numGE M A cs) :
    A ≤ count p M := by
  rcases Classical.em (A ≤ count p M) with hle | hle
  · exact hle
  · exfalso
    have hdisj := numLE_add_numGE_le_of_lt (M := M)
      (A := count p M) (B := A) (by omega) cs
    have hmedLE := hmed.2.1
    omega

/-- Guarded-40 majority bound, at-most form. -/
theorem count40_le_of_majority_le {cs : List (Nat → Bool)}
    {A : Nat} {p : Nat → Bool} (hmed : Median cs 40 p)
    (hmaj : cs.length < 2 * numLE 40 A cs) :
    count p 40 ≤ A :=
  count_le_of_majority_le hmed hmaj

/-- Guarded-40 majority bound, at-least form. -/
theorem le_count40_of_majority_ge {cs : List (Nat → Bool)}
    {A : Nat} {p : Nat → Bool} (hmed : Median cs 40 p)
    (hmaj : cs.length < 2 * numGE 40 A cs) :
    A ≤ count p 40 :=
  le_count_of_majority_ge hmed hmaj

/-- A full-count median means at least half the list is
full-count below `M`. -/
theorem half_full_of_median_full {cs : List (Nat → Bool)}
    {M : Nat} {p : Nat → Bool} (hmed : Median cs M p)
    (hfull : count p M = M) :
    cs.length ≤ 2 * numGE M M cs := by
  have h := hmed.2.2
  rw [hfull] at h
  exact h

/-- An empty-count median means at least half the list is
empty-count below `M`. -/
theorem half_empty_of_median_empty {cs : List (Nat → Bool)}
    {M : Nat} {p : Nat → Bool} (hmed : Median cs M p)
    (hempty : count p M = 0) :
    cs.length ≤ 2 * numLE M 0 cs := by
  have h := hmed.2.1
  rw [hempty] at h
  exact h

/-- A short median leaves a concrete uncovered residue, and
at least half the list is at most as covered as the median,
hence also short of `M`. -/
theorem median_short_gap {cs : List (Nat → Bool)}
    {M : Nat} {p : Nat → Bool} (hmed : Median cs M p)
    (hshort : count p M < M) :
    (∃ r : Nat, r < M ∧ p r = false) ∧
      cs.length ≤ 2 * numLE M (count p M) cs :=
  ⟨exists_false_of_count_lt hshort, hmed.2.1⟩

/-- Guarded-40 short-median gap. -/
theorem median40_short_gap {cs : List (Nat → Bool)}
    {p : Nat → Bool} (hmed : Median cs 40 p)
    (hshort : count p 40 < 40) :
    (∃ r : Nat, r < 40 ∧ p r = false) ∧
      cs.length ≤ 2 * numLE 40 (count p 40) cs :=
  median_short_gap hmed hshort

/-- Median is not full: at `M = 3` the catalogue `{1,2}` is
a median of `[{0}, {1,2}, {0,1,2}]`, although it is not full
and its count is below the full catalogue's count.  Being a
median manufactures no coverage. -/
theorem median_not_full :
    Median [(fun r => decide (r = 0)),
        (fun r => decide (r = 1 ∨ r = 2)),
        (fun r => decide (r < 3))] 3
        (fun r => decide (r = 1 ∨ r = 2)) ∧
      count (fun r => decide (r = 1 ∨ r = 2)) 3 <
        count (fun r => decide (r < 3)) 3 ∧
      ¬ ∀ r : Nat, r < 3 →
        (fun r => decide (r = 1 ∨ r = 2)) r = true := by
  refine ⟨⟨List.mem_cons_of_mem _ List.mem_cons_self,
      by decide, by decide⟩, by decide, ?_⟩
  intro hfull
  have h0 := hfull 0 (by decide)
  revert h0; decide

/-- The empty catalogue can be a median: at `M = 3` it is a
median of `[{}, {0,1,2}]` and is not full. -/
theorem median_empty_example :
    Median [(fun _ => false), (fun r => decide (r < 3))] 3
        (fun _ => false) ∧
      ¬ ∀ r : Nat, r < 3 → (fun _ => false) r = true := by
  refine ⟨⟨List.mem_cons_self, by decide, by decide⟩, ?_⟩
  intro hfull
  have h0 := hfull 0 (by decide)
  revert h0; decide

/-- Payment assembly: a median catalogue that is full below
`M`, with its covered classes paid, pays every parameter. -/
theorem q_of_median_full_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {f : Nat → Nat} {cs : List (Nat → Bool)} {M : Nat}
    {p : Nat → Bool} (hM : 0 < M)
    (_hmed : Median cs M p)
    (hfull : ∀ r : Nat, r < M → p r = true)
    (hp : ∀ r : Nat, r < M → p r = true → ClassPaid f r M) :
    ∀ v : Nat, Q P (f v) := by
  intro v
  have hr : v % M < M := Nat.mod_lt v hM
  exact q_of_paid hinv (hp (v % M) hr (hfull (v % M) hr) v rfl)

/-- Guarded form: family `82 + 576 * v`. -/
theorem q_guarded_of_median_full_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {cs : List (Nat → Bool)} {M : Nat} {p : Nat → Bool}
    (hM : 0 < M) (hmed : Median cs M p)
    (hfull : ∀ r : Nat, r < M → p r = true)
    (hp : ∀ r : Nat, r < M → p r = true →
      ClassPaid (fun v => 82 + 576 * v) r M) :
    ∀ v : Nat, Q P (82 + 576 * v) :=
  q_of_median_full_paid hinv hM hmed hfull hp

/-- Guarded-40 form. -/
theorem q_guarded40_of_median_full_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {cs : List (Nat → Bool)} {p : Nat → Bool}
    (hmed : Median cs 40 p)
    (hfull : ∀ r : Nat, r < 40 → p r = true)
    (hp : ∀ r : Nat, r < 40 → p r = true →
      ClassPaid (fun v => 82 + 576 * v) r 40) :
    ∀ v : Nat, Q P (82 + 576 * v) :=
  q_of_median_full_paid hinv (by decide) hmed hfull hp

/-- Affine Unified-style row form: family `a + b * v`. -/
theorem q_affine_of_median_full_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {a b : Nat} {cs : List (Nat → Bool)} {M : Nat}
    {p : Nat → Bool} (hM : 0 < M) (hmed : Median cs M p)
    (hfull : ∀ r : Nat, r < M → p r = true)
    (hp : ∀ r : Nat, r < M → p r = true →
      ClassPaid (fun v => a + b * v) r M) :
    ∀ v : Nat, Q P (a + b * v) :=
  q_of_median_full_paid hinv hM hmed hfull hp

/-- Gap localization for a short median: the concrete gap
residue of `median_short_gap` is a class this assembly does
not pay, and at least half the list is also short. -/
theorem exists_unpaid_gap_of_median_short
    {_f : Nat → Nat} {cs : List (Nat → Bool)} {M : Nat}
    {p : Nat → Bool} (hmed : Median cs M p)
    (hshort : count p M < M) :
    (∃ r : Nat, r < M ∧ p r = false) ∧
      cs.length ≤ 2 * numLE M (count p M) cs :=
  median_short_gap hmed hshort

end MedianBridge
