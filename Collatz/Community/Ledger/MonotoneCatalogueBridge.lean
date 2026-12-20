set_option maxRecDepth 10000
/- Monotone-catalogue (threshold) bridge for
shortcut-invariant predicates.

CatalogueCoverBridge (n-e189173b29) assembles arbitrary
residue catalogues, RefinementBridge (n-f9c373f5c5) shows
refinement neither creates nor destroys coverage,
ShiftBridge (n-48525528f7) treats shift-invariant
catalogues, and SymmetryBridge (n-437c660a8f) treats
involution-symmetric catalogues.  This file is the order
interface: a Boolean catalogue `p` on residues `r < M`
that is upward monotone (`p r` and `r ≤ s` give `p s`)
is exactly a suffix, and a downward monotone catalogue
is exactly a prefix.  Standalone, no imports.

* `thresh p M ≤ M` and, for upward `p`, `p r = true ↔
  thresh p M ≤ r` for every `r < M`
  (`thresh_le`, `upward_iff_thresh_le`).  The threshold
  is unique (`thresh_unique`), so it is an invariant of
  the catalogue, not of the construction.
* Hence `count p M = M - thresh p M`
  (`count_upward`): an upward catalogue covering `c` of
  `M` residues is the top `c` residues, no other shape
  is possible.  It is full iff `thresh p M = 0`, empty
  iff `thresh p M = M`, and short of full it leaves the
  concrete uncovered residue `thresh p M - 1`
  (`exists_uncovered_of_thresh_pos`).
* Unions and intersections of upward catalogues are
  upward, with thresholds `min` and `max`
  (`thresh_or`, `thresh_and`): the union of two suffixes
  is the longer suffix, so their counts cannot be added
  as net coverage.
* Dually `pref p M` for downward `p` satisfies
  `p r = true ↔ r < pref p M` for `r < M`,
  `count p M = pref p M`, and union/intersection
  prefixes are `max`/`min` (`pref_or`, `pref_and`).
* Payment assembly: for an upward catalogue, paying the
  suffix classes `thresh p M ≤ r < M` together with the
  finitely many prefix classes below the threshold pays
  every parameter (`paid_of_thresh_split`), with Guarded
  (`82 + 576 * u`, including the 40-class form) and
  affine Unified-style row forms.  If class payment
  itself is upward monotone in the residue and class `0`
  is paid, every class is paid
  (`q_of_monotone_classPaid`).  Exhibiting a monotone
  concrete catalogue, or monotone class payment, and
  paying the classes remains the work.

`Paid B` is the mixed-mode payment disjunction of
MixedCatalogueBridge (arrival / equal-clock merged /
helper), and `hinv` is an explicit binder on every
theorem that needs it (no `variable (inv ...)`).

This is an assembly/interface lemma only.  It exhibits
no monotone catalogue for a concrete Guarded/Unified
family, pays no residue class, does not prove Guarded
40/40 or Unified 40/40, discharges neither callback,
and does not prove Collatz. -/

namespace MonotoneCatalogueBridge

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

/-- `count p M` is the number of residues `r < M` with `p r`. -/
def count (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | M + 1 => count p M + (if p M then 1 else 0)

/-- Pointwise-equal catalogues below the bound have equal count. -/
theorem count_congr {p q : Nat → Bool} {M : Nat}
    (h : ∀ r : Nat, r < M → p r = q r) :
    count p M = count q M := by
  induction M with
  | zero => rfl
  | succ M ih =>
    show count p M + (if p M then 1 else 0) =
      count q M + (if q M then 1 else 0)
    rw [ih (fun r hr => h r (by omega)), h M (by omega)]

/-- Upward monotonicity: coverage propagates to larger residues. -/
def Upward (p : Nat → Bool) : Prop :=
  ∀ r s : Nat, r ≤ s → p r = true → p s = true

/-- Downward monotonicity: coverage propagates to smaller residues. -/
def Downward (p : Nat → Bool) : Prop :=
  ∀ r s : Nat, r ≤ s → p s = true → p r = true

/-- The threshold of `p` within the first `M` residues:
the least covered residue, or `M` if none is covered. -/
def thresh (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | M + 1 => if p 0 then 0 else thresh (fun r => p (r + 1)) M + 1

/-- The prefix length of `p` within the first `M` residues:
one past the greatest covered residue, or `0` if none. -/
def pref (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | M + 1 => if p 0 then pref (fun r => p (r + 1)) M + 1 else 0

theorem thresh_le (p : Nat → Bool) (M : Nat) :
    thresh p M ≤ M := by
  induction M generalizing p with
  | zero => exact Nat.le_refl 0
  | succ M ih =>
    show (if p 0 then 0 else thresh (fun r => p (r + 1)) M + 1) ≤ M + 1
    cases p 0 <;> simp
    exact ih (fun r => p (r + 1))

theorem pref_le (p : Nat → Bool) (M : Nat) :
    pref p M ≤ M := by
  induction M generalizing p with
  | zero => exact Nat.le_refl 0
  | succ M ih =>
    show (if p 0 then pref (fun r => p (r + 1)) M + 1 else 0) ≤ M + 1
    cases p 0 <;> simp
    exact ih (fun r => p (r + 1))

/-- An upward catalogue is exactly the suffix above its threshold. -/
theorem upward_iff_thresh_le {p : Nat → Bool} (hp : Upward p)
    {M r : Nat} (hr : r < M) :
    p r = true ↔ thresh p M ≤ r := by
  induction M generalizing p r with
  | zero => omega
  | succ M ih =>
    show p r = true ↔
      (if p 0 then 0 else thresh (fun r => p (r + 1)) M + 1) ≤ r
    cases h0 : p 0 with
    | true =>
      simp only [ite_true, Nat.zero_le, iff_true]
      exact hp 0 r (Nat.zero_le r) h0
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      have hshift : Upward (fun r => p (r + 1)) :=
        fun a b hab h => hp (a + 1) (b + 1) (by omega) h
      cases r with
      | zero =>
        simp only [Nat.le_zero]
        constructor
        · intro h; rw [h] at h0; exact absurd h0 (by simp)
        · intro h
          have := thresh_le (fun r => p (r + 1)) M
          omega
      | succ r =>
        have hr' : r < M := by omega
        have hiff := ih hshift hr'
        constructor
        · intro h
          have : thresh (fun r => p (r + 1)) M ≤ r := hiff.mp h
          omega
        · intro h
          exact hiff.mpr (by omega)

/-- A downward catalogue is exactly the prefix below its
prefix length. -/
theorem downward_iff_lt_pref {p : Nat → Bool} (hp : Downward p)
    {M r : Nat} (hr : r < M) :
    p r = true ↔ r < pref p M := by
  induction M generalizing p r with
  | zero => omega
  | succ M ih =>
    show p r = true ↔
      r < (if p 0 then pref (fun r => p (r + 1)) M + 1 else 0)
    cases h0 : p 0 with
    | false =>
      simp only [Bool.false_eq_true, ite_false, Nat.not_lt_zero,
        iff_false]
      intro h
      have := hp 0 r (Nat.zero_le r) h
      rw [this] at h0
      exact absurd h0 (by simp)
    | true =>
      simp only [ite_true]
      have hshift : Downward (fun r => p (r + 1)) :=
        fun a b hab h => hp (a + 1) (b + 1) (by omega) h
      cases r with
      | zero => simp [h0]
      | succ r =>
        have hr' : r < M := by omega
        have hiff := ih hshift hr'
        constructor
        · intro h
          have : r < pref (fun r => p (r + 1)) M := hiff.mp h
          omega
        · intro h
          exact hiff.mpr (by omega)

/-- The threshold is unique: any `t ≤ M` cutting `p` as a
suffix below `M` equals `thresh p M`. -/
theorem thresh_unique {p : Nat → Bool} (hp : Upward p)
    {M t : Nat} (ht : t ≤ M)
    (hcut : ∀ r : Nat, r < M → (p r = true ↔ t ≤ r)) :
    t = thresh p M := by
  have hth := thresh_le p M
  apply Nat.le_antisymm
  · by_cases h : t ≤ thresh p M
    · exact h
    · exfalso
      have h1 : p (thresh p M) = true :=
        (upward_iff_thresh_le hp (M := M) (r := thresh p M)
          (by omega)).mpr (Nat.le_refl _)
      have h2 : t ≤ thresh p M :=
        (hcut (thresh p M) (by omega)).mp h1
      omega
  · by_cases h : thresh p M ≤ t
    · exact h
    · exfalso
      have h1 : p t = true := (hcut t (by omega)).mpr (Nat.le_refl t)
      have h2 : thresh p M ≤ t :=
        (upward_iff_thresh_le hp (M := M) (r := t) (by omega)).mp h1
      omega

/-- The prefix length is unique. -/
theorem pref_unique {p : Nat → Bool} (hp : Downward p)
    {M t : Nat} (ht : t ≤ M)
    (hcut : ∀ r : Nat, r < M → (p r = true ↔ r < t)) :
    t = pref p M := by
  have hpf := pref_le p M
  apply Nat.le_antisymm
  · by_cases h : t ≤ pref p M
    · exact h
    · exfalso
      have h1 : p (pref p M) = true :=
        (hcut (pref p M) (by omega)).mpr (by omega)
      have h2 : pref p M < pref p M :=
        (downward_iff_lt_pref hp (M := M) (r := pref p M)
          (by omega)).mp h1
      omega
  · by_cases h : pref p M ≤ t
    · exact h
    · exfalso
      have h1 : p t = true :=
        (downward_iff_lt_pref hp (M := M) (r := t) (by omega)).mpr
          (by omega)
      have h2 : t < t := (hcut t (by omega)).mp h1
      omega

theorem count_true (M : Nat) : count (fun _ => true) M = M := by
  induction M with
  | zero => rfl
  | succ M ih => show count (fun _ => true) M + 1 = M + 1; omega

theorem count_false (M : Nat) : count (fun _ => false) M = 0 := by
  induction M with
  | zero => rfl
  | succ M ih => show count (fun _ => false) M + 0 = 0; omega

/-- The suffix catalogue `r ↦ decide (t ≤ r)` covers exactly
`M - t` of the first `M` residues when `t ≤ M`. -/
theorem count_suffix {t M : Nat} (ht : t ≤ M) :
    count (fun r => decide (t ≤ r)) M = M - t := by
  induction M with
  | zero =>
    have : t = 0 := by omega
    subst this; rfl
  | succ M ih =>
    show count (fun r => decide (t ≤ r)) M +
        (if decide (t ≤ M) then 1 else 0) = M + 1 - t
    by_cases h : t ≤ M
    · rw [ih h]
      have : decide (t ≤ M) = true := decide_eq_true h
      rw [this]; simp; omega
    · have htM : t = M + 1 := by omega
      subst htM
      have hcount : count (fun r => decide (M + 1 ≤ r)) M = 0 := by
        have h0 : count (fun _ => false) M = 0 := by
          induction M with
          | zero => rfl
          | succ M ih => show count (fun _ => false) M + 0 = 0; omega
        rw [← h0]
        apply count_congr
        intro r hr
        have : ¬ (M + 1 ≤ r) := by omega
        simp [this]
      rw [hcount]
      have : decide (M + 1 ≤ M) = false := by simp
      rw [this]; simp

/-- The prefix catalogue `r ↦ decide (r < t)` covers exactly
`t` of the first `M` residues when `t ≤ M`. -/
theorem count_prefix {t M : Nat} (ht : t ≤ M) :
    count (fun r => decide (r < t)) M = t := by
  induction M with
  | zero =>
    have : t = 0 := by omega
    subst this; rfl
  | succ M ih =>
    show count (fun r => decide (r < t)) M +
        (if decide (M < t) then 1 else 0) = t
    by_cases h : t ≤ M
    · rw [ih h]
      have : decide (M < t) = false := decide_eq_false (by omega)
      rw [this]; simp
    · have htM : t = M + 1 := by omega
      have hcount : count (fun r => decide (r < t)) M = M := by
        rw [htM]
        exact (count_congr (q := fun _ => true) (fun r hr => by
          have hlt : r < M + 1 := by omega
          simp [hlt])).trans (count_true M)
      rw [hcount]
      have hdec : decide (M < t) = true := decide_eq_true (by omega)
      rw [hdec]; simp; omega

/-- An upward catalogue covering `c` of `M` residues is the
top `c`: its count is `M - thresh p M`. -/
theorem count_upward {p : Nat → Bool} (hp : Upward p) (M : Nat) :
    count p M = M - thresh p M := by
  rw [← count_suffix (thresh_le p M)]
  apply count_congr
  intro r hr
  by_cases h : p r = true
  · have hle : thresh p M ≤ r := (upward_iff_thresh_le hp hr).mp h
    simp [h, hle]
  · have hlt : ¬ thresh p M ≤ r := by
      intro hle
      exact h ((upward_iff_thresh_le hp hr).mpr hle)
    have hpf : p r = false := by
      cases hpr : p r with
      | false => rfl
      | true => exact absurd hpr h
    simp [hpf, hlt]

/-- A downward catalogue's count is its prefix length. -/
theorem count_downward {p : Nat → Bool} (hp : Downward p) (M : Nat) :
    count p M = pref p M := by
  rw [← count_prefix (pref_le p M)]
  apply count_congr
  intro r hr
  by_cases h : p r = true
  · have hlt : r < pref p M := (downward_iff_lt_pref hp hr).mp h
    simp [h, hlt]
  · have hge : ¬ r < pref p M := by
      intro hlt
      exact h ((downward_iff_lt_pref hp hr).mpr hlt)
    have hpf : p r = false := by
      cases hpr : p r with
      | false => rfl
      | true => exact absurd hpr h
    simp [hpf, hge]

/-- An upward catalogue is full below `M` iff its threshold
is `0`, iff it covers residue `0` (for `M > 0`). -/
theorem upward_full_iff {p : Nat → Bool} (hp : Upward p)
    {M : Nat} (hM : 0 < M) :
    (∀ r : Nat, r < M → p r = true) ↔ thresh p M = 0 := by
  constructor
  · intro hall
    have hle : thresh p M ≤ 0 :=
      (upward_iff_thresh_le hp (M := M) (r := 0) hM).mp (hall 0 hM)
    omega
  · intro h0 r hr
    exact (upward_iff_thresh_le hp hr).mpr (by omega)

/-- An upward catalogue short of full leaves the concrete
uncovered residue `thresh p M - 1`. -/
theorem exists_uncovered_of_thresh_pos {p : Nat → Bool}
    (hp : Upward p) {M : Nat} (hpos : 0 < thresh p M) :
    ∃ r : Nat, r < M ∧ p r = false := by
  refine ⟨thresh p M - 1, by have := thresh_le p M; omega, ?_⟩
  have hlt : thresh p M - 1 < M := by
    have := thresh_le p M; omega
  cases h : p (thresh p M - 1) with
  | false => rfl
  | true =>
    exfalso
    have hle : thresh p M ≤ thresh p M - 1 :=
      (upward_iff_thresh_le hp hlt).mp h
    omega

/-- An upward catalogue is empty below `M` iff its threshold
is `M`. -/
theorem upward_empty_iff {p : Nat → Bool} (hp : Upward p) (M : Nat) :
    (∀ r : Nat, r < M → p r = false) ↔ thresh p M = M := by
  constructor
  · intro hempty
    have hle := thresh_le p M
    by_cases hlt : thresh p M < M
    · exfalso
      have htrue : p (thresh p M) = true :=
        (upward_iff_thresh_le hp hlt).mpr (Nat.le_refl _)
      rw [hempty (thresh p M) hlt] at htrue
      exact absurd htrue (by simp)
    · omega
  · intro hM r hr
    cases h : p r with
    | false => rfl
    | true =>
      exfalso
      have hle : thresh p M ≤ r := (upward_iff_thresh_le hp hr).mp h
      omega

theorem upward_or {p q : Nat → Bool} (hp : Upward p) (hq : Upward q) :
    Upward (fun r => p r || q r) := by
  intro r s hrs h
  simp only [Bool.or_eq_true] at h ⊢
  rcases h with h | h
  · exact Or.inl (hp r s hrs h)
  · exact Or.inr (hq r s hrs h)

theorem upward_and {p q : Nat → Bool} (hp : Upward p) (hq : Upward q) :
    Upward (fun r => p r && q r) := by
  intro r s hrs h
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨hp r s hrs h.1, hq r s hrs h.2⟩

theorem downward_or {p q : Nat → Bool}
    (hp : Downward p) (hq : Downward q) :
    Downward (fun r => p r || q r) := by
  intro r s hrs h
  simp only [Bool.or_eq_true] at h ⊢
  rcases h with h | h
  · exact Or.inl (hp r s hrs h)
  · exact Or.inr (hq r s hrs h)

theorem downward_and {p q : Nat → Bool}
    (hp : Downward p) (hq : Downward q) :
    Downward (fun r => p r && q r) := by
  intro r s hrs h
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨hp r s hrs h.1, hq r s hrs h.2⟩

/-- The union of two upward suffixes is the longer suffix:
its threshold is the minimum.  Counts of upward catalogues
therefore cannot be added as net coverage. -/
theorem thresh_or {p q : Nat → Bool} (hp : Upward p) (hq : Upward q)
    (M : Nat) :
    thresh (fun r => p r || q r) M =
      min (thresh p M) (thresh q M) := by
  symm
  apply thresh_unique (upward_or hp hq)
  · have h1 := thresh_le p M
    have h2 := thresh_le q M
    omega
  · intro r hr
    simp only [Bool.or_eq_true]
    rw [upward_iff_thresh_le hp hr, upward_iff_thresh_le hq hr]
    omega

/-- The intersection of two upward suffixes is the shorter
suffix: its threshold is the maximum. -/
theorem thresh_and {p q : Nat → Bool} (hp : Upward p) (hq : Upward q)
    (M : Nat) :
    thresh (fun r => p r && q r) M =
      max (thresh p M) (thresh q M) := by
  symm
  apply thresh_unique (upward_and hp hq)
  · have h1 := thresh_le p M
    have h2 := thresh_le q M
    omega
  · intro r hr
    simp only [Bool.and_eq_true]
    rw [upward_iff_thresh_le hp hr, upward_iff_thresh_le hq hr]
    omega

/-- The union of two downward prefixes is the longer prefix. -/
theorem pref_or {p q : Nat → Bool} (hp : Downward p) (hq : Downward q)
    (M : Nat) :
    pref (fun r => p r || q r) M = max (pref p M) (pref q M) := by
  symm
  apply pref_unique (downward_or hp hq)
  · have h1 := pref_le p M
    have h2 := pref_le q M
    omega
  · intro r hr
    simp only [Bool.or_eq_true]
    rw [downward_iff_lt_pref hp hr, downward_iff_lt_pref hq hr]
    omega

/-- The intersection of two downward prefixes is the shorter
prefix. -/
theorem pref_and {p q : Nat → Bool} (hp : Downward p) (hq : Downward q)
    (M : Nat) :
    pref (fun r => p r && q r) M = min (pref p M) (pref q M) := by
  symm
  apply pref_unique (downward_and hp hq)
  · have h1 := pref_le p M
    have h2 := pref_le q M
    omega
  · intro r hr
    simp only [Bool.and_eq_true]
    rw [downward_iff_lt_pref hp hr, downward_iff_lt_pref hq hr]
    omega

/-- The complement of an upward catalogue is downward, with
prefix length equal to the threshold. -/
theorem downward_not_upward {p : Nat → Bool} (hp : Upward p) :
    Downward (fun r => !(p r)) := by
  intro r s hrs h
  change (!p s) = true at h
  change (!p r) = true
  cases hpr : p r with
  | false => simp
  | true =>
    exfalso
    have hps := hp r s hrs hpr
    rw [hps] at h
    exact absurd h (by simp)

theorem pref_not_upward {p : Nat → Bool} (hp : Upward p) (M : Nat) :
    pref (fun r => !(p r)) M = thresh p M := by
  symm
  apply pref_unique (downward_not_upward hp) (thresh_le p M)
  intro r hr
  constructor
  · intro h
    by_cases hlt : r < thresh p M
    · exact hlt
    · exfalso
      have htrue : p r = true :=
        (upward_iff_thresh_le hp hr).mpr (by omega)
      rw [htrue] at h
      exact absurd h (by simp)
  · intro hlt
    cases h : p r with
    | false => rfl
    | true =>
      exfalso
      have hle : thresh p M ≤ r := (upward_iff_thresh_le hp hr).mp h
      omega

/-- Payment assembly at a threshold split: paying the suffix
classes at or above `t` and the prefix classes below `t`
pays every parameter.  For an upward catalogue take
`t = thresh p M`; the suffix is exactly its covered set. -/
theorem paid_of_thresh_split {f : Nat → Nat} {M t : Nat}
    (hM : 0 < M)
    (hsuffix : ∀ r : Nat, t ≤ r → r < M → ClassPaid f r M)
    (hprefix : ∀ r : Nat, r < t → r < M → ClassPaid f r M) :
    ∀ u : Nat, Paid (f u) := by
  intro u
  have hr : u % M < M := Nat.mod_lt u hM
  by_cases h : t ≤ u % M
  · exact hsuffix (u % M) h hr u rfl
  · exact hprefix (u % M) (by omega) hr u rfl

/-- Upward-catalogue assembly: covered (suffix) classes paid
plus the finitely many uncovered prefix classes paid pays
every parameter. -/
theorem paid_of_upward_catalogue {f : Nat → Nat}
    {p : Nat → Bool} (hp : Upward p) {M : Nat} (hM : 0 < M)
    (hcovered : ∀ r : Nat, r < M → p r = true → ClassPaid f r M)
    (hprefix : ∀ r : Nat, r < thresh p M → r < M → ClassPaid f r M) :
    ∀ u : Nat, Paid (f u) := by
  apply paid_of_thresh_split hM _ hprefix
  intro r htr hr
  exact hcovered r hr ((upward_iff_thresh_le hp hr).mpr htr)

/-- Comparison assembly from an upward catalogue. -/
theorem q_of_upward_catalogue {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {f : Nat → Nat} {p : Nat → Bool} (hp : Upward p)
    {M : Nat} (hM : 0 < M)
    (hcovered : ∀ r : Nat, r < M → p r = true → ClassPaid f r M)
    (hprefix : ∀ r : Nat, r < thresh p M → r < M → ClassPaid f r M) :
    ∀ u : Nat, Q P (f u) :=
  fun u => q_of_paid hinv
    (paid_of_upward_catalogue hp hM hcovered hprefix u)

/-- Guarded assembly from an upward catalogue. -/
theorem q_guarded_of_upward_catalogue {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {p : Nat → Bool} (hp : Upward p) {M : Nat} (hM : 0 < M)
    (hcovered : ∀ r : Nat, r < M → p r = true →
      ClassPaid (fun u => 82 + 576 * u) r M)
    (hprefix : ∀ r : Nat, r < thresh p M → r < M →
      ClassPaid (fun u => 82 + 576 * u) r M) :
    ∀ u : Nat, Q P (82 + 576 * u) :=
  q_of_upward_catalogue hinv hp hM hcovered hprefix

/-- Guarded 40-class assembly from an upward catalogue: the
uncovered classes form a prefix `r < thresh p 40`, so only
that prefix needs separate payment beyond the catalogue. -/
theorem q_guarded40_of_upward_catalogue {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {p : Nat → Bool} (hp : Upward p)
    (hcovered : ∀ r : Nat, r < 40 → p r = true →
      ClassPaid (fun u => 82 + 576 * u) r 40)
    (hprefix : ∀ r : Nat, r < thresh p 40 → r < 40 →
      ClassPaid (fun u => 82 + 576 * u) r 40) :
    ∀ u : Nat, Q P (82 + 576 * u) :=
  q_guarded_of_upward_catalogue hinv hp (by omega) hcovered hprefix

/-- Affine Unified-style row assembly from an upward catalogue. -/
theorem q_affine_of_upward_catalogue {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {A S : Nat} {p : Nat → Bool} (hp : Upward p)
    {M : Nat} (hM : 0 < M)
    (hcovered : ∀ r : Nat, r < M → p r = true →
      ClassPaid (fun u => A + S * u) r M)
    (hprefix : ∀ r : Nat, r < thresh p M → r < M →
      ClassPaid (fun u => A + S * u) r M) :
    ∀ u : Nat, Q P (A + S * u) :=
  q_of_upward_catalogue hinv hp hM hcovered hprefix

/-- If class payment is upward monotone in the residue and
class `0` is paid, every class is paid. -/
theorem paid_of_monotone_classPaid {f : Nat → Nat} {M : Nat}
    (hM : 0 < M)
    (hmono : ∀ r s : Nat, r ≤ s → s < M →
      ClassPaid f r M → ClassPaid f s M)
    (h0 : ClassPaid f 0 M) :
    ∀ u : Nat, Paid (f u) := by
  intro u
  have hr : u % M < M := Nat.mod_lt u hM
  exact hmono 0 (u % M) (Nat.zero_le _) hr h0 u rfl

/-- Guarded 40-class form of monotone class payment. -/
theorem q_guarded40_of_monotone_classPaid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    (hmono : ∀ r s : Nat, r ≤ s → s < 40 →
      ClassPaid (fun u => 82 + 576 * u) r 40 →
      ClassPaid (fun u => 82 + 576 * u) s 40)
    (h0 : ClassPaid (fun u => 82 + 576 * u) 0 40) :
    ∀ u : Nat, Q P (82 + 576 * u) :=
  fun u => q_of_paid hinv
    (paid_of_monotone_classPaid (by omega) hmono h0 u)

end MonotoneCatalogueBridge
