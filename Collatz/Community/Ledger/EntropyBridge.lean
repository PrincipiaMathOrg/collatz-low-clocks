set_option maxRecDepth 10000
/- Entropy / subcatalogue-counting bridge for
shortcut-invariant predicates.

CatalogueDensityBridge (n-f17225a239) counts covered
classes, ComplementBridge (n-b86ad830de) treats the
complement catalogue, MonotoneCatalogueBridge
(n-4fa150e4fb) treats inclusion monotonicity of counts,
and StabilizationBridge (n-3812184c14) bounds strict
steps in a monotone chain.  This file is the entropy
interface: a catalogue `q` on residues `< M` covering
`k` classes has exactly `2 ^ k` subcatalogues supported
inside it, so coverage is measured multiplicatively --
each additional covered class at least doubles the
subcatalogue count, and a single uncovered class at
least halves it relative to the full `2 ^ M`.
Standalone, no imports.

* `subCount_eq_pow2_count`: `subCount q M = pow2 (count q M)`,
  where `subCount` counts subcatalogues by the recursion
  "a covered residue may be kept or dropped, an uncovered
  one may not be kept".
* `subCount_mul_subCount_comp`: entropy complementarity,
  `subCount q M * subCount (compCat q) M = pow2 M`.
* `subCount_double_le_of_strict_subset`: a strict
  enlargement of the catalogue at least doubles the
  subcatalogue count; dually
  `two_mul_subCount_le_of_uncovered`: one uncovered
  residue forces `2 * subCount q M ≤ pow2 M`.  For the
  40 Guarded classes, covering at most 39 gives
  `subCount q 40 ≤ pow2 39`, half of all subcatalogues.
* Sharpness: the full catalogue attains `pow2 M`, the
  empty catalogue has `subCount = 1`, and a singleton
  catalogue has `subCount = 2` -- the entropy of a
  catalogue is its covered-class count, nothing more.
* Payment assembly `q_of_entropy_full_paid`: maximal
  entropy (`subCount q M = pow2 M`, i.e. `q` full) plus
  payment of every covered class pays every parameter,
  with Guarded (`82 + 576 * u`, including the 40-class
  form) and affine Unified-style row forms, plus gap
  localization: an unpaid parameter under payment of all
  covered classes sits in a concrete uncovered class.

`Paid B` is the mixed-mode payment disjunction of
MixedCatalogueBridge (arrival / equal-clock merged /
helper), and `hinv` is an explicit binder on every theorem
that needs it (no `variable (inv ...)`).

This is an assembly/interface lemma only.  It exhibits no
catalogue or payment for any concrete Guarded/Unified
family, pays no residue class, does not prove Guarded
40/40 or Unified 40/40, discharges neither callback, and
does not prove Collatz. -/

namespace EntropyBridge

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

theorem count_le (p : Nat → Bool) (M : Nat) :
    count p M ≤ M := by
  induction M with
  | zero => exact Nat.zero_le 0
  | succ n ih =>
    show count p n + (if p n then 1 else 0) ≤ n + 1
    by_cases hp : p n = true
    · rw [if_pos hp]; omega
    · have hpf : p n = false := by
        cases h : p n with
        | true => exact absurd h hp
        | false => rfl
      rw [hpf]; simp; omega

theorem count_eq_of_full {p : Nat → Bool} {M : Nat}
    (hfull : ∀ r : Nat, r < M → p r = true) :
    count p M = M := by
  induction M with
  | zero => rfl
  | succ n ih =>
    show count p n + (if p n then 1 else 0) = n + 1
    rw [ih (fun r hr => hfull r (by omega)), hfull n (by omega)]
    simp

theorem count_eq_zero_of_none {p : Nat → Bool} {M : Nat}
    (h : ∀ r : Nat, r < M → p r = false) :
    count p M = 0 := by
  induction M with
  | zero => rfl
  | succ n ih =>
    show count p n + (if p n then 1 else 0) = 0
    rw [ih (fun r hr => h r (by omega)), h n (by omega)]
    simp

/-- A short count leaves a concrete uncovered residue. -/
theorem exists_false_of_count_lt {p : Nat → Bool} {M : Nat}
    (h : count p M < M) :
    ∃ r : Nat, r < M ∧ p r = false := by
  by_cases hc : ∃ r : Nat, r < M ∧ p r = false
  · exact hc
  · exfalso
    have hfull : ∀ r : Nat, r < M → p r = true := by
      intro r hr
      cases hp : p r with
      | true => rfl
      | false => exact absurd ⟨r, hr, hp⟩ hc
    have hcount : count p M = M := count_eq_of_full hfull
    omega

/-- The complement catalogue. -/
def compCat (q : Nat → Bool) (s : Nat) : Bool := !(q s)

theorem count_add_count_comp (q : Nat → Bool) (M : Nat) :
    count q M + count (compCat q) M = M := by
  induction M with
  | zero => rfl
  | succ n ih =>
    show (count q n + (if q n then 1 else 0))
        + (count (compCat q) n + (if compCat q n then 1 else 0))
        = n + 1
    have hcomp : compCat q n = !(q n) := rfl
    rw [hcomp]
    cases h : q n <;> simp <;> omega

theorem count_pos_of_true {p : Nat → Bool} {r M : Nat}
    (hr : r < M) (hp : p r = true) :
    0 < count p M := by
  induction M with
  | zero => omega
  | succ n ih =>
    show 0 < count p n + (if p n then 1 else 0)
    by_cases hrn : r = n
    · subst hrn
      rw [hp]
      simp
    · have ih' := ih (by omega)
      by_cases hpn : p n = true
      · rw [if_pos hpn]; omega
      · have hpn' : p n = false := by
          cases h : p n with
          | true => exact absurd h hpn
          | false => rfl
        rw [hpn']; simp; omega

theorem full_of_count_eq {p : Nat → Bool} {M : Nat}
    (h : count p M = M) :
    ∀ r : Nat, r < M → p r = true := by
  intro r hr
  cases hp : p r with
  | true => rfl
  | false =>
    exfalso
    have hpos : 0 < count (compCat p) M :=
      count_pos_of_true hr (by unfold compCat; rw [hp]; rfl)
    have hsum := count_add_count_comp p M
    omega

theorem count_singleton {s M : Nat} (hs : s < M) :
    count (fun t => decide (t = s)) M = 1 := by
  induction M with
  | zero => omega
  | succ n ih =>
    show count (fun t => decide (t = s)) n
        + (if decide (n = s) then 1 else 0) = 1
    by_cases hsn : s = n
    · subst hsn
      have hzero : count (fun t => decide (t = s)) s = 0 := by
        apply count_eq_zero_of_none
        intro r hr
        simp [show r ≠ s by omega]
      rw [hzero]
      simp
    · have hs' : s < n := by omega
      rw [ih hs']
      simp [show n ≠ s by omega]

/-- `pow2 k = 2 ^ k`, defined by recursion to stay
import-free. -/
def pow2 : Nat → Nat
  | 0 => 1
  | k + 1 => 2 * pow2 k

theorem pow2_pos (k : Nat) : 0 < pow2 k := by
  induction k with
  | zero => decide
  | succ k ih => show 0 < 2 * pow2 k; omega

theorem pow2_add (a b : Nat) :
    pow2 (a + b) = pow2 a * pow2 b := by
  induction b with
  | zero => show pow2 (a + 0) = pow2 a * pow2 0; simp [pow2]
  | succ b ih =>
    have h1 : a + (b + 1) = (a + b) + 1 := by omega
    rw [h1]
    show 2 * pow2 (a + b) = pow2 a * (2 * pow2 b)
    rw [ih]
    exact Nat.mul_left_comm 2 (pow2 a) (pow2 b)

theorem pow2_mono {a b : Nat} (h : a ≤ b) :
    pow2 a ≤ pow2 b := by
  obtain ⟨d, hd⟩ : ∃ d : Nat, b = a + d := ⟨b - a, by omega⟩
  subst hd
  rw [pow2_add]
  have hpos := pow2_pos a
  have hge : 1 ≤ pow2 d := pow2_pos d
  calc pow2 a = pow2 a * 1 := (Nat.mul_one _).symm
    _ ≤ pow2 a * pow2 d :=
        Nat.mul_le_mul_left (pow2 a) hge

theorem pow2_strict_mono {a b : Nat} (h : a < b) :
    pow2 a < pow2 b := by
  have h1 : pow2 (a + 1) ≤ pow2 b := pow2_mono (by omega)
  have h2 : pow2 (a + 1) = 2 * pow2 a := rfl
  have hpos := pow2_pos a
  omega

/-- `subCount q M` is the number of subcatalogues of `q`
below `M`: at each residue, a covered class may be kept
or dropped (doubling the choices), an uncovered class
may not be kept. -/
def subCount (q : Nat → Bool) : Nat → Nat
  | 0 => 1
  | M + 1 => if q M then 2 * subCount q M else subCount q M

/-- Entropy identity: a catalogue covering `k` classes
has exactly `2 ^ k` subcatalogues. -/
theorem subCount_eq_pow2_count (q : Nat → Bool) (M : Nat) :
    subCount q M = pow2 (count q M) := by
  induction M with
  | zero => rfl
  | succ n ih =>
    show (if q n then 2 * subCount q n else subCount q n)
        = pow2 (count q n + (if q n then 1 else 0))
    by_cases hqn : q n = true
    · rw [if_pos hqn, if_pos hqn, ih]
      show 2 * pow2 (count q n) = pow2 (count q n + 1)
      rfl
    · have hqn' : q n = false := by
        cases h : q n with
        | true => exact absurd h hqn
        | false => rfl
      rw [hqn']
      simp [ih]

theorem subCount_pos (q : Nat → Bool) (M : Nat) :
    0 < subCount q M := by
  rw [subCount_eq_pow2_count]
  exact pow2_pos _

/-- No catalogue has more subcatalogues than the full
catalogue. -/
theorem subCount_le_pow2 (q : Nat → Bool) (M : Nat) :
    subCount q M ≤ pow2 M := by
  rw [subCount_eq_pow2_count]
  exact pow2_mono (count_le q M)

/-- Maximal entropy is exactly fullness. -/
theorem full_of_subCount_eq_pow2 {q : Nat → Bool} {M : Nat}
    (h : subCount q M = pow2 M) :
    ∀ r : Nat, r < M → q r = true := by
  apply full_of_count_eq
  by_cases heq : count q M = M
  · exact heq
  · exfalso
    have hlt : count q M < M := by
      have hle := count_le q M
      omega
    have hstrict : pow2 (count q M) < pow2 M :=
      pow2_strict_mono hlt
    rw [subCount_eq_pow2_count] at h
    omega

theorem subCount_eq_pow2_of_full {q : Nat → Bool} {M : Nat}
    (hfull : ∀ r : Nat, r < M → q r = true) :
    subCount q M = pow2 M := by
  rw [subCount_eq_pow2_count, count_eq_of_full hfull]

/-- Entropy complementarity: the subcatalogue counts of
a catalogue and its complement multiply to `2 ^ M`. -/
theorem subCount_mul_subCount_comp (q : Nat → Bool)
    (M : Nat) :
    subCount q M * subCount (compCat q) M = pow2 M := by
  rw [subCount_eq_pow2_count, subCount_eq_pow2_count,
    ← pow2_add, count_add_count_comp]

/-- `q` is contained in `q'` below `M`. -/
def SubsetBelow (q q' : Nat → Bool) (M : Nat) : Prop :=
  ∀ r : Nat, r < M → q r = true → q' r = true

/-- The difference catalogue `q' \ q`. -/
def diffCat (q q' : Nat → Bool) (s : Nat) : Bool :=
  q' s && !(q s)

theorem count_eq_add_count_diff {q q' : Nat → Bool} :
    ∀ {M : Nat}, SubsetBelow q q' M →
      count q' M = count q M + count (diffCat q q') M := by
  intro M
  induction M with
  | zero => intro _; rfl
  | succ n ih =>
    intro hsub
    have ih' := ih (fun r hr hqr => hsub r (by omega) hqr)
    show count q' n + (if q' n then 1 else 0)
        = (count q n + (if q n then 1 else 0))
          + (count (diffCat q q') n
            + (if diffCat q q' n then 1 else 0))
    have hdiff : diffCat q q' n = (q' n && !(q n)) := rfl
    rw [hdiff]
    cases hq : q n with
    | true =>
      have hq' : q' n = true := hsub n (by omega) hq
      rw [hq']
      simp
      omega
    | false =>
      cases hq' : q' n <;> simp <;> omega

theorem count_le_of_subset {q q' : Nat → Bool} {M : Nat}
    (hsub : SubsetBelow q q' M) :
    count q M ≤ count q' M := by
  rw [count_eq_add_count_diff hsub]
  omega

theorem count_lt_of_subset_strict {q q' : Nat → Bool}
    {M r : Nat} (hsub : SubsetBelow q q' M)
    (hr : r < M) (hq : q r = false) (hq' : q' r = true) :
    count q M < count q' M := by
  have hdiff_pos : 0 < count (diffCat q q') M :=
    count_pos_of_true hr (by unfold diffCat; rw [hq, hq']; rfl)
  rw [count_eq_add_count_diff hsub]
  omega

theorem subCount_mono_subset {q q' : Nat → Bool} {M : Nat}
    (hsub : SubsetBelow q q' M) :
    subCount q M ≤ subCount q' M := by
  rw [subCount_eq_pow2_count, subCount_eq_pow2_count]
  exact pow2_mono (count_le_of_subset hsub)

/-- A strict enlargement at least doubles the
subcatalogue count: one more covered class is one more
bit of entropy. -/
theorem subCount_double_le_of_strict_subset
    {q q' : Nat → Bool} {M r : Nat}
    (hsub : SubsetBelow q q' M)
    (hr : r < M) (hq : q r = false) (hq' : q' r = true) :
    2 * subCount q M ≤ subCount q' M := by
  have hlt := count_lt_of_subset_strict hsub hr hq hq'
  rw [subCount_eq_pow2_count, subCount_eq_pow2_count]
  have h1 : pow2 (count q M + 1) ≤ pow2 (count q' M) :=
    pow2_mono (by omega)
  have h2 : pow2 (count q M + 1) = 2 * pow2 (count q M) := rfl
  omega

/-- One uncovered residue at least halves the
subcatalogue count relative to full. -/
theorem two_mul_subCount_le_of_uncovered
    {q : Nat → Bool} {M r : Nat}
    (hr : r < M) (hq : q r = false) :
    2 * subCount q M ≤ pow2 M := by
  have hlt : count q M < M := by
    by_cases heq : count q M = M
    · have hfull := full_of_count_eq heq r hr
      rw [hq] at hfull
      exact Bool.noConfusion hfull
    · have hle := count_le q M
      omega
  rw [subCount_eq_pow2_count]
  have h1 : pow2 (count q M + 1) ≤ pow2 M :=
    pow2_mono (by omega)
  have h2 : pow2 (count q M + 1) = 2 * pow2 (count q M) := rfl
  omega

/-- Sub-maximal entropy leaves a concrete uncovered
residue. -/
theorem exists_uncovered_of_subCount_lt {q : Nat → Bool}
    {M : Nat} (h : subCount q M < pow2 M) :
    ∃ r : Nat, r < M ∧ q r = false := by
  apply exists_false_of_count_lt
  by_cases heq : count q M = M
  · rw [subCount_eq_pow2_count, heq] at h
    omega
  · have hle := count_le q M
    omega

/-- Guarded-40 entropy bound: covering at most 39 of the
40 classes gives at most half of all subcatalogues. -/
theorem subCount_guarded40_le_of_count_le_39
    {q : Nat → Bool} (h : count q 40 ≤ 39) :
    subCount q 40 ≤ pow2 39 := by
  rw [subCount_eq_pow2_count]
  exact pow2_mono h

theorem subCount_guarded40_le (q : Nat → Bool) :
    subCount q 40 ≤ pow2 40 :=
  subCount_le_pow2 q 40

/-- Sharpness: the empty catalogue has exactly one
subcatalogue (itself). -/
theorem subCount_empty (M : Nat) :
    subCount (fun _ => false) M = 1 := by
  rw [subCount_eq_pow2_count,
    count_eq_zero_of_none (fun r _ => rfl)]
  rfl

/-- Sharpness: a singleton catalogue has exactly two
subcatalogues. -/
theorem subCount_singleton {s M : Nat} (hs : s < M) :
    subCount (fun t => decide (t = s)) M = 2 := by
  rw [subCount_eq_pow2_count, count_singleton hs]
  rfl

/-- Payment assembly: maximal entropy (the catalogue is
full) plus payment of every covered class pays every
parameter.  Exhibiting the full catalogue and the class
payments remains the work. -/
theorem q_of_entropy_full_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {f : Nat → Nat} {q : Nat → Bool} {M : Nat} (hM : 0 < M)
    (hent : subCount q M = pow2 M)
    (hp : ∀ r : Nat, r < M → q r = true → ClassPaid f r M) :
    ∀ u : Nat, Q P (f u) := by
  intro u
  have hfull := full_of_subCount_eq_pow2 hent
  have hlt : u % M < M := Nat.mod_lt u hM
  exact q_of_paid hinv (hp (u % M) hlt (hfull _ hlt) u rfl)

/-- Guarded form (`B = 82 + 576 * u`). -/
theorem q_guarded_of_entropy_full_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {q : Nat → Bool} {M : Nat} (hM : 0 < M)
    (hent : subCount q M = pow2 M)
    (hp : ∀ r : Nat, r < M → q r = true →
      ClassPaid (fun u => 82 + 576 * u) r M) :
    ∀ u : Nat, Q P (82 + 576 * u) :=
  q_of_entropy_full_paid hinv hM hent hp

/-- Guarded-40 form: a full 40-class catalogue whose
covered classes are all paid pays every Guarded
parameter. -/
theorem q_guarded40_of_entropy_full_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {q : Nat → Bool}
    (hent : subCount q 40 = pow2 40)
    (hp : ∀ r : Nat, r < 40 → q r = true →
      ClassPaid (fun u => 82 + 576 * u) r 40) :
    ∀ u : Nat, Q P (82 + 576 * u) :=
  q_guarded_of_entropy_full_paid hinv (by omega) hent hp

/-- Affine Unified-style row form (`B = a + b * u`). -/
theorem q_affine_of_entropy_full_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {q : Nat → Bool} {M a b : Nat} (hM : 0 < M)
    (hent : subCount q M = pow2 M)
    (hp : ∀ r : Nat, r < M → q r = true →
      ClassPaid (fun u => a + b * u) r M) :
    ∀ u : Nat, Q P (a + b * u) :=
  q_of_entropy_full_paid hinv hM hent hp

/-- Gap localization: if every covered class is paid but
some parameter is not, that parameter's class is a
concrete uncovered residue -- the entropy deficit is
exactly where the gap lives. -/
theorem exists_uncovered_of_unpaid {f : Nat → Nat}
    {q : Nat → Bool} {M : Nat} (hM : 0 < M)
    (hp : ∀ r : Nat, r < M → q r = true → ClassPaid f r M)
    (h : ∃ u : Nat, ¬ Paid (f u)) :
    ∃ r : Nat, r < M ∧ q r = false ∧
      ∃ u : Nat, u % M = r ∧ ¬ Paid (f u) := by
  rcases h with ⟨u, hu⟩
  have hlt : u % M < M := Nat.mod_lt u hM
  refine ⟨u % M, hlt, ?_, u, rfl, hu⟩
  cases hq : q (u % M) with
  | false => rfl
  | true => exact absurd (hp _ hlt hq u rfl) hu

end EntropyBridge
