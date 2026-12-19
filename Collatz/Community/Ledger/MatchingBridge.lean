set_option maxRecDepth 10000
/- Matching / distinct-representatives bridge for
shortcut-invariant predicates.

InjectionBridge (n-1f7705ece7) treats injective relabeling,
UnionBoundBridge (n-92eb0ed617) bounds a list catalogue by
the sum of its counts, OverlapBridge (n-236d4436cc) counts
unions/intersections, and SecondMomentBridge
(n-1f79b3e4e8) treats multiplicity.  This file is the
matching interface: catalogues `p i` for `i < k` on residues
`< M`, and a matching `φ` assigning each catalogue a
distinct representative residue `φ i < M` that it covers.
Standalone, no imports.

* `count_anyUpTo_ge_of_matching`: a matching of `k`
  catalogues forces their union `anyUpTo p k` to cover at
  least `k` residues -- distinct representatives cannot
  share a covered class, so representative counting cannot
  manufacture union coverage.  Hence `k ≤ M` (no matching
  of 41 catalogues into the 40 Guarded classes), and a
  matching with `k = M` forces the union full
  (`full_anyUpTo_of_matching_eq`).
* Restriction: a matching restricts to any initial
  subfamily.  Distinctness is essential
  (`count_anyUpTo_const_singleton`): if every catalogue is
  the singleton `{0}`, every catalogue is covered by the
  constant assignment, yet the union covers exactly one
  residue -- shared representatives pay once, not `k` times.
* Payment assembly `q_of_matched_paid`: a matching of `M`
  catalogues into the `M` residue classes whose matched
  classes are all paid pays every parameter (the matching
  is an injective self-map, hence surjective), with
  Guarded (`82 + 576 * u`, including the 40-class form)
  and affine Unified-style row forms, plus gap
  localization.

`Paid B` is the mixed-mode payment disjunction of
MixedCatalogueBridge (arrival / equal-clock merged /
helper), and `hinv` is an explicit binder on every theorem
that needs it (no `variable (inv ...)`).

This is an assembly/interface lemma only.  It exhibits no
matching or payment for any concrete Guarded/Unified
family, pays no residue class, does not prove Guarded
40/40 or Unified 40/40, discharges neither callback, and
does not prove Collatz. -/

namespace MatchingBridge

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

theorem count_congr_below {p q : Nat → Bool} {M : Nat}
    (h : ∀ r : Nat, r < M → p r = q r) :
    count p M = count q M := by
  induction M with
  | zero => rfl
  | succ n ih =>
    show count p n + (if p n then 1 else 0)
        = count q n + (if q n then 1 else 0)
    rw [ih (fun r hr => h r (by omega)), h n (by omega)]

theorem count_le (p : Nat → Bool) (M : Nat) :
    count p M ≤ M := by
  induction M with
  | zero => exact Nat.zero_le 0
  | succ n ih =>
    show count p n + (if p n then 1 else 0) ≤ n + 1
    by_cases hp : p n = true
    · rw [if_pos hp]; omega
    · have : p n = false := by
        cases h : p n with
        | true => exact absurd h hp
        | false => rfl
      rw [if_neg (by simp [this])]; omega

theorem count_eq_of_full {p : Nat → Bool} {M : Nat}
    (hfull : ∀ r : Nat, r < M → p r = true) :
    count p M = M := by
  induction M with
  | zero => rfl
  | succ n ih =>
    show count p n + (if p n then 1 else 0) = n + 1
    rw [ih (fun r hr => hfull r (by omega)), hfull n (by omega)]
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

/-- `φ` is injective on residues `< M`. -/
def InjOn (φ : Nat → Nat) (M : Nat) : Prop :=
  ∀ a : Nat, a < M → ∀ b : Nat, b < M → φ a = φ b → a = b

/-- Pullback of a target catalogue along `φ`. -/
def pull (φ : Nat → Nat) (q : Nat → Bool) (r : Nat) : Bool :=
  q (φ r)

/-- Catalogue `q` with residue `s` turned off. -/
def updFalse (q : Nat → Bool) (s : Nat) (t : Nat) : Bool :=
  if t = s then false else q t

theorem count_updFalse_add {q : Nat → Bool} {s N : Nat}
    (hs : s < N) (hq : q s = true) :
    count q N = count (updFalse q s) N + 1 := by
  induction N with
  | zero => omega
  | succ n ih =>
    show count q n + (if q n then 1 else 0)
        = (count (updFalse q s) n
            + (if updFalse q s n then 1 else 0)) + 1
    by_cases hsn : s = n
    · subst hsn
      have hcong : count (updFalse q s) s = count q s := by
        apply count_congr_below
        intro r hr
        unfold updFalse
        rw [if_neg (by omega)]
      rw [hcong, hq]
      unfold updFalse
      rw [if_pos rfl]
      simp
    · have hs' : s < n := by omega
      have ih' := ih hs'
      have hne : updFalse q s n = q n := by
        unfold updFalse
        rw [if_neg (by omega)]
      rw [hne]
      omega

/-- An injective relabeling cannot manufacture covered
classes: the pulled-back count is at most the target count. -/
theorem count_pull_le_of_inj {φ : Nat → Nat}
    {q : Nat → Bool} {M N : Nat}
    (hinj : InjOn φ M)
    (hmaps : ∀ r : Nat, r < M → φ r < N) :
    count (pull φ q) M ≤ count q N := by
  induction M generalizing q with
  | zero =>
    show count (pull φ q) 0 ≤ count q N
    simp [count]
  | succ n ih =>
    have hinj' : InjOn φ n :=
      fun a ha b hb h => hinj a (by omega) b (by omega) h
    have hmaps' : ∀ r : Nat, r < n → φ r < N :=
      fun r hr => hmaps r (by omega)
    show count (pull φ q) n
        + (if pull φ q n then 1 else 0) ≤ count q N
    by_cases hqn : q (φ n) = true
    · have hpull : pull φ q n = true := hqn
      rw [if_pos hpull]
      -- On residues `< n` the pullback of `q` agrees with the
      -- pullback of `q` with `φ n` turned off, by injectivity.
      have hcong : count (pull φ q) n
          = count (pull φ (updFalse q (φ n))) n := by
        apply count_congr_below
        intro r hr
        unfold pull updFalse
        rw [if_neg]
        intro hEq
        have : r = n := hinj r (by omega) n (by omega) hEq
        omega
      have ih' := ih (q := updFalse q (φ n)) hinj' hmaps'
      have hsplit := count_updFalse_add (hmaps n (by omega)) hqn
      omega
    · have hqn' : q (φ n) = false := by
        cases h : q (φ n) with
        | true => exact absurd h hqn
        | false => rfl
      have hpull : pull φ q n = false := hqn'
      rw [hpull]
      simp
      exact ih hinj' hmaps'


/-- An injective self-map preserves every catalogue count
exactly: the reverse inequality is `count_pull_le_of_inj`
applied to the complement catalogue. -/
theorem count_pull_eq_of_inj_selfmap {φ : Nat → Nat}
    {q : Nat → Bool} {M : Nat}
    (hinj : InjOn φ M)
    (hmaps : ∀ r : Nat, r < M → φ r < M) :
    count (pull φ q) M = count q M := by
  have hle := count_pull_le_of_inj (q := q) hinj hmaps
  have hle' := count_pull_le_of_inj (q := compCat q) hinj hmaps
  have hcomp_pull : count (pull φ (compCat q)) M
      = count (compCat (pull φ q)) M := by
    apply count_congr_below
    intro r _
    rfl
  have hsum1 := count_add_count_comp q M
  have hsum2 := count_add_count_comp (pull φ q) M
  omega

theorem count_eq_zero_of_none {p : Nat → Bool} {M : Nat}
    (h : ∀ r : Nat, r < M → p r = false) :
    count p M = 0 := by
  induction M with
  | zero => rfl
  | succ n ih =>
    show count p n + (if p n then 1 else 0) = 0
    rw [ih (fun r hr => h r (by omega)), h n (by omega)]
    simp

theorem exists_true_of_count_pos {p : Nat → Bool} {M : Nat}
    (h : 0 < count p M) :
    ∃ r : Nat, r < M ∧ p r = true := by
  by_cases hc : ∃ r : Nat, r < M ∧ p r = true
  · exact hc
  · exfalso
    have hnone : ∀ r : Nat, r < M → p r = false := by
      intro r hr
      cases hp : p r with
      | false => rfl
      | true => exact absurd ⟨r, hr, hp⟩ hc
    rw [count_eq_zero_of_none hnone] at h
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

/-- An injective self-map of `< M` is surjective on `< M`:
every target class has a source preimage. -/
theorem surj_of_inj_selfmap {φ : Nat → Nat} {M : Nat}
    (hinj : InjOn φ M)
    (hmaps : ∀ r : Nat, r < M → φ r < M)
    {s : Nat} (hs : s < M) :
    ∃ r : Nat, r < M ∧ φ r = s := by
  have heq := count_pull_eq_of_inj_selfmap
    (q := fun t => decide (t = s)) hinj hmaps
  rw [count_singleton hs] at heq
  have hpos : 0 < count (pull φ (fun t => decide (t = s))) M := by
    rw [heq]
    decide
  rcases exists_true_of_count_pos hpos with ⟨r, hr, hpr⟩
  refine ⟨r, hr, ?_⟩
  have : decide (φ r = s) = true := hpr
  exact of_decide_eq_true this


/-- Union of the first `k` catalogues `p i`. -/
def anyUpTo (p : Nat → Nat → Bool) : Nat → Nat → Bool
  | 0, _ => false
  | k + 1, r => p k r || anyUpTo p k r

theorem anyUpTo_of_mem {p : Nat → Nat → Bool} :
    ∀ {k i r : Nat}, i < k → p i r = true →
      anyUpTo p k r = true := by
  intro k
  induction k with
  | zero => intro i r hi _; omega
  | succ k ih =>
    intro i r hi hp
    show (p k r || anyUpTo p k r) = true
    by_cases hik : i = k
    · subst hik; rw [hp]; rfl
    · rw [ih (by omega) hp]
      cases p k r <;> rfl

theorem exists_of_anyUpTo {p : Nat → Nat → Bool} :
    ∀ {k r : Nat}, anyUpTo p k r = true →
      ∃ i : Nat, i < k ∧ p i r = true := by
  intro k
  induction k with
  | zero => intro r h; simp [anyUpTo] at h
  | succ k ih =>
    intro r h
    have h' : (p k r || anyUpTo p k r) = true := h
    by_cases hp : p k r = true
    · exact ⟨k, by omega, hp⟩
    · have hp' : p k r = false := by
        cases hpk : p k r with
        | true => exact absurd hpk hp
        | false => rfl
      rw [hp'] at h'
      have h'' : anyUpTo p k r = true := h'
      rcases ih h'' with ⟨i, hi, hpi⟩
      exact ⟨i, by omega, hpi⟩

/-- A matching: `φ` assigns the `k` catalogues `p i`
distinct representative residues `< M`, each covered by
its catalogue. -/
def Matching (p : Nat → Nat → Bool) (φ : Nat → Nat)
    (k M : Nat) : Prop :=
  InjOn φ k ∧
  ∀ i : Nat, i < k → φ i < M ∧ p i (φ i) = true

/-- Distinct representatives cannot share a covered class:
a matching of `k` catalogues forces their union to cover
at least `k` residues. -/
theorem count_anyUpTo_ge_of_matching
    {p : Nat → Nat → Bool} {φ : Nat → Nat} {k M : Nat}
    (hm : Matching p φ k M) :
    k ≤ count (anyUpTo p k) M := by
  have hfull : count (pull φ (anyUpTo p k)) k = k := by
    apply count_eq_of_full
    intro i hi
    exact anyUpTo_of_mem hi (hm.2 i hi).2
  have hle := count_pull_le_of_inj (q := anyUpTo p k) hm.1
    (fun i hi => (hm.2 i hi).1)
  omega

theorem matching_le {p : Nat → Nat → Bool} {φ : Nat → Nat}
    {k M : Nat} (hm : Matching p φ k M) : k ≤ M := by
  have h1 := count_anyUpTo_ge_of_matching hm
  have h2 := count_le (anyUpTo p k) M
  omega

/-- No matching of 41 catalogues into the 40 Guarded
classes. -/
theorem not_matching_guarded41_into_40
    {p : Nat → Nat → Bool} {φ : Nat → Nat} :
    ¬ Matching p φ 41 40 :=
  fun hm => by have := matching_le hm; omega

/-- A matching using every residue class forces the union
of the catalogues full. -/
theorem full_anyUpTo_of_matching_eq
    {p : Nat → Nat → Bool} {φ : Nat → Nat} {M : Nat}
    (hm : Matching p φ M M) :
    ∀ r : Nat, r < M → anyUpTo p M r = true := by
  apply full_of_count_eq
  have h1 := count_anyUpTo_ge_of_matching hm
  have h2 := count_le (anyUpTo p M) M
  omega

/-- A short union leaves a concrete uncovered residue,
and admits no matching of `M` catalogues. -/
theorem exists_uncovered_of_count_lt
    {p : Nat → Nat → Bool} {M : Nat}
    (h : count (anyUpTo p M) M < M) :
    (∃ r : Nat, r < M ∧ anyUpTo p M r = false) ∧
    ∀ φ : Nat → Nat, ¬ Matching p φ M M := by
  refine ⟨exists_false_of_count_lt h, fun φ hm => ?_⟩
  have h1 := count_anyUpTo_ge_of_matching hm
  omega

/-- A matching restricts to any initial subfamily. -/
theorem matching_restrict {p : Nat → Nat → Bool}
    {φ : Nat → Nat} {j k M : Nat} (hjk : j ≤ k)
    (hm : Matching p φ k M) : Matching p φ j M :=
  ⟨fun a ha b hb h => hm.1 a (by omega) b (by omega) h,
   fun i hi => hm.2 i (by omega)⟩

/-- Distinctness is essential: if every catalogue is the
singleton `{0}`, the constant assignment covers every
catalogue, yet the union covers exactly one residue.
Shared representatives pay once, not `k` times. -/
theorem anyUpTo_const_singleton {k : Nat} (hk : 0 < k)
    (r : Nat) :
    anyUpTo (fun _ t => decide (t = 0)) k r
      = decide (r = 0) := by
  induction k with
  | zero => omega
  | succ k ih =>
    show (decide (r = 0)
        || anyUpTo (fun _ t => decide (t = 0)) k r)
      = decide (r = 0)
    by_cases hk0 : k = 0
    · subst hk0
      show (decide (r = 0)
          || anyUpTo (fun _ t => decide (t = 0)) 0 r)
        = decide (r = 0)
      cases decide (r = 0) <;> rfl
    · rw [ih (by omega)]
      cases decide (r = 0) <;> rfl

theorem count_anyUpTo_const_singleton {k M : Nat}
    (hk : 0 < k) (hM : 0 < M) :
    count (anyUpTo (fun _ t => decide (t = 0)) k) M = 1 := by
  have hcong : count (anyUpTo (fun _ t => decide (t = 0)) k) M
      = count (fun t => decide (t = 0)) M := by
    apply count_congr_below
    intro r _
    exact anyUpTo_const_singleton hk r
  rw [hcong]
  exact count_singleton hM

theorem not_inj_const_of_two_le {k : Nat} (hk : 2 ≤ k) :
    ¬ InjOn (fun _ => 0) k := by
  intro hinj
  have h := hinj 0 (by omega) 1 (by omega) rfl
  omega

/-- Payment assembly: a matching of `M` catalogues into
the `M` residue classes whose matched classes are all
paid pays every parameter -- the matching is an injective
self-map, hence surjective, so each parameter's class is
some matched class.  Exhibiting the matching and the
matched-class payments remains the work. -/
theorem q_of_matched_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {f : Nat → Nat} {p : Nat → Nat → Bool}
    {φ : Nat → Nat} {M : Nat} (hM : 0 < M)
    (hm : Matching p φ M M)
    (hp : ∀ i : Nat, i < M → ClassPaid f (φ i) M) :
    ∀ u : Nat, Q P (f u) := by
  intro u
  rcases surj_of_inj_selfmap hm.1
      (fun i hi => (hm.2 i hi).1)
      (Nat.mod_lt u hM) with ⟨i, hi, hφi⟩
  exact q_of_paid hinv (hp i hi u (by rw [hφi]))

/-- Guarded form (`B = 82 + 576 * u`). -/
theorem q_guarded_of_matched_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {p : Nat → Nat → Bool} {φ : Nat → Nat} {M : Nat}
    (hM : 0 < M) (hm : Matching p φ M M)
    (hp : ∀ i : Nat, i < M →
      ClassPaid (fun u => 82 + 576 * u) (φ i) M) :
    ∀ u : Nat, Q P (82 + 576 * u) :=
  q_of_matched_paid hinv hM hm hp

/-- Guarded-40 form: a matching of 40 catalogues into the
40 classes whose matched classes are all paid pays every
Guarded parameter. -/
theorem q_guarded40_of_matched_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {p : Nat → Nat → Bool} {φ : Nat → Nat}
    (hm : Matching p φ 40 40)
    (hp : ∀ i : Nat, i < 40 →
      ClassPaid (fun u => 82 + 576 * u) (φ i) 40) :
    ∀ u : Nat, Q P (82 + 576 * u) :=
  q_guarded_of_matched_paid hinv (by omega) hm hp

/-- Affine Unified-style row form (`B = a + b * u`). -/
theorem q_affine_of_matched_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {p : Nat → Nat → Bool} {φ : Nat → Nat}
    {M a b : Nat} (hM : 0 < M)
    (hm : Matching p φ M M)
    (hp : ∀ i : Nat, i < M →
      ClassPaid (fun u => a + b * u) (φ i) M) :
    ∀ u : Nat, Q P (a + b * u) :=
  q_of_matched_paid hinv hM hm hp

/-- Gap localization: if some parameter is not paid, under
a full matching some matched class is not paid -- the gap
cannot hide between the catalogues. -/
theorem exists_unpaid_matched_of_not_paid {f : Nat → Nat}
    {p : Nat → Nat → Bool} {φ : Nat → Nat} {M : Nat}
    (hM : 0 < M) (hm : Matching p φ M M)
    (h : ∃ u : Nat, ¬ Paid (f u)) :
    ∃ i : Nat, i < M ∧ ¬ ClassPaid f (φ i) M := by
  rcases h with ⟨u, hu⟩
  rcases surj_of_inj_selfmap hm.1
      (fun i hi => (hm.2 i hi).1)
      (Nat.mod_lt u hM) with ⟨i, hi, hφi⟩
  exact ⟨i, hi, fun hcp => hu (hcp u (by rw [hφi]))⟩

end MatchingBridge
