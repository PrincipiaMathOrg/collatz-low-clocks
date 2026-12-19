set_option maxRecDepth 10000
/- Injection / relabeling bridge for shortcut-invariant
predicates.

SymmetryBridge (n-437c660a8f) treats involution orbits,
ShiftBridge (n-48525528f7) translations, CrtBridge
(n-761007f7c0) coprime moduli, and GraphBridge
(n-7ef953cee5) propagation along edges.  This file is the
injective-relabeling interface: a catalogue `q` on target
residues `< N` is pulled back along a map `φ` from source
residues `< M` to `pull φ q r = q (φ r)`.  Standalone,
no imports.

* `count_pull_le_of_inj`: if `φ` is injective on residues
  `< M` and maps them into `< N`, then
  `count (pull φ q) M ≤ count q N`.  An injective
  relabeling cannot manufacture covered classes: every
  covered source class consumes a distinct covered target.
  In particular (`le_of_inj_into`) there is no injection
  from `< M` into `< N` when `N < M` -- e.g. no injective
  relabeling of the 40 Guarded classes into 39 targets.
* `count_pull_eq_of_inj_selfmap`: an injective self-map of
  `< M` preserves every catalogue count exactly (the
  reverse inequality is the same bound applied to the
  complement catalogue).  Hence fullness is preserved in
  both directions (`full_pull_iff_of_inj_selfmap`), a short
  target catalogue pulls back short with a concrete
  uncovered source residue, and `φ` is automatically
  surjective on `< M` (`surj_of_inj_selfmap`).
* Injectivity is essential (`count_pull_const`): the
  constant map `φ r = 0` pulls the one-element catalogue
  `{0}` back to the full catalogue, apparent coverage
  `M` from target coverage `1`.  Collapsing relabelings
  manufacture coverage on paper and pay nothing.
* Payment assembly `q_of_image_paid`: if `φ` is an
  injective self-map of `< M` and every image class
  `φ r` (`r < M`) is paid, then every parameter is paid
  (surjectivity supplies a preimage of its residue class),
  with Guarded (`82 + 576 * u`, including the 40-class
  form) and affine Unified-style row forms, plus gap
  localization.

`Paid B` is the mixed-mode payment disjunction of
MixedCatalogueBridge (arrival / equal-clock merged /
helper), and `hinv` is an explicit binder on every theorem
that needs it (no `variable (inv ...)`).

This is an assembly/interface lemma only.  It exhibits no
injection or payment for any concrete Guarded/Unified
family, pays no residue class, does not prove Guarded
40/40 or Unified 40/40, discharges neither callback, and
does not prove Collatz. -/

namespace InjectionBridge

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


/-- No injection from `< M` into a strictly smaller `< N`:
injective relabeling into fewer classes is impossible, so a
catalogue argument cannot compress 40 classes into 39. -/
theorem le_of_inj_into {φ : Nat → Nat} {M N : Nat}
    (hinj : InjOn φ M)
    (hmaps : ∀ r : Nat, r < M → φ r < N) :
    M ≤ N := by
  have h := count_pull_le_of_inj (q := fun _ => true) hinj hmaps
  have h1 : count (pull φ (fun _ => true)) M = M := by
    apply count_eq_of_full
    intro r _
    rfl
  have h2 : count (fun _ => true) N = N := by
    apply count_eq_of_full
    intro r _
    rfl
  omega

theorem not_inj_into_smaller {φ : Nat → Nat} {M N : Nat}
    (hNM : N < M)
    (hmaps : ∀ r : Nat, r < M → φ r < N) :
    ¬ InjOn φ M :=
  fun hinj => by
    have := le_of_inj_into hinj hmaps
    omega

/-- Guarded-40 form: no injective relabeling of the 40
classes into 39 targets. -/
theorem not_inj_guarded40_into_39 {φ : Nat → Nat}
    (hmaps : ∀ r : Nat, r < 40 → φ r < 39) :
    ¬ InjOn φ 40 :=
  not_inj_into_smaller (by omega) hmaps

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

/-- Fullness is preserved in both directions under an
injective self-map relabeling. -/
theorem full_pull_iff_of_inj_selfmap {φ : Nat → Nat}
    {q : Nat → Bool} {M : Nat}
    (hinj : InjOn φ M)
    (hmaps : ∀ r : Nat, r < M → φ r < M) :
    (∀ r : Nat, r < M → pull φ q r = true)
      ↔ (∀ s : Nat, s < M → q s = true) := by
  constructor
  · intro hfull
    have hc : count (pull φ q) M = M := count_eq_of_full hfull
    have heq := count_pull_eq_of_inj_selfmap (q := q) hinj hmaps
    exact full_of_count_eq (by omega)
  · intro hfull r _
    exact hfull (φ r) (hmaps r ‹r < M›)

/-- A short target catalogue pulls back short, with a
concrete uncovered source residue. -/
theorem exists_uncovered_pull_of_count_lt {φ : Nat → Nat}
    {q : Nat → Bool} {M : Nat}
    (hinj : InjOn φ M)
    (hmaps : ∀ r : Nat, r < M → φ r < M)
    (hshort : count q M < M) :
    ∃ r : Nat, r < M ∧ pull φ q r = false := by
  apply exists_false_of_count_lt
  have heq := count_pull_eq_of_inj_selfmap (q := q) hinj hmaps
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

/-- Injectivity is essential: the constant (collapsing)
relabeling pulls the one-element catalogue `{0}` back to
the full catalogue -- apparent coverage `M` manufactured
from target coverage `1`.  Such a relabeling pays nothing. -/
theorem count_pull_const (M : Nat) :
    count (pull (fun _ => 0) (fun t => decide (t = 0))) M = M
      ∧ (M = 0 ∨ count (fun t => decide (t = 0)) M = 1) := by
  constructor
  · apply count_eq_of_full
    intro r _
    rfl
  · by_cases hM : M = 0
    · exact Or.inl hM
    · exact Or.inr (count_singleton (by omega))

theorem not_inj_const_of_two_le {M : Nat} (hM : 2 ≤ M) :
    ¬ InjOn (fun _ => 0) M := by
  intro hinj
  have h := hinj 0 (by omega) 1 (by omega) rfl
  omega

/-- Composition of injective relabelings is injective, and
pullback along a composition is iterated pullback. -/
theorem inj_comp {φ ψ : Nat → Nat} {M N : Nat}
    (hψ : InjOn ψ M)
    (hmaps : ∀ r : Nat, r < M → ψ r < N)
    (hφ : InjOn φ N) :
    InjOn (fun r => φ (ψ r)) M := by
  intro a ha b hb h
  exact hψ a ha b hb
    (hφ (ψ a) (hmaps a ha) (ψ b) (hmaps b hb) h)

theorem pull_comp (φ ψ : Nat → Nat) (q : Nat → Bool) (r : Nat) :
    pull (fun x => φ (ψ x)) q r = pull ψ (pull φ q) r :=
  rfl

theorem inj_id (M : Nat) : InjOn (fun r => r) M :=
  fun _ _ _ _ h => h

/-- Payment assembly: if `φ` is an injective self-map of
the residue classes mod `M` and every image class `φ r`
is paid, every parameter is paid -- surjectivity supplies
a preimage of each parameter's own class.  Exhibiting the
injection and the image-class payments remains the work. -/
theorem q_of_image_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {f : Nat → Nat} {φ : Nat → Nat} {M : Nat} (hM : 0 < M)
    (hinj : InjOn φ M)
    (hmaps : ∀ r : Nat, r < M → φ r < M)
    (hp : ∀ r : Nat, r < M → ClassPaid f (φ r) M) :
    ∀ u : Nat, Q P (f u) := by
  intro u
  rcases surj_of_inj_selfmap hinj hmaps
      (Nat.mod_lt u hM) with ⟨r, hr, hφr⟩
  exact q_of_paid hinv (hp r hr u (by rw [hφr]))

/-- Guarded form (`B = 82 + 576 * u`). -/
theorem q_guarded_of_image_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {φ : Nat → Nat} {M : Nat} (hM : 0 < M)
    (hinj : InjOn φ M)
    (hmaps : ∀ r : Nat, r < M → φ r < M)
    (hp : ∀ r : Nat, r < M →
      ClassPaid (fun u => 82 + 576 * u) (φ r) M) :
    ∀ u : Nat, Q P (82 + 576 * u) :=
  q_of_image_paid hinv hM hinj hmaps hp

/-- Guarded-40 form: an injective relabeling of the 40
classes whose image classes are all paid pays every
Guarded parameter. -/
theorem q_guarded40_of_image_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {φ : Nat → Nat}
    (hinj : InjOn φ 40)
    (hmaps : ∀ r : Nat, r < 40 → φ r < 40)
    (hp : ∀ r : Nat, r < 40 →
      ClassPaid (fun u => 82 + 576 * u) (φ r) 40) :
    ∀ u : Nat, Q P (82 + 576 * u) :=
  q_guarded_of_image_paid hinv (by omega) hinj hmaps hp

/-- Affine Unified-style row form (`B = a + b * u`). -/
theorem q_affine_of_image_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {φ : Nat → Nat} {M a b : Nat} (hM : 0 < M)
    (hinj : InjOn φ M)
    (hmaps : ∀ r : Nat, r < M → φ r < M)
    (hp : ∀ r : Nat, r < M →
      ClassPaid (fun u => a + b * u) (φ r) M) :
    ∀ u : Nat, Q P (a + b * u) :=
  q_of_image_paid hinv hM hinj hmaps hp

/-- Gap localization: if some parameter is not paid, its
residue class mod `M` is not paid -- and under an injective
self-map that class is the image of a source class whose
image payment fails, so the gap cannot hide in the
relabeling. -/
theorem exists_unpaid_image_of_not_paid {f : Nat → Nat}
    {φ : Nat → Nat} {M : Nat} (hM : 0 < M)
    (hinj : InjOn φ M)
    (hmaps : ∀ r : Nat, r < M → φ r < M)
    (h : ∃ u : Nat, ¬ Paid (f u)) :
    ∃ r : Nat, r < M ∧ ¬ ClassPaid f (φ r) M := by
  rcases h with ⟨u, hu⟩
  rcases surj_of_inj_selfmap hinj hmaps
      (Nat.mod_lt u hM) with ⟨r, hr, hφr⟩
  exact ⟨r, hr, fun hcp => hu (hcp u (by rw [hφr]))⟩

end InjectionBridge
