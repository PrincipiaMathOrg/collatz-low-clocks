set_option maxRecDepth 10000
/- Extremal (maximal/minimal catalogue) bridge for
shortcut-invariant predicates.

GreedyBridge (n-314d5e0df8) builds a maximal disjoint
subfamily by scanning; MatchingBridge (n-814eec8f0f) and
InjectionBridge (n-1f7705ece7) bound distinct representatives
and relabelings; StabilizationBridge (n-3812184c14) bounds
strict steps in a monotone chain.  This file is the plain
finite extremal principle for a nonempty list `cs` of residue
catalogues below `M`:

* `exists_maxCount` / `exists_minCount`: some catalogue in
  `cs` has maximal, resp. minimal, covered count below `M`.
* `exists_maximal` / `exists_minimal`: some catalogue in `cs`
  is inclusion-maximal, resp. inclusion-minimal, below `M`
  (no other catalogue in the list strictly extends, resp. is
  strictly contained in, it).  Both are obtained from the
  count-extremal catalogue: a strict extension would have a
  strictly larger count (`count_lt_of_subset_strict`).
* `maximal_gap`: an inclusion-maximal catalogue that is not
  full leaves a concrete uncovered residue `r`, and every
  catalogue in the list covering `r` must miss some residue
  the maximal catalogue covers -- otherwise it would strictly
  extend it.  Dually `minimal_covered`: a nonempty
  inclusion-minimal catalogue has a covered residue `r`, and
  every catalogue in the list missing `r` must cover some
  residue the minimal catalogue misses.  Guarded-40 forms
  included.
* `all_short_of_maxCount_lt`: if even the count-maximal
  catalogue is short of `M`, every catalogue in the list is
  short.  `full_of_maxCount_of_mem_full`: if some catalogue
  in the list is full, the count-maximal one is full too.
* Maximal is not maximum (`maximal_not_maximum`): at `M = 3`
  the singleton `{0}` is inclusion-maximal in
  `[{0}, {1,2}]` although its count `1` is below the other
  catalogue's count `2`, and it is not full.  Extremality
  alone manufactures no coverage.

Payment assembly `q_of_maximal_full_paid`: an
inclusion-maximal catalogue that is full below `M`, with its
covered classes paid, pays every parameter, with Guarded
(`82 + 576 * u`, including the 40-class form) and affine
Unified-style row forms.  Exhibiting a concrete catalogue
list, a full maximal catalogue, and its class payments
remains the work; extremality alone pays nothing.

`Paid B` is the mixed-mode payment disjunction of
MixedCatalogueBridge (arrival / equal-clock merged / helper),
and `hinv` is an explicit binder on every theorem that needs
it (no `variable (inv ...)`).

This is an assembly/interface lemma only.  It exhibits no
catalogue for a concrete Guarded/Unified family, pays no
residue class, does not prove Guarded 40/40 or Unified 40/40,
discharges neither callback, and does not prove Collatz. -/


namespace ExtremalBridge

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

/-- `p` is contained in `q` below `M`. -/
def SubsetBelow (p q : Nat → Bool) (M : Nat) : Prop :=
  ∀ r : Nat, r < M → p r = true → q r = true

theorem subsetBelow_refl (p : Nat → Bool) (M : Nat) :
    SubsetBelow p p M :=
  fun _ _ h => h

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

/-- Count is monotone under containment below `M`. -/
theorem count_le_of_subset {p q : Nat → Bool} {M : Nat}
    (h : SubsetBelow p q M) : count p M ≤ count q M := by
  induction M with
  | zero => exact Nat.zero_le _
  | succ M ih =>
    have hM : SubsetBelow p q M :=
      fun r hr => h r (by omega)
    have h1 := ih hM
    show count p M + (if p M then 1 else 0) ≤
      count q M + (if q M then 1 else 0)
    cases hp : p M with
    | false => simp; omega
    | true =>
      have hq : q M = true := h M (by omega) hp
      simp [hq]; omega

/-- A strict extension below `M` has strictly larger count. -/
theorem count_lt_of_subset_strict {p q : Nat → Bool} {M : Nat}
    (h : SubsetBelow p q M)
    (hstrict : ∃ r : Nat, r < M ∧ q r = true ∧ p r = false) :
    count p M < count q M := by
  induction M with
  | zero =>
    rcases hstrict with ⟨r, hr, -, -⟩
    omega
  | succ M ih =>
    have hM : SubsetBelow p q M :=
      fun r hr => h r (by omega)
    show count p M + (if p M then 1 else 0) <
      count q M + (if q M then 1 else 0)
    rcases hstrict with ⟨r, hr, hqr, hpr⟩
    by_cases hrM : r < M
    · have h1 := ih hM ⟨r, hrM, hqr, hpr⟩
      cases hp : p M with
      | false => simp; omega
      | true =>
        have hq : q M = true := h M (by omega) hp
        simp [hq]; omega
    · have hrEq : r = M := by omega
      subst hrEq
      have h1 := count_le_of_subset hM
      simp [hpr, hqr]; omega

/-- Containment plus no count gain forces reverse containment
below `M`: there is no strict extension at equal count. -/
theorem subset_of_subset_count_le {p q : Nat → Bool} {M : Nat}
    (h : SubsetBelow p q M) (hle : count q M ≤ count p M) :
    SubsetBelow q p M := by
  rcases Classical.em (SubsetBelow q p M) with hrev | hrev
  · exact hrev
  · exfalso
    have hex : ∃ r : Nat, r < M ∧ q r = true ∧ p r = false := by
      rcases Classical.em
          (∃ r : Nat, r < M ∧ q r = true ∧ p r = false) with
        hex | hex
      · exact hex
      · exfalso
        apply hrev
        intro r hr hqr
        cases hp : p r with
        | true => rfl
        | false => exact absurd ⟨r, hr, hqr, hp⟩ hex
    have hlt := count_lt_of_subset_strict h hex
    omega

/-- A catalogue with count `M` below `M` is full below `M`. -/
theorem full_of_count_eq {p : Nat → Bool} {M : Nat}
    (h : count p M = M) :
    ∀ r : Nat, r < M → p r = true := by
  intro r hr
  cases hp : p r with
  | true => rfl
  | false =>
    exfalso
    have hsub : SubsetBelow p (fun _ => true) M :=
      fun s _ _ => rfl
    have hlt := count_lt_of_subset_strict hsub ⟨r, hr, rfl, hp⟩
    rw [count_eq_of_all (p := fun _ => true)
      (fun s _ => rfl)] at hlt
    omega

/-- `p` is a count-maximal catalogue of the list `cs` below `M`. -/
def MaxCount (cs : List (Nat → Bool)) (M : Nat)
    (p : Nat → Bool) : Prop :=
  p ∈ cs ∧ ∀ q : Nat → Bool, q ∈ cs → count q M ≤ count p M

/-- `p` is a count-minimal catalogue of the list `cs` below `M`. -/
def MinCount (cs : List (Nat → Bool)) (M : Nat)
    (p : Nat → Bool) : Prop :=
  p ∈ cs ∧ ∀ q : Nat → Bool, q ∈ cs → count p M ≤ count q M

/-- `p` is inclusion-maximal in `cs` below `M`: no catalogue
in the list strictly extends it below `M`. -/
def Maximal (cs : List (Nat → Bool)) (M : Nat)
    (p : Nat → Bool) : Prop :=
  p ∈ cs ∧ ∀ q : Nat → Bool, q ∈ cs →
    SubsetBelow p q M → SubsetBelow q p M

/-- `p` is inclusion-minimal in `cs` below `M`: no catalogue
in the list is strictly contained in it below `M`. -/
def Minimal (cs : List (Nat → Bool)) (M : Nat)
    (p : Nat → Bool) : Prop :=
  p ∈ cs ∧ ∀ q : Nat → Bool, q ∈ cs →
    SubsetBelow q p M → SubsetBelow p q M

/-- **Extremal principle, maximum count**: every nonempty list
of catalogues has a count-maximal member below `M`. -/
theorem exists_maxCount :
    ∀ (cs : List (Nat → Bool)) (M : Nat), cs ≠ [] →
      ∃ p : Nat → Bool, MaxCount cs M p := by
  intro cs
  induction cs with
  | nil => intro M hne; exact absurd rfl hne
  | cons a cs ih =>
    intro M _
    by_cases hcs : cs = []
    · subst hcs
      refine ⟨a, List.mem_cons_self, ?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact Nat.le_refl _
      · exact absurd hq (List.not_mem_nil)
    · rcases ih M hcs with ⟨p, hp, hmax⟩
      by_cases hle : count p M ≤ count a M
      · refine ⟨a, List.mem_cons_self, ?_⟩
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact Nat.le_refl _
        · exact Nat.le_trans (hmax q hq) hle
      · refine ⟨p, List.mem_cons_of_mem a hp, ?_⟩
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · omega
        · exact hmax q hq

/-- **Extremal principle, minimum count**: every nonempty list
of catalogues has a count-minimal member below `M`. -/
theorem exists_minCount :
    ∀ (cs : List (Nat → Bool)) (M : Nat), cs ≠ [] →
      ∃ p : Nat → Bool, MinCount cs M p := by
  intro cs
  induction cs with
  | nil => intro M hne; exact absurd rfl hne
  | cons a cs ih =>
    intro M _
    by_cases hcs : cs = []
    · subst hcs
      refine ⟨a, List.mem_cons_self, ?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact Nat.le_refl _
      · exact absurd hq (List.not_mem_nil)
    · rcases ih M hcs with ⟨p, hp, hmin⟩
      by_cases hle : count a M ≤ count p M
      · refine ⟨a, List.mem_cons_self, ?_⟩
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact Nat.le_refl _
        · exact Nat.le_trans hle (hmin q hq)
      · refine ⟨p, List.mem_cons_of_mem a hp, ?_⟩
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · omega
        · exact hmin q hq

/-- A count-maximal catalogue is inclusion-maximal. -/
theorem maximal_of_maxCount {cs : List (Nat → Bool)} {M : Nat}
    {p : Nat → Bool} (h : MaxCount cs M p) : Maximal cs M p := by
  refine ⟨h.1, ?_⟩
  intro q hq hsub
  exact subset_of_subset_count_le hsub (h.2 q hq)

/-- A count-minimal catalogue is inclusion-minimal. -/
theorem minimal_of_minCount {cs : List (Nat → Bool)} {M : Nat}
    {p : Nat → Bool} (h : MinCount cs M p) : Minimal cs M p := by
  refine ⟨h.1, ?_⟩
  intro q hq hsub
  exact subset_of_subset_count_le hsub (h.2 q hq)

/-- Every nonempty list of catalogues has an
inclusion-maximal member below `M`. -/
theorem exists_maximal (cs : List (Nat → Bool)) (M : Nat)
    (hne : cs ≠ []) :
    ∃ p : Nat → Bool, Maximal cs M p := by
  rcases exists_maxCount cs M hne with ⟨p, hp⟩
  exact ⟨p, maximal_of_maxCount hp⟩

/-- Every nonempty list of catalogues has an
inclusion-minimal member below `M`. -/
theorem exists_minimal (cs : List (Nat → Bool)) (M : Nat)
    (hne : cs ≠ []) :
    ∃ p : Nat → Bool, Minimal cs M p := by
  rcases exists_minCount cs M hne with ⟨p, hp⟩
  exact ⟨p, minimal_of_minCount hp⟩

/-- **Maximal gap localization**: an inclusion-maximal
catalogue that is not full below `M` leaves a concrete
uncovered residue `r`, and every catalogue in the list
covering `r` misses some residue it covers. -/
theorem maximal_gap {cs : List (Nat → Bool)} {M : Nat}
    {p : Nat → Bool} (hmax : Maximal cs M p)
    (hnotfull : ¬ ∀ r : Nat, r < M → p r = true) :
    ∃ r : Nat, r < M ∧ p r = false ∧
      ∀ q : Nat → Bool, q ∈ cs → q r = true →
        ∃ s : Nat, s < M ∧ p s = true ∧ q s = false := by
  have hex : ∃ r : Nat, r < M ∧ p r = false := by
    rcases Classical.em (∃ r : Nat, r < M ∧ p r = false) with
      hex | hex
    · exact hex
    · exfalso
      apply hnotfull
      intro r hr
      cases hp : p r with
      | true => rfl
      | false => exact absurd ⟨r, hr, hp⟩ hex
  rcases hex with ⟨r, hr, hpr⟩
  refine ⟨r, hr, hpr, ?_⟩
  intro q hq hqr
  rcases Classical.em
      (∃ s : Nat, s < M ∧ p s = true ∧ q s = false) with
    hex | hex
  · exact hex
  · exfalso
    have hsub : SubsetBelow p q M := by
      intro s hs hps
      cases hqs : q s with
      | true => rfl
      | false => exact absurd ⟨s, hs, hps, hqs⟩ hex
    have hrev := hmax.2 q hq hsub
    have hpr' : p r = true := hrev r hr hqr
    rw [hpr] at hpr'
    exact absurd hpr' (by decide)

/-- Guarded-40 maximal gap localization. -/
theorem maximal40_gap {cs : List (Nat → Bool)}
    {p : Nat → Bool} (hmax : Maximal cs 40 p)
    (hnotfull : ¬ ∀ r : Nat, r < 40 → p r = true) :
    ∃ r : Nat, r < 40 ∧ p r = false ∧
      ∀ q : Nat → Bool, q ∈ cs → q r = true →
        ∃ s : Nat, s < 40 ∧ p s = true ∧ q s = false :=
  maximal_gap hmax hnotfull

/-- **Minimal covered localization** (dual): a nonempty
inclusion-minimal catalogue has a covered residue `r`, and
every catalogue in the list missing `r` covers some residue
it misses. -/
theorem minimal_covered {cs : List (Nat → Bool)} {M : Nat}
    {p : Nat → Bool} (hmin : Minimal cs M p)
    (hnonempty : ∃ r : Nat, r < M ∧ p r = true) :
    ∃ r : Nat, r < M ∧ p r = true ∧
      ∀ q : Nat → Bool, q ∈ cs → q r = false →
        ∃ s : Nat, s < M ∧ q s = true ∧ p s = false := by
  rcases hnonempty with ⟨r, hr, hpr⟩
  refine ⟨r, hr, hpr, ?_⟩
  intro q hq hqr
  rcases Classical.em
      (∃ s : Nat, s < M ∧ q s = true ∧ p s = false) with
    hex | hex
  · exact hex
  · exfalso
    have hsub : SubsetBelow q p M := by
      intro s hs hqs
      cases hps : p s with
      | true => rfl
      | false => exact absurd ⟨s, hs, hqs, hps⟩ hex
    have hrev := hmin.2 q hq hsub
    have hqr' : q r = true := hrev r hr hpr
    rw [hqr] at hqr'
    exact absurd hqr' (by decide)

/-- Guarded-40 minimal covered localization. -/
theorem minimal40_covered {cs : List (Nat → Bool)}
    {p : Nat → Bool} (hmin : Minimal cs 40 p)
    (hnonempty : ∃ r : Nat, r < 40 ∧ p r = true) :
    ∃ r : Nat, r < 40 ∧ p r = true ∧
      ∀ q : Nat → Bool, q ∈ cs → q r = false →
        ∃ s : Nat, s < 40 ∧ q s = true ∧ p s = false :=
  minimal_covered hmin hnonempty

/-- If even the count-maximal catalogue is short of `M`,
every catalogue in the list is short, and the maximal one
leaves a concrete uncovered residue. -/
theorem all_short_of_maxCount_lt {cs : List (Nat → Bool)}
    {M : Nat} {p : Nat → Bool} (hmax : MaxCount cs M p)
    (hlt : count p M < M) :
    (∃ r : Nat, r < M ∧ p r = false) ∧
      ∀ q : Nat → Bool, q ∈ cs → count q M < M := by
  refine ⟨exists_false_of_count_lt hlt, ?_⟩
  intro q hq
  exact Nat.lt_of_le_of_lt (hmax.2 q hq) hlt

/-- Guarded-40 form: a short count-maximal catalogue means
every catalogue in the list covers fewer than 40 classes. -/
theorem all_short40_of_maxCount_lt {cs : List (Nat → Bool)}
    {p : Nat → Bool} (hmax : MaxCount cs 40 p)
    (hlt : count p 40 < 40) :
    (∃ r : Nat, r < 40 ∧ p r = false) ∧
      ∀ q : Nat → Bool, q ∈ cs → count q 40 < 40 :=
  all_short_of_maxCount_lt hmax hlt

/-- If some catalogue in the list is full below `M`, the
count-maximal catalogue is full below `M` too. -/
theorem full_of_maxCount_of_mem_full {cs : List (Nat → Bool)}
    {M : Nat} {p q : Nat → Bool} (hmax : MaxCount cs M p)
    (hq : q ∈ cs) (hfull : ∀ r : Nat, r < M → q r = true) :
    ∀ r : Nat, r < M → p r = true := by
  apply full_of_count_eq
  have hqcount : count q M = M := count_eq_of_all hfull
  have hle := hmax.2 q hq
  have hple := count_le p M
  omega

/-- Maximal is not maximum: at `M = 3` the singleton `{0}`
is inclusion-maximal in `[{0}, {1,2}]`, although its count
is strictly below the other catalogue's count and it is not
full.  Extremality alone manufactures no coverage. -/
theorem maximal_not_maximum :
    Maximal [(fun r => decide (r = 0)),
        (fun r => decide (r = 1 ∨ r = 2))] 3
        (fun r => decide (r = 0)) ∧
      count (fun r => decide (r = 0)) 3 <
        count (fun r => decide (r = 1 ∨ r = 2)) 3 ∧
      (fun r => decide (r = 1 ∨ r = 2)) ∈
        [(fun r => decide (r = 0)),
          (fun r => decide (r = 1 ∨ r = 2))] ∧
      ¬ ∀ r : Nat, r < 3 → (fun r => decide (r = 0)) r = true := by
  refine ⟨⟨List.mem_cons_self, ?_⟩, by decide,
      List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
  · intro q hq hsub
    rcases List.mem_cons.mp hq with rfl | hq
    · exact subsetBelow_refl _ _
    · rcases List.mem_cons.mp hq with rfl | hq
      · exfalso
        have h0 := hsub 0 (by decide) (by decide)
        revert h0; decide
      · exact absurd hq (List.not_mem_nil)
  · intro hfull
    have h1 := hfull 1 (by decide)
    revert h1; decide

/-- Payment assembly: an inclusion-maximal catalogue that is
full below `M`, with its covered classes paid, pays every
parameter. -/
theorem q_of_maximal_full_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {f : Nat → Nat} {cs : List (Nat → Bool)} {M : Nat}
    {p : Nat → Bool} (hM : 0 < M)
    (_hmax : Maximal cs M p)
    (hfull : ∀ r : Nat, r < M → p r = true)
    (hp : ∀ r : Nat, r < M → p r = true → ClassPaid f r M) :
    ∀ v : Nat, Q P (f v) := by
  intro v
  have hr : v % M < M := Nat.mod_lt v hM
  exact q_of_paid hinv (hp (v % M) hr (hfull (v % M) hr) v rfl)

/-- Guarded form: family `82 + 576 * v`. -/
theorem q_guarded_of_maximal_full_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {cs : List (Nat → Bool)} {M : Nat} {p : Nat → Bool}
    (hM : 0 < M) (hmax : Maximal cs M p)
    (hfull : ∀ r : Nat, r < M → p r = true)
    (hp : ∀ r : Nat, r < M → p r = true →
      ClassPaid (fun v => 82 + 576 * v) r M) :
    ∀ v : Nat, Q P (82 + 576 * v) :=
  q_of_maximal_full_paid hinv hM hmax hfull hp

/-- Guarded-40 form. -/
theorem q_guarded40_of_maximal_full_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {cs : List (Nat → Bool)} {p : Nat → Bool}
    (hmax : Maximal cs 40 p)
    (hfull : ∀ r : Nat, r < 40 → p r = true)
    (hp : ∀ r : Nat, r < 40 → p r = true →
      ClassPaid (fun v => 82 + 576 * v) r 40) :
    ∀ v : Nat, Q P (82 + 576 * v) :=
  q_of_maximal_full_paid hinv (by decide) hmax hfull hp

/-- Affine Unified-style row form: family `a + b * v`. -/
theorem q_affine_of_maximal_full_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {a b : Nat} {cs : List (Nat → Bool)} {M : Nat}
    {p : Nat → Bool} (hM : 0 < M) (hmax : Maximal cs M p)
    (hfull : ∀ r : Nat, r < M → p r = true)
    (hp : ∀ r : Nat, r < M → p r = true →
      ClassPaid (fun v => a + b * v) r M) :
    ∀ v : Nat, Q P (a + b * v) :=
  q_of_maximal_full_paid hinv hM hmax hfull hp

/-- Gap localization for a short maximal catalogue: if the
maximal catalogue is not full, the concrete gap residue of
`maximal_gap` is a class this assembly does not pay. -/
theorem exists_unpaid_gap_of_maximal_not_full
    {_f : Nat → Nat} {cs : List (Nat → Bool)} {M : Nat}
    {p : Nat → Bool} (hmax : Maximal cs M p)
    (hnotfull : ¬ ∀ r : Nat, r < M → p r = true) :
    ∃ r : Nat, r < M ∧ p r = false ∧
      ∀ q : Nat → Bool, q ∈ cs → q r = true →
        ∃ s : Nat, s < M ∧ p s = true ∧ q s = false :=
  maximal_gap hmax hnotfull

end ExtremalBridge
