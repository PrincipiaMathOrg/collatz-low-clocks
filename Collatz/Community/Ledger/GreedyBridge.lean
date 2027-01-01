set_option maxRecDepth 10000
/- Greedy maximal-packing catalogue bridge for
shortcut-invariant predicates.

MatchingBridge (n-814eec8f0f) counts distinct representatives,
InjectionBridge (n-1f7705ece7) relabels catalogues, and
BonferroniBridge (n-43f6242ce3) corrects union counts for
pairwise overlap.  This file is the greedy packing interface:
scan a list of catalogues once, keep a catalogue exactly when
it is disjoint below `M` from everything kept so far (and from
an initial blocked catalogue `u`), skip it otherwise.
Standalone, no imports.

* `greedy M cs u` is the kept sublist, in scan order, and
  `greedy_mem` says every kept catalogue came from `cs`.
* No double counting (`greedy_mult_le_one`): below `M` every
  residue is covered by at most one kept catalogue, and by
  none if the blocked catalogue `u` covers it.  Hence the
  kept counts add exactly to the kept union count
  (`sumCounts_greedy_eq_count_any`), with no overlap
  correction needed -- the opposite extreme from Bonferroni.
* Maximality / hitting (`greedy_hitting`): every catalogue in
  `cs` was either kept, or it meets the blocked catalogue or
  the kept union below `M`.  A skipped catalogue therefore
  cannot be added for free; it shares a class with what is
  already kept.  This is maximality of the packing, not
  maximality of coverage.
* Packing bound (`greedy_packing_bound`): if every catalogue
  in `cs` covers at least `k` classes below `M`, then
  `k * (greedy M cs u).length <= M`; Guarded-40 form
  `k * length <= 40`.  Large catalogues pack few at a time.
* Maximal is not maximum (`greedy_not_maximum`): at `M = 3`
  the catalogues {0,1}, {0,2}, {1,2} have full union, but
  greedy keeps only {0,1} and leaves class 2 uncovered.
  Greedy maximality alone never proves fullness; the kept
  union must still be checked class by class.
* Payment assembly `q_of_greedy_full` pays every parameter
  once the kept union is full below `M` and its covered
  classes are paid, with Guarded (`82 + 576 * u`, including
  the 40-class form) and affine Unified-style row forms, plus
  gap localization.  Exhibiting concrete catalogues, proving
  the kept union full, and paying its classes remains the
  work; greedy selection alone pays nothing.

`Paid B` is the mixed-mode payment disjunction of
MixedCatalogueBridge (arrival / equal-clock merged /
helper), and `hinv` is an explicit binder on every theorem
that needs it (no `variable (inv ...)`).

This is an assembly/interface lemma only.  It exhibits no
catalogue for a concrete Guarded/Unified family, pays no
residue class, does not prove Guarded 40/40 or
Unified 40/40, discharges neither callback, and does not
prove Collatz. -/


namespace GreedyBridge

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

/-- Multiplicity: number of catalogues in `cs` covering `r`. -/
def mult : List (Nat → Bool) → Nat → Nat
  | [], _ => 0
  | p :: cs, r => (if p r then 1 else 0) + mult cs r

/-- Covered by at least one catalogue in `cs`. -/
def anyCat (cs : List (Nat → Bool)) (r : Nat) : Bool :=
  decide (0 < mult cs r)

/-- Sum of the individual catalogue counts below `M`. -/
def sumCounts : List (Nat → Bool) → Nat → Nat
  | [], _ => 0
  | p :: cs, M => count p M + sumCounts cs M

/-- Union of two catalogues. -/
def orCat (p q : Nat → Bool) (r : Nat) : Bool := p r || q r

/-- `disjointUpTo p q M`: no residue below `M` is covered by
both `p` and `q` (decidable scan). -/
def disjointUpTo (p q : Nat → Bool) : Nat → Bool
  | 0 => true
  | M + 1 => disjointUpTo p q M && !(p M && q M)

/-- Greedy maximal packing: scan `cs`, keep a catalogue iff it
is disjoint below `M` from the blocked catalogue `u` (which
accumulates the union of everything kept so far). -/
def greedy (M : Nat) : List (Nat → Bool) → (Nat → Bool) →
    List (Nat → Bool)
  | [], _ => []
  | p :: cs, u =>
    if disjointUpTo p u M then p :: greedy M cs (orCat p u)
    else greedy M cs u

theorem count_le (p : Nat → Bool) (M : Nat) : count p M ≤ M := by
  induction M with
  | zero => exact Nat.zero_le 0
  | succ n ih =>
    show count p n + (if p n then 1 else 0) ≤ n + 1
    split <;> omega

theorem disjointUpTo_true_iff {p q : Nat → Bool} :
    ∀ {M : Nat}, disjointUpTo p q M = true ↔
      ∀ r : Nat, r < M → ¬ (p r = true ∧ q r = true) := by
  intro M
  induction M with
  | zero =>
    constructor
    · intro _ r hr; omega
    · intro _; rfl
  | succ n ih =>
    constructor
    · intro h r hr
      have h' : disjointUpTo p q n = true ∧ !(p n && q n) = true := by
        have := h
        unfold disjointUpTo at this
        exact Bool.and_eq_true_iff.mp this
      by_cases hrn : r = n
      · subst hrn
        intro hboth
        rw [hboth.1, hboth.2] at h'
        simp at h'
      · exact (ih.mp h'.1) r (by omega)
    · intro h
      unfold disjointUpTo
      rw [Bool.and_eq_true_iff]
      constructor
      · exact ih.mpr (fun r hr => h r (by omega))
      · by_cases hp : p n = true
        · by_cases hq : q n = true
          · exact absurd ⟨hp, hq⟩ (h n (by omega))
          · have : q n = false := by
              cases hqn : q n with
              | false => rfl
              | true => exact absurd hqn hq
            rw [hp, this]; rfl
        · have : p n = false := by
            cases hpn : p n with
            | false => rfl
            | true => exact absurd hpn hp
          rw [this]; rfl

/-- A failed disjointness scan exhibits a shared class. -/
theorem exists_inter_of_disjointUpTo_false {p q : Nat → Bool}
    {M : Nat} (h : disjointUpTo p q M = false) :
    ∃ r : Nat, r < M ∧ p r = true ∧ q r = true := by
  rcases Classical.em
      (∃ r : Nat, r < M ∧ p r = true ∧ q r = true) with hc | hc
  · exact hc
  · exfalso
    have htrue : disjointUpTo p q M = true :=
      disjointUpTo_true_iff.mpr
        (fun r hr hboth => hc ⟨r, hr, hboth.1, hboth.2⟩)
    rw [htrue] at h
    exact Bool.noConfusion h

/-- Kept catalogues come from the scanned list. -/
theorem greedy_mem {M : Nat} :
    ∀ (cs : List (Nat → Bool)) (u q : Nat → Bool),
      q ∈ greedy M cs u → q ∈ cs := by
  intro cs
  induction cs with
  | nil => intro u q h; exact absurd h (by simp [greedy])
  | cons p cs ih =>
    intro u q h
    unfold greedy at h
    split at h
    · cases h with
      | head => exact List.Mem.head cs
      | tail _ htail => exact List.Mem.tail p (ih _ q htail)
    · exact List.Mem.tail p (ih _ q h)

/-- No double counting: below `M`, a residue is covered by at
most one kept catalogue, and by none if blocked. -/
theorem greedy_mult_le_one {M : Nat} :
    ∀ (cs : List (Nat → Bool)) (u : Nat → Bool) (r : Nat),
      r < M → (u r = true → mult (greedy M cs u) r = 0) ∧
        mult (greedy M cs u) r ≤ 1 := by
  intro cs
  induction cs with
  | nil =>
    intro u r _
    exact ⟨fun _ => rfl, Nat.zero_le 1⟩
  | cons p cs ih =>
    intro u r hr
    by_cases hd : disjointUpTo p u M = true
    · unfold greedy
      rw [if_pos hd]
      -- p kept; blocked set grows to `orCat p u`
      have hdisj := disjointUpTo_true_iff.mp hd r hr
      have ih' := ih (orCat p u) r hr
      constructor
      · intro hu
        show (if p r then 1 else 0) + mult (greedy M cs (orCat p u)) r = 0
        have hpr : p r = false := by
          cases hpr : p r with
          | false => rfl
          | true => exact absurd ⟨hpr, hu⟩ hdisj
        rw [hpr]
        simp
        exact ih'.1 (by unfold orCat; rw [hu]; simp)
      · show (if p r then 1 else 0) +
            mult (greedy M cs (orCat p u)) r ≤ 1
        cases hpr : p r with
        | false => simp [ih'.2]
        | true =>
          have htail : mult (greedy M cs (orCat p u)) r = 0 :=
            ih'.1 (by unfold orCat; rw [hpr]; rfl)
          rw [htail]; simp
    · unfold greedy
      rw [if_neg hd]
      exact ih u r hr

/-- Maximality: every scanned catalogue was kept, or it meets
the blocked catalogue or the kept union below `M`. -/
theorem greedy_hitting {M : Nat} :
    ∀ (cs : List (Nat → Bool)) (u p : Nat → Bool),
      p ∈ cs →
      p ∈ greedy M cs u ∨
        ∃ r : Nat, r < M ∧ p r = true ∧
          (u r = true ∨ anyCat (greedy M cs u) r = true) := by
  intro cs
  induction cs with
  | nil => intro u p hp; cases hp
  | cons a cs ih =>
    intro u p hp
    by_cases hd : disjointUpTo a u M = true
    · unfold greedy
      rw [if_pos hd]
      cases hp with
      | head => exact Or.inl (List.Mem.head _)
      | tail _ htail =>
        rcases ih (orCat a u) p htail with hmem | ⟨r, hr, hpr, hcov⟩
        · exact Or.inl (List.Mem.tail a hmem)
        · refine Or.inr ⟨r, hr, hpr, ?_⟩
          rcases hcov with hor | hany
          · unfold orCat at hor
            cases har : a r with
            | true =>
              refine Or.inr ?_
              unfold anyCat
              show decide (0 < (if a r then 1 else 0) +
                mult (greedy M cs (orCat a u)) r) = true
              rw [har]; simp; omega
            | false =>
              refine Or.inl ?_
              rw [har] at hor
              simpa using hor
          · refine Or.inr ?_
            unfold anyCat at hany ⊢
            show decide (0 < (if a r then 1 else 0) +
              mult (greedy M cs (orCat a u)) r) = true
            have hpos : 0 < mult (greedy M cs (orCat a u)) r := by
              cases hm : mult (greedy M cs (orCat a u)) r with
              | zero => rw [hm] at hany; simp at hany
              | succ k => exact Nat.succ_pos k
            by_cases har2 : a r = true <;> simp [har2] <;> omega
    · unfold greedy
      rw [if_neg hd]
      cases hp with
      | head =>
        refine Or.inr ?_
        have hfalse : disjointUpTo a u M = false := by
          cases hdf : disjointUpTo a u M with
          | false => rfl
          | true => exact absurd hdf hd
        rcases exists_inter_of_disjointUpTo_false hfalse with
          ⟨r, hr, har, hur⟩
        exact ⟨r, hr, har, Or.inl hur⟩
      | tail _ htail => exact ih u p htail

theorem sumCounts_zero : ∀ (cs : List (Nat → Bool)),
    sumCounts cs 0 = 0 := by
  intro cs
  induction cs with
  | nil => rfl
  | cons p cs ih => show count p 0 + sumCounts cs 0 = 0; rw [ih]; rfl

theorem sumCounts_succ (cs : List (Nat → Bool)) (M : Nat) :
    sumCounts cs (M + 1) = sumCounts cs M + mult cs M := by
  induction cs with
  | nil => rfl
  | cons p cs ih =>
    show count p (M + 1) + sumCounts cs (M + 1) =
      (count p M + sumCounts cs M) + ((if p M then 1 else 0) + mult cs M)
    show (count p M + (if p M then 1 else 0)) + sumCounts cs (M + 1) = _
    rw [ih]; omega

/-- With multiplicity at most one, counts add exactly to the
union count: no overlap correction. -/
theorem sumCounts_eq_count_any_of_mult_le_one
    {cs : List (Nat → Bool)} :
    ∀ {M : Nat}, (∀ r : Nat, r < M → mult cs r ≤ 1) →
      sumCounts cs M = count (anyCat cs) M := by
  intro M
  induction M with
  | zero => intro _; rw [sumCounts_zero]; rfl
  | succ n ih =>
    intro h
    rw [sumCounts_succ, ih (fun r hr => h r (by omega))]
    show count (anyCat cs) n + mult cs n =
      count (anyCat cs) n + (if anyCat cs n then 1 else 0)
    have hle := h n (by omega)
    unfold anyCat
    cases hm : mult cs n with
    | zero => simp
    | succ k =>
      have : k = 0 := by omega
      subst this; simp

/-- Kept counts add exactly to the kept union count. -/
theorem sumCounts_greedy_eq_count_any (M : Nat)
    (cs : List (Nat → Bool)) (u : Nat → Bool) :
    sumCounts (greedy M cs u) M = count (anyCat (greedy M cs u)) M :=
  sumCounts_eq_count_any_of_mult_le_one
    (fun r hr => (greedy_mult_le_one cs u r hr).2)

theorem mul_length_le_sumCounts {k M : Nat} :
    ∀ (cs : List (Nat → Bool)),
      (∀ p : Nat → Bool, p ∈ cs → k ≤ count p M) →
      k * cs.length ≤ sumCounts cs M := by
  intro cs
  induction cs with
  | nil => intro _; simp [sumCounts]
  | cons p cs ih =>
    intro h
    have hp := h p (List.Mem.head cs)
    have htail := ih (fun q hq => h q (List.Mem.tail p hq))
    show k * (cs.length + 1) ≤ count p M + sumCounts cs M
    rw [Nat.mul_succ]
    omega

/-- Packing bound: catalogues covering at least `k` classes
each pack at most `M / k` at a time (stated without division). -/
theorem greedy_packing_bound {k M : Nat}
    {cs : List (Nat → Bool)} {u : Nat → Bool}
    (h : ∀ p : Nat → Bool, p ∈ cs → k ≤ count p M) :
    k * (greedy M cs u).length ≤ M := by
  have h1 : k * (greedy M cs u).length ≤
      sumCounts (greedy M cs u) M :=
    mul_length_le_sumCounts _
      (fun p hp => h p (greedy_mem cs u p hp))
  rw [sumCounts_greedy_eq_count_any] at h1
  exact Nat.le_trans h1 (count_le _ M)

/-- Guarded-40 packing bound. -/
theorem greedy_packing_bound_guarded40 {k : Nat}
    {cs : List (Nat → Bool)} {u : Nat → Bool}
    (h : ∀ p : Nat → Bool, p ∈ cs → k ≤ count p 40) :
    k * (greedy 40 cs u).length ≤ 40 :=
  greedy_packing_bound h

/-- Maximal is not maximum: {0,1}, {0,2}, {1,2} at `M = 3`
have full union, but greedy keeps only {0,1}. -/
theorem greedy_not_maximum :
    count (anyCat [fun r => decide (r = 0 ∨ r = 1),
       fun r => decide (r = 0 ∨ r = 2),
       fun r => decide (r = 1 ∨ r = 2)]) 3 = 3 ∧
      count (anyCat (greedy 3 [fun r => decide (r = 0 ∨ r = 1),
       fun r => decide (r = 0 ∨ r = 2),
       fun r => decide (r = 1 ∨ r = 2)] (fun _ => false))) 3 = 2 := by
  decide

/-- Payment assembly: kept union full below `M` and its covered
classes paid pays every parameter. -/
theorem q_of_greedy_full {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {f : Nat → Nat} {cs : List (Nat → Bool)}
    {u : Nat → Bool} {M : Nat} (hM : 0 < M)
    (hfull : ∀ r : Nat, r < M → anyCat (greedy M cs u) r = true)
    (hp : ∀ r : Nat, r < M → anyCat (greedy M cs u) r = true →
      ClassPaid f r M) :
    ∀ v : Nat, Q P (f v) := by
  intro v
  have hr : v % M < M := Nat.mod_lt v hM
  exact q_of_paid hinv (hp (v % M) hr (hfull (v % M) hr) v rfl)

/-- Guarded form: family `82 + 576 * v`. -/
theorem q_guarded_of_greedy_full {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {cs : List (Nat → Bool)} {u : Nat → Bool} {M : Nat}
    (hM : 0 < M)
    (hfull : ∀ r : Nat, r < M → anyCat (greedy M cs u) r = true)
    (hp : ∀ r : Nat, r < M → anyCat (greedy M cs u) r = true →
      ClassPaid (fun v => 82 + 576 * v) r M) :
    ∀ v : Nat, Q P (82 + 576 * v) :=
  q_of_greedy_full hinv hM hfull hp

/-- Guarded-40 form. -/
theorem q_guarded40_of_greedy_full {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {cs : List (Nat → Bool)} {u : Nat → Bool}
    (hfull : ∀ r : Nat, r < 40 → anyCat (greedy 40 cs u) r = true)
    (hp : ∀ r : Nat, r < 40 → anyCat (greedy 40 cs u) r = true →
      ClassPaid (fun v => 82 + 576 * v) r 40) :
    ∀ v : Nat, Q P (82 + 576 * v) :=
  q_of_greedy_full hinv (by decide) hfull hp

/-- Affine Unified-style row form: family `a + b * v`. -/
theorem q_affine_of_greedy_full {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {a b : Nat} {cs : List (Nat → Bool)} {u : Nat → Bool}
    {M : Nat} (hM : 0 < M)
    (hfull : ∀ r : Nat, r < M → anyCat (greedy M cs u) r = true)
    (hp : ∀ r : Nat, r < M → anyCat (greedy M cs u) r = true →
      ClassPaid (fun v => a + b * v) r M) :
    ∀ v : Nat, Q P (a + b * v) :=
  q_of_greedy_full hinv hM hfull hp

/-- Gap localization: if some parameter is not paid, its
residue class is not paid. -/
theorem exists_unpaid_class_of_not_paid {f : Nat → Nat} {M : Nat}
    (hM : 0 < M) (h : ∃ v : Nat, ¬ Paid (f v)) :
    ∃ r : Nat, r < M ∧ ¬ ClassPaid f r M := by
  rcases h with ⟨v, hv⟩
  exact ⟨v % M, Nat.mod_lt v hM, fun hcp => hv (hcp v rfl)⟩

end GreedyBridge
