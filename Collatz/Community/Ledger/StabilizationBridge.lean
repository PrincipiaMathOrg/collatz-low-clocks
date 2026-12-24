set_option maxRecDepth 10000
/- Stabilization bridge for shortcut-invariant predicates.

MonotoneCatalogueBridge treats threshold (upward/downward)
catalogues, RefinementBridge and TreeBridge treat staged
refinement of a single catalogue, and CompactnessBridge
treats finite subcovers.  This file is the chain interface:
a sequence of catalogues `p i` on residues `< M` that only
grows (`Chain`: `p i` is contained in `p (i+1)` below `M`).

* Each strict growth step (`StrictSub`: contained, with a
  concrete new residue) raises the covered count by at
  least one (`count_lt_of_strict`), and the count is at
  most `M`.  Hence any `k` consecutive strict steps have
  `k ≤ M` (`strict_steps_le`): there is no chain of 41
  strict improvements inside the 40 Guarded classes.
* Consequently some step `i ≤ M` is stable
  (`exists_stable_step`): `p (i+1)` agrees with `p i` on
  every residue `< M`.  Note the honest scope: a stable
  step is not eventual constancy from that step on -- a
  chain may wait and then grow -- but the total number of
  strict steps, whenever they occur in a consecutive run,
  is bounded by `M`, and once a stage is full every later
  stage is full (`full_forever`).
* The bound is sharp: the prefix chain `p i r = decide
  (r < i)` grows strictly at every step `i < M`, has count
  `min i M`, and first stabilizes exactly at step `M`
  (`prefix_strict`, `count_prefix`, `prefix_not_stable`).
* Payment assembly `q_of_chain_full`: if some stage is
  full and every class it covers is paid, every parameter
  is paid, with Guarded (`82 + 576 * u`, including the
  40-class form) and affine Unified-style row forms, plus
  gap localization.  A short stage, however long the chain
  ran before it, leaves a concrete uncovered residue
  (`exists_uncovered_of_count_lt`).

`Paid B` is the mixed-mode payment disjunction of
MixedCatalogueBridge (arrival / equal-clock merged /
helper), and `hinv` is an explicit binder on every theorem
that needs it (no `variable (inv ...)`).

This is an assembly/interface lemma only.  It exhibits no
chain or payment for any concrete Guarded/Unified family,
pays no residue class, does not prove Guarded 40/40 or
Unified 40/40, discharges neither callback, and does not
prove Collatz. -/

namespace StabilizationBridge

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

/-- `p` is contained in `q` on residues `< M`. -/
def SubCat (p q : Nat → Bool) (M : Nat) : Prop :=
  ∀ r : Nat, r < M → p r = true → q r = true

/-- `p` is strictly contained in `q` below `M`: contained,
with a concrete new residue. -/
def StrictSub (p q : Nat → Bool) (M : Nat) : Prop :=
  SubCat p q M ∧
  ∃ r : Nat, r < M ∧ p r = false ∧ q r = true

/-- A growing chain of catalogues on residues `< M`. -/
def Chain (p : Nat → Nat → Bool) (M : Nat) : Prop :=
  ∀ i : Nat, SubCat (p i) (p (i + 1)) M

/-- The difference catalogue: covered by `q`, not by `p`. -/
def diffCat (p q : Nat → Bool) (r : Nat) : Bool :=
  q r && !(p r)

theorem count_mono_of_sub {p q : Nat → Bool} {M : Nat}
    (h : SubCat p q M) : count p M ≤ count q M := by
  induction M with
  | zero => exact Nat.zero_le 0
  | succ n ih =>
    show count p n + (if p n then 1 else 0)
        ≤ count q n + (if q n then 1 else 0)
    have ih' := ih (fun r hr => h r (by omega))
    by_cases hp : p n = true
    · rw [if_pos hp, if_pos (h n (by omega) hp)]; omega
    · have hp' : p n = false := by
        cases hh : p n with
        | true => exact absurd hh hp
        | false => rfl
      rw [if_neg (by simp [hp'])]
      by_cases hq : q n = true
      · rw [if_pos hq]; omega
      · have hq' : q n = false := by
          cases hh : q n with
          | true => exact absurd hh hq
          | false => rfl
        rw [if_neg (by simp [hq'])]; omega

theorem count_add_diff {p q : Nat → Bool} {M : Nat}
    (h : SubCat p q M) :
    count p M + count (diffCat p q) M = count q M := by
  induction M with
  | zero => rfl
  | succ n ih =>
    show (count p n + (if p n then 1 else 0))
        + (count (diffCat p q) n
            + (if diffCat p q n then 1 else 0))
        = count q n + (if q n then 1 else 0)
    have ih' := ih (fun r hr => h r (by omega))
    have hd : diffCat p q n = (q n && !(p n)) := rfl
    rw [hd]
    by_cases hp : p n = true
    · rw [if_pos hp, if_pos (h n (by omega) hp)]
      simp [hp]
      omega
    · have hp' : p n = false := by
        cases hh : p n with
        | true => exact absurd hh hp
        | false => rfl
      rw [if_neg (by simp [hp'])]
      cases hq : q n <;> simp [hp'] <;> omega

/-- A strict growth step raises the covered count by at
least one: the new residue is counted in the difference. -/
theorem count_lt_of_strict {p q : Nat → Bool} {M : Nat}
    (h : StrictSub p q M) : count p M < count q M := by
  rcases h with ⟨hsub, r, hr, hpr, hqr⟩
  have hdiff : 0 < count (diffCat p q) M :=
    count_pos_of_true hr (by unfold diffCat; rw [hqr, hpr]; rfl)
  have hsum := count_add_diff hsub
  omega

/-- Containment propagates along a chain: stage `i` is
contained in every later stage. -/
theorem sub_of_chain_le {p : Nat → Nat → Bool} {M : Nat}
    (hc : Chain p M) {i j : Nat} (hij : i ≤ j) :
    SubCat (p i) (p j) M := by
  obtain ⟨d, rfl⟩ : ∃ d : Nat, j = i + d := ⟨j - i, by omega⟩
  have key : ∀ d : Nat, SubCat (p i) (p (i + d)) M := by
    intro d
    induction d with
    | zero =>
      intro r _ hr
      simpa using hr
    | succ d ih =>
      intro r hr hpr
      have h1 : p (i + d) r = true := ih r hr hpr
      have h2 := hc (i + d) r hr h1
      have heq : i + (d + 1) = (i + d) + 1 := by omega
      rw [heq]
      exact h2
  exact key d

/-- Counts along a chain never decrease. -/
theorem count_mono_chain {p : Nat → Nat → Bool} {M : Nat}
    (hc : Chain p M) {i j : Nat} (hij : i ≤ j) :
    count (p i) M ≤ count (p j) M :=
  count_mono_of_sub (sub_of_chain_le hc hij)

/-- `k` consecutive strict steps raise the count by at
least `k`. -/
theorem count_add_strict_steps_le {p : Nat → Nat → Bool}
    {M k : Nat}
    (h : ∀ i : Nat, i < k → StrictSub (p i) (p (i + 1)) M) :
    count (p 0) M + k ≤ count (p k) M := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ih' := ih (fun i hi => h i (by omega))
    have hstep : count (p k) M < count (p (k + 1)) M :=
      count_lt_of_strict (h k (by omega))
    omega

/-- Hence a run of strict steps inside `M` residue classes
has length at most `M`: strict improvement cannot continue
indefinitely, and cannot be manufactured by waiting. -/
theorem strict_steps_le {p : Nat → Nat → Bool} {M k : Nat}
    (h : ∀ i : Nat, i < k → StrictSub (p i) (p (i + 1)) M) :
    k ≤ M := by
  have h1 := count_add_strict_steps_le h
  have h2 := count_le (p k) M
  omega

/-- No 41 strict improvements inside the 40 Guarded
classes. -/
theorem not_strict41_guarded40 {p : Nat → Nat → Bool} :
    ¬ ∀ i : Nat, i < 41 → StrictSub (p i) (p (i + 1)) 40 :=
  fun h => by have := strict_steps_le h; omega

/-- Some step `i ≤ M` of any chain is stable: the next
stage agrees with it on every residue `< M`.  (A stable
step need not be eventual constancy from that step on; the
bound is on strict steps, whenever they occur.) -/
theorem exists_stable_step {p : Nat → Nat → Bool} {M : Nat}
    (hc : Chain p M) :
    ∃ i : Nat, i ≤ M ∧
      ∀ r : Nat, r < M → p (i + 1) r = p i r := by
  by_cases hstable :
      ∃ i : Nat, i ≤ M ∧
        ∀ r : Nat, r < M → p (i + 1) r = p i r
  · exact hstable
  · exfalso
    have hstrict : ∀ i : Nat, i < M + 1 →
        StrictSub (p i) (p (i + 1)) M := by
      intro i hi
      refine ⟨hc i, ?_⟩
      by_cases hwit :
          ∃ r : Nat, r < M ∧ p i r = false ∧ p (i + 1) r = true
      · exact hwit
      · exfalso
        apply hstable
        refine ⟨i, by omega, fun r hr => ?_⟩
        cases hpi : p i r with
        | true => exact hc i r hr hpi
        | false =>
          cases hpi1 : p (i + 1) r with
          | false => rfl
          | true => exact absurd ⟨r, hr, hpi, hpi1⟩ hwit
    have := strict_steps_le hstrict
    omega

/-- Once a stage is full, every later stage is full. -/
theorem full_forever {p : Nat → Nat → Bool} {M i : Nat}
    (hc : Chain p M)
    (hfull : ∀ r : Nat, r < M → p i r = true)
    {j : Nat} (hij : i ≤ j) :
    ∀ r : Nat, r < M → p j r = true :=
  fun r hr => sub_of_chain_le hc hij r hr (hfull r hr)

/-- A short stage leaves a concrete uncovered residue,
however long the chain ran before it. -/
theorem exists_uncovered_of_count_lt {p : Nat → Nat → Bool}
    {M i : Nat} (h : count (p i) M < M) :
    ∃ r : Nat, r < M ∧ p i r = false :=
  exists_false_of_count_lt h

/-- The prefix chain: stage `i` covers residues `< i`. -/
def prefixChain (i r : Nat) : Bool := decide (r < i)

theorem prefix_chain (M : Nat) : Chain prefixChain M := by
  intro i r _ hr
  unfold prefixChain at hr ⊢
  rw [decide_eq_true_eq] at hr ⊢
  omega

theorem prefix_strict {M i : Nat} (hi : i < M) :
    StrictSub (prefixChain i) (prefixChain (i + 1)) M := by
  refine ⟨prefix_chain M i, i, hi, ?_, ?_⟩
  · unfold prefixChain
    simp
  · unfold prefixChain
    rw [decide_eq_true_eq]
    omega

theorem count_prefix (i M : Nat) :
    count (prefixChain i) M = min i M := by
  induction M with
  | zero =>
    show 0 = min i 0
    omega
  | succ n ih =>
    show count (prefixChain i) n
        + (if prefixChain i n then 1 else 0) = min i (n + 1)
    rw [ih]
    unfold prefixChain
    by_cases hn : n < i
    · rw [if_pos (by rw [decide_eq_true_eq]; exact hn)]
      omega
    · rw [if_neg (by simp [hn])]
      omega

/-- Sharpness: the prefix chain has no stable step before
step `M`, so the `i ≤ M` bound cannot be improved. -/
theorem prefix_not_stable {M i : Nat} (hi : i < M) :
    ¬ ∀ r : Nat, r < M → prefixChain (i + 1) r
        = prefixChain i r := by
  intro hstable
  have h := hstable i hi
  unfold prefixChain at h
  simp at h

/-- Payment assembly: a full stage whose covered classes
are all paid pays every parameter.  Exhibiting the chain,
its full stage, and the class payments remains the work. -/
theorem q_of_chain_full {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {f : Nat → Nat} {p : Nat → Nat → Bool} {M i : Nat}
    (hM : 0 < M)
    (hfull : ∀ r : Nat, r < M → p i r = true)
    (hp : ∀ r : Nat, r < M → p i r = true →
      ClassPaid f r M) :
    ∀ u : Nat, Q P (f u) := by
  intro u
  have hr : u % M < M := Nat.mod_lt u hM
  exact q_of_paid hinv (hp (u % M) hr (hfull _ hr) u rfl)

/-- Guarded form (`B = 82 + 576 * u`). -/
theorem q_guarded_of_chain_full {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {p : Nat → Nat → Bool} {M i : Nat} (hM : 0 < M)
    (hfull : ∀ r : Nat, r < M → p i r = true)
    (hp : ∀ r : Nat, r < M → p i r = true →
      ClassPaid (fun u => 82 + 576 * u) r M) :
    ∀ u : Nat, Q P (82 + 576 * u) :=
  q_of_chain_full hinv hM hfull hp

/-- Guarded-40 form: a full stage at 40 classes whose
covered classes are paid pays every Guarded parameter. -/
theorem q_guarded40_of_chain_full {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {p : Nat → Nat → Bool} {i : Nat}
    (hfull : ∀ r : Nat, r < 40 → p i r = true)
    (hp : ∀ r : Nat, r < 40 → p i r = true →
      ClassPaid (fun u => 82 + 576 * u) r 40) :
    ∀ u : Nat, Q P (82 + 576 * u) :=
  q_guarded_of_chain_full hinv (by omega) hfull hp

/-- Affine Unified-style row form (`B = a + b * u`). -/
theorem q_affine_of_chain_full {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {p : Nat → Nat → Bool} {M i a b : Nat} (hM : 0 < M)
    (hfull : ∀ r : Nat, r < M → p i r = true)
    (hp : ∀ r : Nat, r < M → p i r = true →
      ClassPaid (fun u => a + b * u) r M) :
    ∀ u : Nat, Q P (a + b * u) :=
  q_of_chain_full hinv hM hfull hp

/-- Gap localization: if some parameter is not paid, under
a full stage some covered class is not paid -- the gap
cannot hide between stages. -/
theorem exists_unpaid_covered_of_not_paid {f : Nat → Nat}
    {p : Nat → Nat → Bool} {M i : Nat} (hM : 0 < M)
    (hfull : ∀ r : Nat, r < M → p i r = true)
    (h : ∃ u : Nat, ¬ Paid (f u)) :
    ∃ r : Nat, r < M ∧ p i r = true ∧
      ¬ ClassPaid f r M := by
  rcases h with ⟨u, hu⟩
  exact ⟨u % M, Nat.mod_lt u hM, hfull _ (Nat.mod_lt u hM),
    fun hcp => hu (hcp u rfl)⟩

end StabilizationBridge
