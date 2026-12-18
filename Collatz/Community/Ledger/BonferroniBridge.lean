set_option maxRecDepth 10000
/- Bonferroni (second-order inclusion-exclusion) catalogue
bridge for shortcut-invariant predicates.

UnionBoundBridge (n-92eb0ed617) bounds a union above by
the sum of counts, OverlapBridge (n-236d4436cc) treats two
catalogues, SecondMomentBridge (n-1f79b3e4e8) gives
2 * first moment <= covered + second moment, and
LayerCakeBridge (n-723a7855bc) decomposes total incidence
by coverage levels.  This file is the sharp second-order
truncation of inclusion-exclusion for a list of
catalogues: covered count is at least the sum of the
individual counts minus the sum over pairs of the pairwise
intersection counts.  Standalone, no imports.

* `mult cs r` is the number of catalogues in `cs` covering
  `r`; `pairMult cs r` is the number of unordered pairs of
  catalogues in `cs` both covering `r`, i.e. C(mult, 2)
  (`mult_sq_eq`: mult^2 = mult + 2 * pairMult).
  `sumMult` is the first moment (= `sumCounts`, the sum of
  individual counts) and `sumPair` is the total pairwise
  overlap below `M`.
* Pointwise Bonferroni (`mult_le_indicator_add_pairMult`):
  mult <= covered-indicator + pairMult, since for
  multiplicity c this is c <= 1 + C(c,2), with equality
  iff c <= 2 (`mult_eq_indicator_add_pairMult_of_le_two`).
  Summed (`sumMult_le_count_any_add_sumPair`):
  sum of counts <= covered + pairwise overlap, i.e.
  covered >= sum of counts - pairwise overlap.  This is
  strictly stronger than the second-moment bound, which
  only yields sum of counts <= covered + 2 * pairwise
  overlap via mult^2 = mult + 2 * pairMult.
* Full-coverage criterion (`any_full_of_bonferroni`): if
  M + sumPair cs M <= sumMult cs M then the union is full
  below M.  The criterion is sufficient, not necessary: triple
  overlap creates slack, so sumMult below M + sumPair
  forces a concrete uncovered residue or a residue of
  multiplicity at least 3
  (`exists_uncovered_or_triple_of_sumMult_lt`, Guarded-40
  form included).  Unlike the
  second-moment criterion, overlap is allowed here: it
  just has to be paid for by excess first moment.
* No-overlap characterization: `sumPair cs M = 0` iff
  every multiplicity below M is at most 1
  (`mult_le_one_of_sumPair_eq_zero`,
  `sumPair_eq_zero_of_mult_le_one`), recovering the
  disjoint case where covered = sum of counts exactly.
* Sharpness: a single catalogue has pairMult 0 and
  equality throughout; two identical full catalogues have
  sumMult = 2M, covered = M, sumPair = M, so the bound is
  attained with maximal overlap (`bonferroni_sharp`).
* Payment assembly `q_of_bonferroni_full` then pays every
  parameter from paid covered classes, with Guarded
  (`82 + 576 * u`, including the 40-class form) and
  affine Unified-style row forms.  Exhibiting concrete
  catalogues meeting the criterion and paying their
  covered classes remains the work; the inequality alone
  pays nothing.

`Paid B` is the mixed-mode payment disjunction of
MixedCatalogueBridge (arrival / equal-clock merged /
helper), and `hinv` is an explicit binder on every
theorem that needs it (no `variable (inv ...)`).

This is an assembly/interface lemma only.  It exhibits
no catalogue for a concrete Guarded/Unified family,
pays no residue class, does not prove Guarded 40/40 or
Unified 40/40, discharges neither callback, and does
not prove Collatz. -/

namespace BonferroniBridge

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

/-- Pair multiplicity: number of unordered pairs of
catalogues in `cs` both covering `r`. -/
def pairMult : List (Nat → Bool) → Nat → Nat
  | [], _ => 0
  | p :: cs, r => (if p r then mult cs r else 0) + pairMult cs r

/-- Covered by at least one catalogue in `cs`. -/
def anyCat (cs : List (Nat → Bool)) (r : Nat) : Bool :=
  decide (0 < mult cs r)

/-- First moment below `M`: total coverage incidences. -/
def sumMult (cs : List (Nat → Bool)) : Nat → Nat
  | 0 => 0
  | M + 1 => sumMult cs M + mult cs M

/-- Total pairwise overlap below `M`. -/
def sumPair (cs : List (Nat → Bool)) : Nat → Nat
  | 0 => 0
  | M + 1 => sumPair cs M + pairMult cs M

/-- Sum of the individual catalogue counts below `M`. -/
def sumCounts : List (Nat → Bool) → Nat → Nat
  | [], _ => 0
  | p :: cs, M => count p M + sumCounts cs M

theorem count_le (p : Nat → Bool) (M : Nat) : count p M ≤ M := by
  induction M with
  | zero => exact Nat.zero_le 0
  | succ n ih =>
    show count p n + (if p n then 1 else 0) ≤ n + 1
    split <;> omega

theorem count_eq_of_all_true {p : Nat → Bool} {M : Nat}
    (h : ∀ r : Nat, r < M → p r = true) : count p M = M := by
  induction M with
  | zero => rfl
  | succ n ih =>
    show count p n + (if p n then 1 else 0) = n + 1
    rw [ih (fun r hr => h r (by omega)), h n (by omega)]
    simp

theorem all_true_of_count_eq {p : Nat → Bool} {M : Nat}
    (h : count p M = M) : ∀ r : Nat, r < M → p r = true := by
  induction M with
  | zero => intro r hr; omega
  | succ n ih =>
    intro r hr
    have hstep : count p n + (if p n then 1 else 0) = n + 1 := h
    have hle := count_le p n
    have hn : p n = true := by
      by_cases hp : p n = true
      · exact hp
      · have : p n = false := by
          cases hpn : p n with
          | false => rfl
          | true => exact absurd hpn hp
        rw [this] at hstep; simp at hstep; omega
    have hprev : count p n = n := by
      rw [hn] at hstep; simp at hstep; omega
    by_cases hrM : r = n
    · rw [hrM]; exact hn
    · exact ih hprev r (by omega)

theorem sumCounts_succ (cs : List (Nat → Bool)) (M : Nat) :
    sumCounts cs (M + 1) = sumCounts cs M + mult cs M := by
  induction cs with
  | nil => rfl
  | cons p cs ih =>
    show (count p (M + 1) + sumCounts cs (M + 1))
        = (count p M + sumCounts cs M) + mult (p :: cs) M
    have hc : count p (M + 1) = count p M + (if p M then 1 else 0) := rfl
    have hm : mult (p :: cs) M = (if p M then 1 else 0) + mult cs M := rfl
    omega

/-- The first moment is the sum of the individual counts:
it counts incidences, not distinct residues. -/
theorem sumMult_eq_sumCounts (cs : List (Nat → Bool)) (M : Nat) :
    sumMult cs M = sumCounts cs M := by
  induction M with
  | zero =>
    induction cs with
    | nil => rfl
    | cons p cs ih =>
      show sumMult (p :: cs) 0 = count p 0 + sumCounts cs 0
      have hz : sumCounts cs 0 = 0 := ih.symm
      simp [sumMult, count, hz]
  | succ M ih =>
    show sumMult cs M + mult cs M = sumCounts cs (M + 1)
    rw [sumCounts_succ, ih]

/-- Pair multiplicity is `C(mult, 2)`:
`mult^2 = mult + 2 * pairMult`. -/
theorem mult_sq_eq (cs : List (Nat → Bool)) (r : Nat) :
    mult cs r * mult cs r = mult cs r + 2 * pairMult cs r := by
  induction cs with
  | nil => rfl
  | cons p cs ih =>
    by_cases hp : p r = true
    · have hm : mult (p :: cs) r = 1 + mult cs r := by
        show (if p r then 1 else 0) + mult cs r = 1 + mult cs r
        rw [hp]; simp
      have hpair : pairMult (p :: cs) r
          = mult cs r + pairMult cs r := by
        show (if p r then mult cs r else 0) + pairMult cs r
            = mult cs r + pairMult cs r
        rw [hp]; simp
      rw [hm, hpair]
      have hexp : (1 + mult cs r) * (1 + mult cs r)
          = 1 + 2 * mult cs r + mult cs r * mult cs r := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        simp [Nat.mul_comm]
        omega
      omega
    · have hpf : p r = false := by
        cases hpn : p r with
        | false => rfl
        | true => exact absurd hpn hp
      have hm : mult (p :: cs) r = mult cs r := by
        show (if p r then 1 else 0) + mult cs r = mult cs r
        rw [hpf]; simp
      have hpair : pairMult (p :: cs) r = pairMult cs r := by
        show (if p r then mult cs r else 0) + pairMult cs r
            = pairMult cs r
        rw [hpf]; simp
      rw [hm, hpair]
      exact ih

/-- Pointwise Bonferroni: multiplicity is at most the
covered indicator plus pair multiplicity. -/
theorem mult_le_indicator_add_pairMult
    (cs : List (Nat → Bool)) (r : Nat) :
    mult cs r ≤ (if anyCat cs r then 1 else 0) + pairMult cs r := by
  induction cs with
  | nil => simp [mult, pairMult, anyCat]
  | cons p cs ih =>
    by_cases hp : p r = true
    · have hm : mult (p :: cs) r = 1 + mult cs r := by
        show (if p r then 1 else 0) + mult cs r = 1 + mult cs r
        rw [hp]; simp
      have hpair : pairMult (p :: cs) r
          = mult cs r + pairMult cs r := by
        show (if p r then mult cs r else 0) + pairMult cs r
            = mult cs r + pairMult cs r
        rw [hp]; simp
      have ha : anyCat (p :: cs) r = true := by
        show decide (0 < mult (p :: cs) r) = true
        rw [decide_eq_true_eq, hm]; omega
      rw [hm, hpair, ha]; simp
    · have hpf : p r = false := by
        cases hpn : p r with
        | false => rfl
        | true => exact absurd hpn hp
      have hm : mult (p :: cs) r = mult cs r := by
        show (if p r then 1 else 0) + mult cs r = mult cs r
        rw [hpf]; simp
      have hpair : pairMult (p :: cs) r = pairMult cs r := by
        show (if p r then mult cs r else 0) + pairMult cs r
            = pairMult cs r
        rw [hpf]; simp
      have ha : anyCat (p :: cs) r = anyCat cs r := by
        show decide (0 < mult (p :: cs) r) = decide (0 < mult cs r)
        rw [hm]
      rw [hm, hpair, ha]
      exact ih

/-- Equality in pointwise Bonferroni when multiplicity
is at most 2: no triple overlap, no slack. -/
theorem mult_eq_indicator_add_pairMult_of_le_two
    {cs : List (Nat → Bool)} {r : Nat} (h : mult cs r ≤ 2) :
    mult cs r = (if anyCat cs r then 1 else 0) + pairMult cs r := by
  have hsq := mult_sq_eq cs r
  by_cases h0 : mult cs r = 0
  · have ha : anyCat cs r = false := by
      show decide (0 < mult cs r) = false
      rw [h0]; decide
    rw [h0] at hsq
    simp at hsq
    rw [ha, h0]
    simp
    omega
  · have ha : anyCat cs r = true := by
      show decide (0 < mult cs r) = true
      rw [decide_eq_true_eq]; omega
    rw [ha]
    simp only [ite_true]
    by_cases h1 : mult cs r = 1
    · rw [h1] at hsq ⊢; omega
    · have h2 : mult cs r = 2 := by omega
      rw [h2] at hsq ⊢; omega

/-- Summed Bonferroni: sum of individual counts is at most
covered count plus total pairwise overlap.  Equivalently
covered >= sum of counts - pairwise overlap. -/
theorem sumMult_le_count_any_add_sumPair
    (cs : List (Nat → Bool)) (M : Nat) :
    sumMult cs M ≤ count (anyCat cs) M + sumPair cs M := by
  induction M with
  | zero => exact Nat.zero_le 0
  | succ n ih =>
    show sumMult cs n + mult cs n
        ≤ (count (anyCat cs) n + (if anyCat cs n then 1 else 0))
          + (sumPair cs n + pairMult cs n)
    have h := mult_le_indicator_add_pairMult cs n
    omega

/-- Full-coverage criterion: first moment at least
`M + sumPair` forces the union full below `M`, with
overlap allowed as long as excess incidence pays for it. -/
theorem any_full_of_bonferroni {cs : List (Nat → Bool)} {M : Nat}
    (h : M + sumPair cs M ≤ sumMult cs M) :
    ∀ r : Nat, r < M → anyCat cs r = true := by
  have hbonf := sumMult_le_count_any_add_sumPair cs M
  have hle := count_le (anyCat cs) M
  have hcount : count (anyCat cs) M = M := by omega
  exact all_true_of_count_eq hcount

/-- Guarded-40 full-coverage criterion. -/
theorem any_full_guarded40_of_bonferroni {cs : List (Nat → Bool)}
    (h : 40 + sumPair cs 40 ≤ sumMult cs 40) :
    ∀ r : Nat, r < 40 → anyCat cs r = true :=
  any_full_of_bonferroni h

/-- No slack when every residue is covered with
multiplicity at most 2: first moment is exactly
`M + sumPair`. -/
theorem sumMult_eq_of_one_le_mult_le_two
    {cs : List (Nat → Bool)} {M : Nat}
    (h : ∀ r : Nat, r < M → 1 ≤ mult cs r ∧ mult cs r ≤ 2) :
    sumMult cs M = M + sumPair cs M := by
  induction M with
  | zero => rfl
  | succ n ih =>
    have ih' := ih (fun r hr => h r (by omega))
    show sumMult cs n + mult cs n
        = (n + 1) + (sumPair cs n + pairMult cs n)
    have hn := h n (by omega)
    have hpt := mult_eq_indicator_add_pairMult_of_le_two hn.2
    have ha : anyCat cs n = true := by
      show decide (0 < mult cs n) = true
      rw [decide_eq_true_eq]; omega
    rw [ha] at hpt
    simp at hpt
    omega

/-- Slack localization: first moment below `M + sumPair`
forces a concrete uncovered residue or a residue of
multiplicity at least 3 (triple overlap is exactly the
slack in Bonferroni). -/
theorem exists_uncovered_or_triple_of_sumMult_lt
    {cs : List (Nat → Bool)} {M : Nat}
    (h : sumMult cs M < M + sumPair cs M) :
    (∃ r : Nat, r < M ∧ mult cs r = 0)
      ∨ (∃ r : Nat, r < M ∧ 3 ≤ mult cs r) := by
  by_cases hc : ∃ r : Nat, r < M ∧ mult cs r = 0
  · exact Or.inl hc
  · by_cases ht : ∃ r : Nat, r < M ∧ 3 ≤ mult cs r
    · exact Or.inr ht
    · exfalso
      have h12 : ∀ r : Nat, r < M
          → 1 ≤ mult cs r ∧ mult cs r ≤ 2 := by
        intro r hr
        constructor
        · by_cases hz : mult cs r = 0
          · exact absurd ⟨r, hr, hz⟩ hc
          · omega
        · by_cases h3 : 3 ≤ mult cs r
          · exact absurd ⟨r, hr, h3⟩ ht
          · omega
      have heq := sumMult_eq_of_one_le_mult_le_two h12
      omega

/-- Guarded-40 slack localization form. -/
theorem exists_uncovered_or_triple_guarded40_of_sumMult_lt
    {cs : List (Nat → Bool)}
    (h : sumMult cs 40 < 40 + sumPair cs 40) :
    (∃ r : Nat, r < 40 ∧ mult cs r = 0)
      ∨ (∃ r : Nat, r < 40 ∧ 3 ≤ mult cs r) :=
  exists_uncovered_or_triple_of_sumMult_lt h

theorem pairMult_eq_zero_of_mult_le_one
    {cs : List (Nat → Bool)} {r : Nat} (h : mult cs r ≤ 1) :
    pairMult cs r = 0 := by
  have hsq := mult_sq_eq cs r
  by_cases h0 : mult cs r = 0
  · rw [h0] at hsq; simp at hsq; omega
  · have h1 : mult cs r = 1 := by omega
    rw [h1] at hsq; omega

theorem mult_le_one_of_pairMult_eq_zero
    {cs : List (Nat → Bool)} {r : Nat} (h : pairMult cs r = 0) :
    mult cs r ≤ 1 := by
  have hsq := mult_sq_eq cs r
  rw [h] at hsq
  by_cases hc : mult cs r ≤ 1
  · exact hc
  · have hc2 : 2 ≤ mult cs r := by omega
    have h2 : 2 * mult cs r ≤ mult cs r * mult cs r :=
      Nat.mul_le_mul_right (mult cs r) hc2
    simp at hsq
    omega

/-- No pairwise overlap below `M` iff every multiplicity
below `M` is at most 1: the catalogues are pairwise
disjoint there. -/
theorem mult_le_one_of_sumPair_eq_zero
    {cs : List (Nat → Bool)} {M : Nat} (h : sumPair cs M = 0) :
    ∀ r : Nat, r < M → mult cs r ≤ 1 := by
  revert h
  induction M with
  | zero => intro _ r hr; omega
  | succ n ih =>
    intro h r hr
    have hstep : sumPair cs n + pairMult cs n = 0 := h
    have hprev : sumPair cs n = 0 := by omega
    have hn : pairMult cs n = 0 := by omega
    by_cases hrM : r = n
    · rw [hrM]; exact mult_le_one_of_pairMult_eq_zero hn
    · exact ih hprev r (by omega)

theorem sumPair_eq_zero_of_mult_le_one
    {cs : List (Nat → Bool)} {M : Nat}
    (h : ∀ r : Nat, r < M → mult cs r ≤ 1) :
    sumPair cs M = 0 := by
  induction M with
  | zero => rfl
  | succ n ih =>
    show sumPair cs n + pairMult cs n = 0
    rw [ih (fun r hr => h r (by omega)),
      pairMult_eq_zero_of_mult_le_one (h n (by omega))]

/-- Sharpness, single catalogue: no pairs, equality. -/
theorem bonferroni_sharp_single (p : Nat → Bool) (M : Nat) :
    sumMult [p] M = count (anyCat [p]) M + sumPair [p] M := by
  induction M with
  | zero => rfl
  | succ n ih =>
    show sumMult [p] n + mult [p] n
        = (count (anyCat [p]) n + (if anyCat [p] n then 1 else 0))
          + (sumPair [p] n + pairMult [p] n)
    have hpair : pairMult [p] n = 0 := by
      show (if p n then mult [] n else 0) + pairMult [] n = 0
      simp [mult, pairMult]
    have hmult : mult [p] n = (if p n then 1 else 0) := by
      show (if p n then 1 else 0) + mult [] n = (if p n then 1 else 0)
      simp [mult]
    have hany : anyCat [p] n = p n := by
      show decide (0 < mult [p] n) = p n
      rw [hmult]
      cases hpn : p n with
      | false => decide
      | true => decide
    rw [hpair, hmult, hany]
    omega

/-- Sharpness, two identical full catalogues: maximal
overlap, and the Bonferroni bound is attained exactly:
`2M = M + M`. -/
theorem bonferroni_sharp_two_full (M : Nat) :
    sumMult [fun _ => true, fun _ => true] M
      = count (anyCat [fun _ => true, fun _ => true]) M
        + sumPair [fun _ => true, fun _ => true] M := by
  induction M with
  | zero => rfl
  | succ n ih =>
    show sumMult [fun _ => true, fun _ => true] n
          + mult [fun _ => true, fun _ => true] n
        = (count (anyCat [fun _ => true, fun _ => true]) n
            + (if anyCat [fun _ => true, fun _ => true] n
                then 1 else 0))
          + (sumPair [fun _ => true, fun _ => true] n
            + pairMult [fun _ => true, fun _ => true] n)
    have hmult : mult [fun _ => true, fun _ => true] n = 2 := rfl
    have hpair : pairMult [fun _ => true, fun _ => true] n = 1 := rfl
    have hany : anyCat [fun _ => true, fun _ => true] n = true := rfl
    rw [hmult, hpair, hany]
    simp
    omega

/-- Payment assembly from the Bonferroni criterion: paid
covered classes plus the moment bound pay every
parameter. -/
theorem q_of_bonferroni_full {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {f : Nat → Nat} {cs : List (Nat → Bool)} {M : Nat} (hM : 0 < M)
    (hbonf : M + sumPair cs M ≤ sumMult cs M)
    (hp : ∀ r : Nat, r < M → anyCat cs r = true → ClassPaid f r M) :
    ∀ u : Nat, Q P (f u) := by
  intro u
  have hr : u % M < M := Nat.mod_lt u hM
  exact q_of_paid hinv
    (hp (u % M) hr (any_full_of_bonferroni hbonf (u % M) hr) u rfl)

/-- Guarded form: family `82 + 576 * u`. -/
theorem q_guarded_of_bonferroni_full {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {cs : List (Nat → Bool)} {M : Nat} (hM : 0 < M)
    (hbonf : M + sumPair cs M ≤ sumMult cs M)
    (hp : ∀ r : Nat, r < M → anyCat cs r = true →
      ClassPaid (fun u => 82 + 576 * u) r M) :
    ∀ u : Nat, Q P (82 + 576 * u) :=
  q_of_bonferroni_full hinv hM hbonf hp

/-- Guarded-40 form: Bonferroni criterion over the 40 classes. -/
theorem q_guarded40_of_bonferroni_full {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {cs : List (Nat → Bool)}
    (hbonf : 40 + sumPair cs 40 ≤ sumMult cs 40)
    (hp : ∀ r : Nat, r < 40 → anyCat cs r = true →
      ClassPaid (fun u => 82 + 576 * u) r 40) :
    ∀ u : Nat, Q P (82 + 576 * u) :=
  q_of_bonferroni_full hinv (by decide) hbonf hp

/-- Affine Unified-style row form: family `a + b * u`. -/
theorem q_affine_of_bonferroni_full {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {a b : Nat} {cs : List (Nat → Bool)} {M : Nat} (hM : 0 < M)
    (hbonf : M + sumPair cs M ≤ sumMult cs M)
    (hp : ∀ r : Nat, r < M → anyCat cs r = true →
      ClassPaid (fun u => a + b * u) r M) :
    ∀ u : Nat, Q P (a + b * u) :=
  q_of_bonferroni_full hinv hM hbonf hp

/-- Gap localization: if some parameter is not paid, its
residue class is not paid. -/
theorem exists_unpaid_class_of_not_paid {f : Nat → Nat} {M : Nat}
    (hM : 0 < M) (h : ∃ u : Nat, ¬ Paid (f u)) :
    ∃ r : Nat, r < M ∧ ¬ ClassPaid f r M := by
  rcases h with ⟨u, hu⟩
  exact ⟨u % M, Nat.mod_lt u hM, fun hcp => hu (hcp u rfl)⟩

end BonferroniBridge
