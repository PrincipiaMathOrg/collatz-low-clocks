set_option maxRecDepth 10000
/- Second-moment (multiplicity) catalogue bridge for
shortcut-invariant predicates.

UnionBoundBridge (n-92eb0ed617) bounds a union by the
sum of counts, OverlapBridge (n-236d4436cc) treats two
catalogues, MajorityBridge (n-25deb56f11) at-least-two
coverage, and HammingBridge (n-8f407419c3) catalogue
distance.  This file is the multiplicity interface for
a list of catalogues: how many catalogues cover each
residue, the first moment (total coverage incidences)
and the second moment (sum of squared multiplicities),
and exactly what those two numbers can and cannot
certify.  Standalone, no imports.

* `mult cs r` is the number of catalogues in `cs`
  covering `r`; `anyCat cs r` is covered-at-all.
  `sumMult cs M` (first moment) equals the sum of the
  individual counts (`sumMult_eq_sumCounts`), so it
  counts incidences, not distinct residues.
  `sumSq cs M` is the second moment.
* Sharp pointwise facts summed over residues:
  `count_any_le_sumMult` (distinct covered residues
  never exceed incidences), `sumMult_le_sumSq`
  (incidences never exceed the second moment), and
  `two_mul_sumMult_le_count_any_add_sumSq`
  (2 * first moment <= covered + second moment, the
  summed `(x-1)^2 >= 0`).  Overlap is exactly the
  slack: if `sumSq <= sumMult` then every multiplicity
  is at most 1 (`mult_le_one_of_sumSq_le`), i.e. the
  catalogues are pairwise disjoint below `M`, and
  then covered count equals the first moment.
* Forced overlap / forced gap: if the first moment
  exceeds `k * M` some residue is covered more than
  `k` times (`exists_mult_gt_of_lt_sumMult`); if it
  is below `M` some residue is uncovered
  (`exists_uncovered_of_sumMult_lt`, Guarded-40 form).
  A large first moment alone therefore certifies
  overlap, not coverage.
* Full-coverage criterion: first moment at least `M`
  together with second moment at most the first
  moment forces multiplicity exactly 1 on every
  residue (`mult_eq_one_of_le_sumMult_of_sumSq_le`),
  so the union is full with no overlap at all.
  Payment assembly `q_of_moment_full` then pays every
  parameter from paid covered classes, with Guarded
  (`82 + 576 * u`, including the 40-class form) and
  affine Unified-style row forms.  Exhibiting concrete
  catalogues meeting the criterion -- equivalently a
  disjoint full paid catalogue family -- remains the
  work; moments alone pay nothing.

`Paid B` is the mixed-mode payment disjunction of
MixedCatalogueBridge (arrival / equal-clock merged /
helper), and `hinv` is an explicit binder on every
theorem that needs it (no `variable (inv ...)`).

This is an assembly/interface lemma only.  It exhibits
no catalogue for a concrete Guarded/Unified family,
pays no residue class, does not prove Guarded 40/40 or
Unified 40/40, discharges neither callback, and does
not prove Collatz. -/

namespace SecondMomentBridge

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

/-- First moment below `M`: total coverage incidences. -/
def sumMult (cs : List (Nat → Bool)) : Nat → Nat
  | 0 => 0
  | M + 1 => sumMult cs M + mult cs M

/-- Second moment below `M`: sum of squared multiplicities. -/
def sumSq (cs : List (Nat → Bool)) : Nat → Nat
  | 0 => 0
  | M + 1 => sumSq cs M + mult cs M * mult cs M

/-- Sum of the individual catalogue counts below `M`. -/
def sumCounts : List (Nat → Bool) → Nat → Nat
  | [], _ => 0
  | p :: cs, M => count p M + sumCounts cs M

theorem mult_le_length (cs : List (Nat → Bool)) (r : Nat) :
    mult cs r ≤ cs.length := by
  induction cs with
  | nil => exact Nat.zero_le 0
  | cons p cs ih =>
    show (if p r then 1 else 0) + mult cs r ≤ cs.length + 1
    split <;> omega

/-- The first moment is the sum of the individual counts:
it counts incidences, not distinct residues. -/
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

theorem le_sq_of_pos {x : Nat} (hx : 1 ≤ x) : x ≤ x * x := by
  have h : 1 * x ≤ x * x := Nat.mul_le_mul_right x hx
  simpa using h

theorem two_mul_le_indicator_add_sq (x : Nat) :
    2 * x ≤ (if x = 0 then 0 else 1) + x * x := by
  by_cases hx0 : x = 0
  · rw [hx0]; decide
  · by_cases hx1 : x = 1
    · rw [hx1]; decide
    · have hx : 2 ≤ x := by omega
      have h : 2 * x ≤ x * x := Nat.mul_le_mul_right x hx
      have hne : (if x = 0 then 0 else 1) = 1 := by simp [hx0]
      omega

/-- Distinct covered residues never exceed incidences. -/
theorem count_any_le_sumMult (cs : List (Nat → Bool)) (M : Nat) :
    count (anyCat cs) M ≤ sumMult cs M := by
  induction M with
  | zero => exact Nat.zero_le 0
  | succ M ih =>
    show count (anyCat cs) M + (if anyCat cs M then 1 else 0)
        ≤ sumMult cs M + mult cs M
    by_cases hx : mult cs M = 0
    · have ha : anyCat cs M = false := by
        show decide (0 < mult cs M) = false
        rw [hx]; decide
      rw [ha]; simp; omega
    · have ha : anyCat cs M = true := by
        show decide (0 < mult cs M) = true
        rw [decide_eq_true_eq]; omega
      rw [ha]; simp; omega

/-- Incidences never exceed the second moment. -/
theorem sumMult_le_sumSq (cs : List (Nat → Bool)) (M : Nat) :
    sumMult cs M ≤ sumSq cs M := by
  induction M with
  | zero => exact Nat.zero_le 0
  | succ M ih =>
    show sumMult cs M + mult cs M
        ≤ sumSq cs M + mult cs M * mult cs M
    by_cases hx : mult cs M = 0
    · rw [hx]; simp; omega
    · have h := le_sq_of_pos (x := mult cs M) (by omega)
      omega

/-- Summed `(x-1)^2 >= 0`: twice the first moment is at
most covered count plus second moment.  Overlap is
exactly the slack in this inequality. -/
theorem two_mul_sumMult_le_count_any_add_sumSq
    (cs : List (Nat → Bool)) (M : Nat) :
    2 * sumMult cs M ≤ count (anyCat cs) M + sumSq cs M := by
  induction M with
  | zero => exact Nat.zero_le 0
  | succ M ih =>
    show 2 * (sumMult cs M + mult cs M)
        ≤ (count (anyCat cs) M + (if anyCat cs M then 1 else 0))
          + (sumSq cs M + mult cs M * mult cs M)
    have h := two_mul_le_indicator_add_sq (mult cs M)
    by_cases hx : mult cs M = 0
    · have ha : anyCat cs M = false := by
        show decide (0 < mult cs M) = false
        rw [hx]; decide
      rw [ha, hx]; simp; omega
    · have ha : anyCat cs M = true := by
        show decide (0 < mult cs M) = true
        rw [decide_eq_true_eq]; omega
      rw [ha] at *
      have hne : (if mult cs M = 0 then 0 else 1) = 1 := by simp [hx]
      rw [hne] at h
      simp; omega

/-- Second moment at most first moment forces every
multiplicity at most 1: the catalogues are pairwise
disjoint below `M`. -/
theorem mult_le_one_of_sumSq_le {cs : List (Nat → Bool)} {M : Nat}
    (h : sumSq cs M ≤ sumMult cs M) :
    ∀ r : Nat, r < M → mult cs r ≤ 1 := by
  revert h
  induction M with
  | zero => intro _ r hr; omega
  | succ n ih =>
    intro h r hr
    have hstep : sumSq cs n + mult cs n * mult cs n
        ≤ sumMult cs n + mult cs n := h
    have hle := sumMult_le_sumSq cs n
    have hn : mult cs n ≤ 1 := by
      by_cases hc : mult cs n ≤ 1
      · exact hc
      · have hc2 : 2 ≤ mult cs n := by omega
        have h2 : 2 * mult cs n ≤ mult cs n * mult cs n :=
          Nat.mul_le_mul_right (mult cs n) hc2
        omega
    have hprev : sumSq cs n ≤ sumMult cs n := by
      by_cases hx : mult cs n = 0
      · rw [hx] at hstep; simp at hstep; omega
      · have hx1 : mult cs n = 1 := by omega
        rw [hx1] at hstep; simp at hstep; omega
    by_cases hrM : r = n
    · rw [hrM]; exact hn
    · exact ih hprev r (by omega)

/-- Under no overlap, covered count equals first moment. -/
theorem count_any_eq_sumMult_of_sumSq_le
    {cs : List (Nat → Bool)} {M : Nat}
    (h : sumSq cs M ≤ sumMult cs M) :
    count (anyCat cs) M = sumMult cs M := by
  induction M with
  | zero => rfl
  | succ n ih =>
    have hstep : sumSq cs n + mult cs n * mult cs n
        ≤ sumMult cs n + mult cs n := h
    have hle := sumMult_le_sumSq cs n
    have hn : mult cs n ≤ 1 := by
      by_cases hc : mult cs n ≤ 1
      · exact hc
      · have hc2 : 2 ≤ mult cs n := by omega
        have h2 : 2 * mult cs n ≤ mult cs n * mult cs n :=
          Nat.mul_le_mul_right (mult cs n) hc2
        omega
    have hprev : sumSq cs n ≤ sumMult cs n := by
      by_cases hx : mult cs n = 0
      · rw [hx] at hstep; simp at hstep; omega
      · have hx1 : mult cs n = 1 := by omega
        rw [hx1] at hstep; simp at hstep; omega
    show count (anyCat cs) n + (if anyCat cs n then 1 else 0)
        = sumMult cs n + mult cs n
    have ih' := ih hprev
    by_cases hx : mult cs n = 0
    · have ha : anyCat cs n = false := by
        show decide (0 < mult cs n) = false
        rw [hx]; decide
      rw [ha, hx]; simp; omega
    · have hx1 : mult cs n = 1 := by omega
      have ha : anyCat cs n = true := by
        show decide (0 < mult cs n) = true
        rw [decide_eq_true_eq]; omega
      rw [ha, hx1]; simp; omega

theorem sumMult_le_of_mult_le {cs : List (Nat → Bool)} {M k : Nat}
    (h : ∀ r : Nat, r < M → mult cs r ≤ k) :
    sumMult cs M ≤ k * M := by
  induction M with
  | zero => simp [sumMult]
  | succ n ih =>
    show sumMult cs n + mult cs n ≤ k * (n + 1)
    have ih' := ih (fun r hr => h r (by omega))
    have hn := h n (by omega)
    have hmul : k * (n + 1) = k * n + k := by
      rw [Nat.mul_succ]
    omega

/-- Forced overlap: first moment above `k * M` forces a
residue covered more than `k` times.  A large first
moment certifies overlap, not coverage. -/
theorem exists_mult_gt_of_lt_sumMult {cs : List (Nat → Bool)}
    {M k : Nat} (h : k * M < sumMult cs M) :
    ∃ r : Nat, r < M ∧ k < mult cs r := by
  by_cases hc : ∃ r : Nat, r < M ∧ k < mult cs r
  · exact hc
  · exfalso
    have hall : ∀ r : Nat, r < M → mult cs r ≤ k := by
      intro r hr
      have hnot : ¬ k < mult cs r := fun hlt => hc ⟨r, hr, hlt⟩
      omega
    have hle := sumMult_le_of_mult_le hall
    omega

theorem le_sumMult_of_one_le {cs : List (Nat → Bool)} {M : Nat}
    (h : ∀ r : Nat, r < M → 1 ≤ mult cs r) :
    M ≤ sumMult cs M := by
  induction M with
  | zero => exact Nat.zero_le 0
  | succ n ih =>
    show n + 1 ≤ sumMult cs n + mult cs n
    have ih' := ih (fun r hr => h r (by omega))
    have hn := h n (by omega)
    omega

/-- Forced gap: first moment below `M` leaves a residue
uncovered by every catalogue. -/
theorem exists_uncovered_of_sumMult_lt {cs : List (Nat → Bool)}
    {M : Nat} (h : sumMult cs M < M) :
    ∃ r : Nat, r < M ∧ mult cs r = 0 := by
  by_cases hc : ∃ r : Nat, r < M ∧ mult cs r = 0
  · exact hc
  · exfalso
    have hge := le_sumMult_of_one_le (cs := cs) (M := M)
      (fun r hr => by
        have hnot : ¬ mult cs r = 0 := fun hz => hc ⟨r, hr, hz⟩
        omega)
    omega

/-- Guarded-40 forced gap form. -/
theorem exists_uncovered_guarded40_of_sumMult_lt
    {cs : List (Nat → Bool)} (h : sumMult cs 40 < 40) :
    ∃ r : Nat, r < 40 ∧ mult cs r = 0 :=
  exists_uncovered_of_sumMult_lt h

theorem mult_eq_one_of_le_sumMult_of_sumSq_le
    {cs : List (Nat → Bool)} {M : Nat}
    (hM : M ≤ sumMult cs M) (h : sumSq cs M ≤ sumMult cs M) :
    ∀ r : Nat, r < M → mult cs r = 1 := by
  have hle1 := mult_le_one_of_sumSq_le h
  revert hM h hle1
  induction M with
  | zero => intro _ _ _ r hr; omega
  | succ n ih =>
    intro hM h hle1 r hr
    have hstep : n + 1 ≤ sumMult cs n + mult cs n := hM
    have hn : mult cs n ≤ 1 := hle1 n (by omega)
    have hprev_le : sumMult cs n ≤ n := by
      have hle := sumMult_le_of_mult_le (cs := cs) (M := n) (k := 1)
        (fun s hs => hle1 s (by omega))
      simpa using hle
    have hn1 : mult cs n = 1 := by omega
    have hprev : n ≤ sumMult cs n := by omega
    have hprev_sq : sumSq cs n ≤ sumMult cs n := by
      have hstep2 : sumSq cs n + mult cs n * mult cs n
          ≤ sumMult cs n + mult cs n := h
      rw [hn1] at hstep2; simp at hstep2; omega
    by_cases hrM : r = n
    · rw [hrM]; exact hn1
    · exact ih hprev hprev_sq (fun s hs => hle1 s (by omega)) r (by omega)

/-- Full-coverage criterion: first moment at least `M`
and second moment at most first moment force the union
full, with multiplicity exactly 1 everywhere. -/
theorem any_full_of_moments {cs : List (Nat → Bool)} {M : Nat}
    (hM : M ≤ sumMult cs M) (h : sumSq cs M ≤ sumMult cs M) :
    ∀ r : Nat, r < M → anyCat cs r = true := by
  intro r hr
  have h1 := mult_eq_one_of_le_sumMult_of_sumSq_le hM h r hr
  show decide (0 < mult cs r) = true
  rw [decide_eq_true_eq, h1]; omega

/-- Payment assembly from the moment criterion: paid
covered classes plus the two moment bounds pay every
parameter. -/
theorem q_of_moment_full {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {f : Nat → Nat} {cs : List (Nat → Bool)} {M : Nat} (hM : 0 < M)
    (hfirst : M ≤ sumMult cs M)
    (hsecond : sumSq cs M ≤ sumMult cs M)
    (hp : ∀ r : Nat, r < M → anyCat cs r = true → ClassPaid f r M) :
    ∀ u : Nat, Q P (f u) := by
  intro u
  have hr : u % M < M := Nat.mod_lt u hM
  exact q_of_paid hinv
    (hp (u % M) hr (any_full_of_moments hfirst hsecond (u % M) hr) u rfl)

/-- Guarded form: family `82 + 576 * u`. -/
theorem q_guarded_of_moment_full {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {cs : List (Nat → Bool)} {M : Nat} (hM : 0 < M)
    (hfirst : M ≤ sumMult cs M)
    (hsecond : sumSq cs M ≤ sumMult cs M)
    (hp : ∀ r : Nat, r < M → anyCat cs r = true →
      ClassPaid (fun u => 82 + 576 * u) r M) :
    ∀ u : Nat, Q P (82 + 576 * u) :=
  q_of_moment_full hinv hM hfirst hsecond hp

/-- Guarded-40 form: moment criterion over the 40 classes. -/
theorem q_guarded40_of_moment_full {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {cs : List (Nat → Bool)}
    (hfirst : 40 ≤ sumMult cs 40)
    (hsecond : sumSq cs 40 ≤ sumMult cs 40)
    (hp : ∀ r : Nat, r < 40 → anyCat cs r = true →
      ClassPaid (fun u => 82 + 576 * u) r 40) :
    ∀ u : Nat, Q P (82 + 576 * u) :=
  q_of_moment_full hinv (by decide) hfirst hsecond hp

/-- Affine Unified-style row form: family `a + b * u`. -/
theorem q_affine_of_moment_full {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {a b : Nat} {cs : List (Nat → Bool)} {M : Nat} (hM : 0 < M)
    (hfirst : M ≤ sumMult cs M)
    (hsecond : sumSq cs M ≤ sumMult cs M)
    (hp : ∀ r : Nat, r < M → anyCat cs r = true →
      ClassPaid (fun u => a + b * u) r M) :
    ∀ u : Nat, Q P (a + b * u) :=
  q_of_moment_full hinv hM hfirst hsecond hp

/-- Gap localization: if some parameter is not paid, its
residue class is not paid. -/
theorem exists_unpaid_class_of_not_paid {f : Nat → Nat} {M : Nat}
    (hM : 0 < M) (h : ∃ u : Nat, ¬ Paid (f u)) :
    ∃ r : Nat, r < M ∧ ¬ ClassPaid f r M := by
  rcases h with ⟨u, hu⟩
  exact ⟨u % M, Nat.mod_lt u hM, fun hcp => hu (hcp u rfl)⟩

end SecondMomentBridge
