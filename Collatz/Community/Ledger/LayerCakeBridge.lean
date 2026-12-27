set_option maxRecDepth 10000
/- Layer-cake / level-catalogue bridge for
shortcut-invariant predicates.

SecondMomentBridge (n-1f79b3e4e8) treats the first and
second moments of a catalogue family, PigeonholeBridge
(n-e607e7ccd0) treats averaging/fibre thresholds,
MonotoneCatalogueBridge (n-4fa150e4fb) treats upward and
downward threshold catalogues, and MajorityBridge treats
majority coverage.  This file is the layer-cake
interface: a family of `k` catalogues covers each residue
`r < M` with some multiplicity `cov p k r`, and the
level catalogue `level p k s` is the set of residues
covered at least `s + 1` times.  Total incidence is the
sum of the level counts, exactly as the area under a
staircase is the sum of its layers.  Standalone, no
imports.

* `layer_cake`: the level counts sum to total incidence,
  `levelSum p k M k = sumCov p k M`, where `levelSum`
  adds `count (level p k s) M` over levels `s < k` and
  `sumCov` adds `cov p k r` over residues `r < M`.
* `sumCov_eq_sumCounts`: total incidence also equals the
  sum of the individual catalogue counts (double
  counting the same incidence matrix by rows and by
  columns).
* `markov_level`: `(s + 1) * count (level p k s) M`
  is at most total incidence -- residues covered at
  least `s + 1` times each contribute at least `s + 1`
  to the total.  Dually `exists_cov_le_of_sumCov_lt`:
  total incidence below `(s + 1) * M` leaves a concrete
  residue covered at most `s` times; for the 40 Guarded
  classes, total below `40 * (s + 1)` leaves a class
  covered at most `s` times, and total below 40 leaves
  a class uncovered altogether.
* Levels nest: `count_level_antitone`, a higher level
  catalogue is contained in every lower one.  Level 0
  is covered-at-all (`level_zero_iff`).
* Sharpness: the constant-true family has `cov = k`
  everywhere, full levels below `k`, empty levels from
  `k` on, and total incidence exactly `k * M`, so the
  Markov bound is attained at the top level; the empty
  family has total 0; a single catalogue's total is its
  own count (`sumCov_one`).
* Payment assembly `q_of_level_full_paid`: a full level
  catalogue plus payment of every class in it pays every
  parameter, with Guarded (`82 + 576 * u`, including the
  40-class form) and affine Unified-style row forms,
  plus gap localization at any level.

`Paid B` is the mixed-mode payment disjunction of
MixedCatalogueBridge (arrival / equal-clock merged /
helper), and `hinv` is an explicit binder on every
theorem that needs it (no `variable (inv ...)`).

This is an assembly/interface lemma only.  It exhibits
no catalogue family or payment for any concrete
Guarded/Unified family, pays no residue class, does not
prove Guarded 40/40 or Unified 40/40, discharges neither
callback, and does not prove Collatz. -/

namespace LayerCakeBridge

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

theorem count_mono_of_subset {q q' : Nat → Bool} :
    ∀ {M : Nat},
      (∀ r : Nat, r < M → q r = true → q' r = true) →
      count q M ≤ count q' M := by
  intro M
  induction M with
  | zero => intro _; exact Nat.zero_le 0
  | succ n ih =>
    intro hsub
    have ih' := ih (fun r hr hqr => hsub r (by omega) hqr)
    show count q n + (if q n then 1 else 0)
        ≤ count q' n + (if q' n then 1 else 0)
    cases hq : q n with
    | true =>
      have hq' : q' n = true := hsub n (by omega) hq
      rw [hq']
      simp
      omega
    | false =>
      cases hq' : q' n <;> simp <;> omega

/-- `cov p k r` is the coverage multiplicity of residue
`r`: how many of the first `k` catalogues cover it. -/
def cov (p : Nat → Nat → Bool) (k r : Nat) : Nat :=
  count (fun i => p i r) k

/-- The level-`s` catalogue: residues covered at least
`s + 1` times.  Level 0 is covered-at-all. -/
def level (p : Nat → Nat → Bool) (k s r : Nat) : Bool :=
  decide (s + 1 ≤ cov p k r)

/-- Total incidence: multiplicities summed over residues. -/
def sumCov (p : Nat → Nat → Bool) (k : Nat) : Nat → Nat
  | 0 => 0
  | M + 1 => sumCov p k M + cov p k M

/-- Individual catalogue counts summed over the family. -/
def sumCounts (p : Nat → Nat → Bool) (M : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumCounts p M k + count (p k) M

/-- Level counts summed over the first `L` levels. -/
def levelSum (p : Nat → Nat → Bool) (k M : Nat) : Nat → Nat
  | 0 => 0
  | L + 1 => levelSum p k M L + count (level p k L) M

theorem cov_le (p : Nat → Nat → Bool) (k r : Nat) :
    cov p k r ≤ k :=
  count_le _ k

theorem cov_pos_iff_exists {p : Nat → Nat → Bool} {k r : Nat} :
    0 < cov p k r ↔ ∃ i : Nat, i < k ∧ p i r = true := by
  constructor
  · intro hpos
    by_cases hc : ∃ i : Nat, i < k ∧ p i r = true
    · exact hc
    · exfalso
      have hzero : cov p k r = 0 := by
        unfold cov
        apply count_eq_zero_of_none
        intro i hi
        cases hp : p i r with
        | true => exact absurd ⟨i, hi, hp⟩ hc
        | false => rfl
      omega
  · rintro ⟨i, hi, hp⟩
    unfold cov
    exact count_pos_of_true hi hp

/-- Level 0 is exactly covered-at-all. -/
theorem level_zero_iff {p : Nat → Nat → Bool} {k r : Nat} :
    level p k 0 r = true ↔ ∃ i : Nat, i < k ∧ p i r = true := by
  unfold level
  constructor
  · intro h
    have hle : 0 + 1 ≤ cov p k r := of_decide_eq_true h
    exact cov_pos_iff_exists.mp (by omega)
  · intro h
    have hpos : 0 < cov p k r := cov_pos_iff_exists.mpr h
    simp [show 0 + 1 ≤ cov p k r by omega]

theorem level_true_iff {p : Nat → Nat → Bool} {k s r : Nat} :
    level p k s r = true ↔ s + 1 ≤ cov p k r := by
  unfold level
  constructor
  · intro h; exact of_decide_eq_true h
  · intro h; simp [h]

/-- Levels nest: a higher level is contained in a lower one. -/
theorem count_level_antitone {p : Nat → Nat → Bool}
    {k s t M : Nat} (hst : s ≤ t) :
    count (level p k t) M ≤ count (level p k s) M := by
  apply count_mono_of_subset
  intro r _ hr
  rw [level_true_iff] at hr ⊢
  omega

/-- The number of levels `t < k` that a multiplicity `c`
reaches is `min k c`. -/
theorem count_decide_succ_le (c k : Nat) :
    count (fun t => decide (t + 1 ≤ c)) k = min k c := by
  induction k with
  | zero => rfl
  | succ n ih =>
    show count (fun t => decide (t + 1 ≤ c)) n
        + (if decide (n + 1 ≤ c) then 1 else 0) = min (n + 1) c
    rw [ih]
    by_cases h : n + 1 ≤ c
    · simp [h]
      omega
    · have hdec : decide (n + 1 ≤ c) = false := by simp [h]
      rw [hdec]
      simp
      omega

theorem levelSum_succ_M (p : Nat → Nat → Bool) (k M : Nat) :
    ∀ L : Nat, levelSum p k (M + 1) L
      = levelSum p k M L
        + count (fun t => decide (t + 1 ≤ cov p k M)) L := by
  intro L
  induction L with
  | zero => rfl
  | succ n ih =>
    show (levelSum p k (M + 1) n + count (level p k n) (M + 1))
        = (levelSum p k M n + count (level p k n) M)
          + (count (fun t => decide (t + 1 ≤ cov p k M)) n
            + (if decide (n + 1 ≤ cov p k M) then 1 else 0))
    have hcount : count (level p k n) (M + 1)
        = count (level p k n) M
          + (if decide (n + 1 ≤ cov p k M) then 1 else 0) := rfl
    rw [ih, hcount]
    omega

/-- Layer-cake identity: the level counts sum to total
incidence.  Each residue of multiplicity `c` lies in
exactly the first `c` level catalogues. -/
theorem layer_cake (p : Nat → Nat → Bool) (k M : Nat) :
    levelSum p k M k = sumCov p k M := by
  induction M with
  | zero =>
    have h : ∀ L : Nat, levelSum p k 0 L = 0 := by
      intro L
      induction L with
      | zero => rfl
      | succ n ih =>
        show levelSum p k 0 n + count (level p k n) 0 = 0
        rw [ih]
        rfl
    rw [h k]
    rfl
  | succ n ih =>
    rw [levelSum_succ_M p k n k, ih, count_decide_succ_le]
    have hcov : cov p k n ≤ k := cov_le p k n
    show sumCov p k n + min k (cov p k n)
        = sumCov p k n + cov p k n
    omega

theorem sumCov_succ_k (p : Nat → Nat → Bool) (k : Nat) :
    ∀ M : Nat, sumCov p (k + 1) M
      = sumCov p k M + count (p k) M := by
  intro M
  induction M with
  | zero => rfl
  | succ n ih =>
    show (sumCov p (k + 1) n + cov p (k + 1) n)
        = (sumCov p k n + cov p k n)
          + (count (p k) n + (if p k n then 1 else 0))
    have hcov : cov p (k + 1) n
        = cov p k n + (if p k n then 1 else 0) := rfl
    rw [ih, hcov]
    omega

/-- Double counting: total incidence is also the sum of
the individual catalogue counts. -/
theorem sumCov_eq_sumCounts (p : Nat → Nat → Bool) (M : Nat) :
    ∀ k : Nat, sumCov p k M = sumCounts p M k := by
  intro k
  induction k with
  | zero =>
    have h : ∀ M' : Nat, sumCov p 0 M' = 0 := by
      intro M'
      induction M' with
      | zero => rfl
      | succ n ih =>
        show sumCov p 0 n + cov p 0 n = 0
        rw [ih]
        rfl
    rw [h M]
    rfl
  | succ n ih =>
    rw [sumCov_succ_k p n M, ih]
    rfl

/-- A catalogue whose covered residues each have
multiplicity at least `c` contributes `c` times its
count to total incidence. -/
theorem mul_count_le_sumCov {p : Nat → Nat → Bool}
    {q : Nat → Bool} {k c : Nat} :
    ∀ {M : Nat},
      (∀ r : Nat, r < M → q r = true → c ≤ cov p k r) →
      c * count q M ≤ sumCov p k M := by
  intro M
  induction M with
  | zero =>
    intro _
    show c * count q 0 ≤ sumCov p k 0
    simp [count, sumCov]
  | succ n ih =>
    intro h
    have ih' := ih (fun r hr hqr => h r (by omega) hqr)
    show c * (count q n + (if q n then 1 else 0))
        ≤ sumCov p k n + cov p k n
    cases hq : q n with
    | true =>
      have hc : c ≤ cov p k n := h n (by omega) hq
      have hmul : c * (count q n + 1) = c * count q n + c := by
        rw [Nat.mul_add, Nat.mul_one]
      show c * (count q n + 1) ≤ sumCov p k n + cov p k n
      rw [hmul]
      omega
    | false =>
      show c * (count q n + 0) ≤ sumCov p k n + cov p k n
      simp
      omega

/-- Markov bound for levels: residues covered at least
`s + 1` times each contribute at least `s + 1` to total
incidence. -/
theorem markov_level (p : Nat → Nat → Bool) (k s M : Nat) :
    (s + 1) * count (level p k s) M ≤ sumCov p k M := by
  apply mul_count_le_sumCov
  intro r _ hr
  rw [level_true_iff] at hr
  exact hr

/-- Dually, total incidence below `(s + 1) * M` leaves a
concrete residue covered at most `s` times. -/
theorem exists_cov_le_of_sumCov_lt {p : Nat → Nat → Bool}
    {k s M : Nat} (h : sumCov p k M < (s + 1) * M) :
    ∃ r : Nat, r < M ∧ cov p k r ≤ s := by
  by_cases hc : ∃ r : Nat, r < M ∧ cov p k r ≤ s
  · exact hc
  · exfalso
    have hfull : count (level p k s) M = M := by
      apply count_eq_of_full
      intro r hr
      rw [level_true_iff]
      by_cases hle : cov p k r ≤ s
      · exact absurd ⟨r, hr, hle⟩ hc
      · omega
    have hmarkov := markov_level p k s M
    rw [hfull] at hmarkov
    omega

/-- Guarded-40 form: total incidence below `40 * (s + 1)`
over the 40 classes leaves a class covered at most
`s` times. -/
theorem exists_cov_le_guarded40 {p : Nat → Nat → Bool}
    {k s : Nat} (h : sumCov p k 40 < (s + 1) * 40) :
    ∃ r : Nat, r < 40 ∧ cov p k r ≤ s :=
  exists_cov_le_of_sumCov_lt h

/-- In particular total incidence below 40 leaves a
Guarded class uncovered altogether. -/
theorem exists_uncovered_guarded40 {p : Nat → Nat → Bool}
    {k : Nat} (h : sumCov p k 40 < 40) :
    ∃ r : Nat, r < 40 ∧ cov p k r = 0 := by
  obtain ⟨r, hr, hle⟩ :=
    exists_cov_le_of_sumCov_lt (s := 0) (by omega)
  exact ⟨r, hr, by omega⟩

/-- A full level catalogue is exactly multiplicity at
least `s + 1` on every residue. -/
theorem level_full_iff {p : Nat → Nat → Bool} {k s M : Nat} :
    count (level p k s) M = M
      ↔ ∀ r : Nat, r < M → s + 1 ≤ cov p k r := by
  constructor
  · intro hcount r hr
    have htrue := full_of_count_eq hcount r hr
    rw [level_true_iff] at htrue
    exact htrue
  · intro h
    apply count_eq_of_full
    intro r hr
    rw [level_true_iff]
    exact h r hr

/-- Total incidence is at most `k * M`: each of the `k`
levels has count at most `M`. -/
theorem sumCov_le (p : Nat → Nat → Bool) (k M : Nat) :
    sumCov p k M ≤ k * M := by
  rw [← layer_cake]
  have hbound : ∀ L : Nat, levelSum p k M L ≤ L * M := by
    intro L
    induction L with
    | zero =>
      rw [Nat.zero_mul]
      exact Nat.zero_le _
    | succ n ih =>
      show levelSum p k M n + count (level p k n) M ≤ (n + 1) * M
      have hc := count_le (level p k n) M
      have hmul : (n + 1) * M = n * M + M := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
  exact hbound k

/-- Sharpness: the constant-true family covers every
residue exactly `k` times. -/
theorem cov_const_true (k r : Nat) :
    cov (fun _ _ => true) k r = k := by
  unfold cov
  exact count_eq_of_full (fun i _ => rfl)

theorem sumCov_const_true (k : Nat) :
    ∀ M : Nat, sumCov (fun _ _ => true) k M = k * M := by
  intro M
  induction M with
  | zero => rfl
  | succ n ih =>
    show sumCov (fun _ _ => true) k n
        + cov (fun _ _ => true) k n = k * (n + 1)
    rw [ih, cov_const_true]
    have hmul : k * (n + 1) = k * n + k := by
      rw [Nat.mul_add, Nat.mul_one]
    omega

/-- Sharpness: constant-true levels are full below `k`
and empty from `k` on, so the Markov bound is attained
at the top level `s + 1 = k`. -/
theorem count_level_const_true_of_lt {k s M : Nat} (h : s < k) :
    count (level (fun _ _ => true) k s) M = M := by
  apply count_eq_of_full
  intro r _
  rw [level_true_iff, cov_const_true]
  omega

theorem count_level_const_true_of_ge {k s M : Nat} (h : k ≤ s) :
    count (level (fun _ _ => true) k s) M = 0 := by
  apply count_eq_zero_of_none
  intro r _
  unfold level
  rw [cov_const_true]
  simp [show ¬ s + 1 ≤ k by omega]

/-- Sharpness: the empty family has multiplicity and
total incidence zero. -/
theorem cov_const_false (k r : Nat) :
    cov (fun _ _ => false) k r = 0 := by
  unfold cov
  exact count_eq_zero_of_none (fun i _ => rfl)

theorem sumCov_const_false (k : Nat) :
    ∀ M : Nat, sumCov (fun _ _ => false) k M = 0 := by
  intro M
  induction M with
  | zero => rfl
  | succ n ih =>
    show sumCov (fun _ _ => false) k n
        + cov (fun _ _ => false) k n = 0
    rw [ih, cov_const_false]

/-- A single catalogue's total incidence is its own count. -/
theorem sumCov_one (p : Nat → Nat → Bool) (M : Nat) :
    sumCov p 1 M = count (p 0) M := by
  rw [sumCov_eq_sumCounts]
  show 0 + count (p 0) M = count (p 0) M
  exact Nat.zero_add _

/-- Payment assembly: a full level catalogue plus payment
of every class in it pays every parameter.  Exhibiting
the family, the full level, and the class payments
remains the work. -/
theorem q_of_level_full_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {f : Nat → Nat} {p : Nat → Nat → Bool} {k s M : Nat}
    (hM : 0 < M)
    (hfull : count (level p k s) M = M)
    (hp : ∀ r : Nat, r < M → level p k s r = true →
      ClassPaid f r M) :
    ∀ u : Nat, Q P (f u) := by
  intro u
  have hlt : u % M < M := Nat.mod_lt u hM
  have hlevel : level p k s (u % M) = true := by
    rw [level_full_iff] at hfull
    rw [level_true_iff]
    exact hfull _ hlt
  exact q_of_paid hinv (hp (u % M) hlt hlevel u rfl)

/-- Guarded form (`B = 82 + 576 * u`). -/
theorem q_guarded_of_level_full_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {p : Nat → Nat → Bool} {k s M : Nat} (hM : 0 < M)
    (hfull : count (level p k s) M = M)
    (hp : ∀ r : Nat, r < M → level p k s r = true →
      ClassPaid (fun u => 82 + 576 * u) r M) :
    ∀ u : Nat, Q P (82 + 576 * u) :=
  q_of_level_full_paid hinv hM hfull hp

/-- Guarded-40 form: a full level catalogue over the 40
classes whose classes are all paid pays every Guarded
parameter. -/
theorem q_guarded40_of_level_full_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {p : Nat → Nat → Bool} {k s : Nat}
    (hfull : count (level p k s) 40 = 40)
    (hp : ∀ r : Nat, r < 40 → level p k s r = true →
      ClassPaid (fun u => 82 + 576 * u) r 40) :
    ∀ u : Nat, Q P (82 + 576 * u) :=
  q_guarded_of_level_full_paid hinv (by omega) hfull hp

/-- Affine Unified-style row form (`B = a + b * u`). -/
theorem q_affine_of_level_full_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {p : Nat → Nat → Bool} {k s M a b : Nat} (hM : 0 < M)
    (hfull : count (level p k s) M = M)
    (hp : ∀ r : Nat, r < M → level p k s r = true →
      ClassPaid (fun u => a + b * u) r M) :
    ∀ u : Nat, Q P (a + b * u) :=
  q_of_level_full_paid hinv hM hfull hp

/-- Gap localization at a level: if every class in the
level catalogue is paid but some parameter is not, that
parameter's class is a concrete residue outside the
level -- covered at most `s` times. -/
theorem exists_outside_level_of_unpaid
    {f : Nat → Nat} {p : Nat → Nat → Bool} {k s M : Nat}
    (hM : 0 < M)
    (hp : ∀ r : Nat, r < M → level p k s r = true →
      ClassPaid f r M)
    (h : ∃ u : Nat, ¬ Paid (f u)) :
    ∃ r : Nat, r < M ∧ cov p k r ≤ s ∧
      ∃ u : Nat, u % M = r ∧ ¬ Paid (f u) := by
  rcases h with ⟨u, hu⟩
  have hlt : u % M < M := Nat.mod_lt u hM
  refine ⟨u % M, hlt, ?_, u, rfl, hu⟩
  cases hlevel : level p k s (u % M) with
  | false =>
    have hnot : ¬ s + 1 ≤ cov p k (u % M) := by
      intro hle
      have htrue : level p k s (u % M) = true := by
        rw [level_true_iff]
        exact hle
      rw [hlevel] at htrue
      exact Bool.noConfusion htrue
    omega
  | true => exact absurd (hp _ hlt hlevel u rfl) hu

end LayerCakeBridge
