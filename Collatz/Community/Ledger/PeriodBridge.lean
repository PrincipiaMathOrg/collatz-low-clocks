set_option maxRecDepth 10000
/- Period-reduction bridge for shortcut-invariant predicates.

CatalogueCoverBridge (n-e189173b29) reduces an `M`-periodic
comparison in the parameter to its `M` representatives,
RefinementBridge (n-f9c373f5c5) counts refined residue
catalogues, and ShiftBridge (n-48525528f7) preserves counts
under cyclic shifts.  This file is the period interface for a
catalogue `p : Nat -> Bool` with a period `d`
(`Periodic p d`: `p (r + d) = p r` for every `r`), standalone
with no imports.

* `periodic_add_mul` / `periodic_eq_mod`: a periodic
  catalogue is determined by its values below `d`
  (`p r = p (r % d)`), and every catalogue defined through
  `r % d` is periodic (`periodic_of_mod`).
* `count_add`: counts split over consecutive windows.
  Hence `count_period_mul`: over `k` whole periods the count
  is exactly `k` times the one-period count -- repeating a
  period neither creates nor destroys coverage, and the
  density is unchanged (`count_period_density`).
  `count_period_full_iff`: `k` periods are full iff one
  period is full (`k > 0`); a short period leaves an
  uncovered residue in every number of periods
  (`exists_uncovered_period`), and a full period covers
  every residue (`periodic_all_of_count_eq`).
* Payment assembly: if payment along a family is
  `d`-periodic in the parameter (`PaidPeriodic f d`) and
  every representative `r < d` is paid, every parameter is
  paid (`paid_of_periodic_reps`,
  `q_of_periodic_reps`), with Guarded (`82 + 576 * u`,
  including a 40 = k * d form) and affine Unified-style row
  specializations.  Checking representatives only is sound
  exactly when the periodicity hypothesis is proved; the
  bridge does not supply it.

`Paid B` is the mixed-mode payment disjunction of
MixedCatalogueBridge (arrival / equal-clock merged / helper),
and `hinv` is an explicit binder on every theorem that needs
it (no `variable (inv ...)`).

This is an assembly/interface lemma only.  It exhibits no
periodic concrete Guarded/Unified catalogue, pays no residue
class, does not prove Guarded 40/40 or Unified 40/40,
discharges neither callback, and does not prove Collatz. -/

namespace PeriodBridge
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

/-- `count p L` is the number of residues `r < L` with `p r`
(as in OverlapBridge). -/
def count (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | L + 1 => count p L + (if p L then 1 else 0)

/-- Pointwise-equal catalogues below the bound have equal
counts. -/
theorem count_congr {p q : Nat → Bool} {L : Nat}
    (h : ∀ r : Nat, r < L → p r = q r) :
    count p L = count q L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    show count p L + (if p L then 1 else 0) =
      count q L + (if q L then 1 else 0)
    rw [ih (fun r hr => h r (by omega)), h L (by omega)]

/-- A catalogue covers at most every residue. -/
theorem count_le (p : Nat → Bool) (L : Nat) : count p L ≤ L := by
  induction L with
  | zero => exact Nat.zero_le _
  | succ L ih =>
    show count p L + (if p L then 1 else 0) ≤ L + 1
    split <;> omega

/-- Pointwise implication gives count monotonicity. -/
theorem count_mono {p q : Nat → Bool} {L : Nat}
    (h : ∀ r : Nat, r < L → p r = true → q r = true) :
    count p L ≤ count q L := by
  induction L with
  | zero => exact Nat.zero_le _
  | succ L ih =>
    show count p L + (if p L then 1 else 0) ≤
      count q L + (if q L then 1 else 0)
    have ih' := ih (fun r hr => h r (by omega))
    cases hp : p L with
    | false => simp; omega
    | true =>
      have hq := h L (by omega) hp
      simp [hq]; omega

/-- Full count means every residue is covered. -/
theorem count_eq_imp_all {p : Nat → Bool} {L : Nat}
    (h : count p L = L) : ∀ r : Nat, r < L → p r = true := by
  induction L with
  | zero => intro r hr; omega
  | succ L ih =>
    intro r hr
    have hstep : count p L + (if p L then 1 else 0) = L + 1 := h
    have hle := count_le p L
    cases hp : p L with
    | false =>
      simp [hp] at hstep
      omega
    | true =>
      simp [hp] at hstep
      have hfull : count p L = L := by omega
      by_cases hrL : r = L
      · rw [hrL]; exact hp
      · exact ih hfull r (by omega)

/-- Every residue covered means full count. -/
theorem count_eq_of_all {p : Nat → Bool} {L : Nat}
    (h : ∀ r : Nat, r < L → p r = true) : count p L = L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    show count p L + (if p L then 1 else 0) = L + 1
    rw [ih (fun r hr => h r (by omega)), h L (by omega)]
    simp

/-- No residue covered means count zero. -/
theorem count_eq_zero_of_all_false {p : Nat → Bool} {L : Nat}
    (h : ∀ r : Nat, r < L → p r = false) : count p L = 0 := by
  induction L with
  | zero => rfl
  | succ L ih =>
    show count p L + (if p L then 1 else 0) = 0
    rw [ih (fun r hr => h r (by omega)), h L (by omega)]
    simp

/-- Short of full means some residue is uncovered. -/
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


/-- `p` has period `d`: shifting the residue by `d` never
changes coverage. -/
def Periodic (p : Nat → Bool) (d : Nat) : Prop :=
  ∀ r : Nat, p (r + d) = p r

/-- A periodic catalogue is unchanged by any number of whole
periods. -/
theorem periodic_add_mul {p : Nat → Bool} {d : Nat}
    (hper : Periodic p d) : ∀ (k r : Nat), p (r + k * d) = p r := by
  intro k
  induction k with
  | zero => intro r; simp
  | succ k ih =>
    intro r
    have h : r + (k + 1) * d = (r + k * d) + d := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [h, hper (r + k * d), ih r]

/-- A periodic catalogue is determined by its values below
the period. -/
theorem periodic_eq_mod {p : Nat → Bool} {d : Nat} (_hd : 0 < d)
    (hper : Periodic p d) (r : Nat) : p r = p (r % d) := by
  have hdecomp : r = r % d + (r / d) * d := by
    rw [Nat.mul_comm (r / d) d]
    exact (Nat.mod_add_div r d).symm
  exact (congrArg p hdecomp).trans
    (periodic_add_mul hper (r / d) (r % d))

/-- Every catalogue defined through `r % d` is `d`-periodic. -/
theorem periodic_of_mod {p q : Nat → Bool} {d : Nat} (_hd : 0 < d)
    (h : ∀ r : Nat, p r = q (r % d)) : Periodic p d := by
  intro r
  rw [h (r + d), h r, Nat.add_mod_right]

/-- Counts split over two consecutive windows. -/
theorem count_add (p : Nat → Bool) (a : Nat) :
    ∀ b : Nat,
      count p (a + b) = count p a + count (fun r => p (a + r)) b := by
  intro b
  induction b with
  | zero => simp [count]
  | succ b ih =>
    have h1 : a + (b + 1) = (a + b) + 1 := by omega
    rw [h1]
    show count p (a + b) + (if p (a + b) then 1 else 0) =
      count p a +
        (count (fun r => p (a + r)) b +
          (if p (a + b) then 1 else 0))
    rw [ih]; omega

/-- Over `k` whole periods, a periodic catalogue covers
exactly `k` times its one-period count: repeating a period
neither creates nor destroys coverage. -/
theorem count_period_mul {p : Nat → Bool} {d : Nat}
    (hper : Periodic p d) :
    ∀ k : Nat, count p (k * d) = k * count p d := by
  intro k
  induction k with
  | zero => simp [count]
  | succ k ih =>
    have hsplit : (k + 1) * d = k * d + d := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [hsplit, count_add p (k * d) d, ih]
    have hcong :
        count (fun r => p (k * d + r)) d = count p d := by
      apply count_congr
      intro r _
      have h : k * d + r = r + k * d := by omega
      rw [h]
      exact periodic_add_mul hper k r
    rw [hcong, Nat.add_mul, Nat.one_mul]

/-- The density over whole periods equals the one-period
density (cross-multiplied). -/
theorem count_period_density {p : Nat → Bool} {d : Nat}
    (hper : Periodic p d) (k : Nat) :
    count p (k * d) * d = count p d * (k * d) := by
  rw [count_period_mul hper k]
  ac_rfl

/-- `k` whole periods are full iff one period is full. -/
theorem count_period_full_iff {p : Nat → Bool} {d k : Nat}
    (hper : Periodic p d) (hk : 0 < k) :
    count p (k * d) = k * d ↔ count p d = d := by
  rw [count_period_mul hper k]
  constructor
  · intro h
    exact Nat.eq_of_mul_eq_mul_left hk h
  · intro h
    rw [h]

/-- A full period covers every residue, in every period. -/
theorem periodic_all_of_count_eq {p : Nat → Bool} {d : Nat}
    (hd : 0 < d) (hper : Periodic p d)
    (hfull : count p d = d) (r : Nat) : p r = true := by
  rw [periodic_eq_mod hd hper r]
  exact count_eq_imp_all hfull (r % d) (Nat.mod_lt r hd)

/-- A short period leaves an uncovered residue among any
positive number of periods: repetition cannot fill a gap. -/
theorem exists_uncovered_period {p : Nat → Bool} {d k : Nat}
    (hper : Periodic p d) (hk : 0 < k)
    (hshort : count p d < d) :
    ∃ r : Nat, r < k * d ∧ p r = false := by
  apply exists_false_of_count_lt
  rw [count_period_mul hper k]
  have hle : k * count p d ≤ k * (d - 1) :=
    Nat.mul_le_mul_left k (by omega)
  have hd : 0 < d := by omega
  have hlt : k * (d - 1) < k * d := by
    exact (Nat.mul_lt_mul_left hk).mpr (by omega)
  omega

/-- Payment along the family `f` is `d`-periodic in the
parameter. -/
def PaidPeriodic (f : Nat → Nat) (d : Nat) : Prop :=
  ∀ u : Nat, Paid (f (u + d)) ↔ Paid (f u)

/-- Periodic payment is unchanged by any number of whole
periods. -/
theorem paid_add_mul_of_periodic {f : Nat → Nat} {d : Nat}
    (hper : PaidPeriodic f d) :
    ∀ (k u : Nat), Paid (f (u + k * d)) ↔ Paid (f u) := by
  intro k
  induction k with
  | zero => intro u; simp
  | succ k ih =>
    intro u
    have h : u + (k + 1) * d = (u + k * d) + d := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [h]
    exact (hper (u + k * d)).trans (ih u)

/-- Representative assembly: periodic payment plus every
representative `r < d` paid pays every parameter. -/
theorem paid_of_periodic_reps {f : Nat → Nat} {d : Nat}
    (hd : 0 < d) (hper : PaidPeriodic f d)
    (hreps : ∀ r : Nat, r < d → Paid (f r)) (u : Nat) :
    Paid (f u) := by
  have hdecomp : u = u % d + (u / d) * d := by
    rw [Nat.mul_comm (u / d) d]
    exact (Nat.mod_add_div u d).symm
  have h := (paid_add_mul_of_periodic hper (u / d) (u % d)).mpr
    (hreps (u % d) (Nat.mod_lt u hd))
  rwa [← hdecomp] at h

/-- Representative assembly for the comparison `Q`. -/
theorem q_of_periodic_reps {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {f : Nat → Nat} {d : Nat} (hd : 0 < d)
    (hper : PaidPeriodic f d)
    (hreps : ∀ r : Nat, r < d → Paid (f r)) (u : Nat) :
    Q P (f u) :=
  q_of_paid hinv (paid_of_periodic_reps hd hper hreps u)

/-- Guarded specialization of the representative assembly. -/
theorem q_guarded_of_periodic_reps {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {d : Nat} (hd : 0 < d)
    (hper : PaidPeriodic (fun u => 82 + 576 * u) d)
    (hreps : ∀ r : Nat, r < d → Paid (82 + 576 * r)) (u : Nat) :
    Q P (82 + 576 * u) :=
  q_of_periodic_reps hinv hd hper hreps u

/-- Guarded-40 form: if the period `d` tiles the 40 Guarded
classes (`k * d = 40`) and payment is `d`-periodic, the
representatives below `d` suffice for every Guarded
parameter.  The periodicity hypothesis is the work; this
bridge does not supply it. -/
theorem q_guarded40_of_periodic_reps {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {d k : Nat}
    (_hkd : k * d = 40) (hd : 0 < d)
    (hper : PaidPeriodic (fun u => 82 + 576 * u) d)
    (hreps : ∀ r : Nat, r < d → Paid (82 + 576 * r)) (u : Nat) :
    Q P (82 + 576 * u) :=
  q_guarded_of_periodic_reps hinv hd hper hreps u

/-- Affine Unified-style row specialization of the
representative assembly. -/
theorem q_affine_of_periodic_reps {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {base step d : Nat} (hd : 0 < d)
    (hper : PaidPeriodic (fun n => base + step * n) d)
    (hreps : ∀ r : Nat, r < d → Paid (base + step * r)) (n : Nat) :
    Q P (base + step * n) :=
  q_of_periodic_reps hinv hd hper hreps n

end PeriodBridge
