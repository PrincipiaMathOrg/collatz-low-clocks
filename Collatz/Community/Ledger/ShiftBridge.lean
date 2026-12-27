set_option maxRecDepth 10000
/- Cyclic-shift bridge for shortcut-invariant predicates.

SymmetryBridge (n-437c660a8f) assembles a catalogue by
involution orbits, OverlapBridge (n-236d4436cc) counts unions
and intersections of two catalogues, and PigeonholeBridge
(n-e607e7ccd0) gives forced-overlap thresholds.  This file is
the cyclic-shift (translation) interface, standalone with no
imports: a catalogue `p` of residues mod `M` is shifted by
`shiftCat p M r = p ((r + 1) % M)`, and `shiftBy M s p` is
the `s`-fold shift.

* `count_shiftCat` / `count_shiftBy`: shifting a catalogue
  neither creates nor destroys covered residues -- the count
  (hence the density) is exactly preserved, for every shift.
  `shiftBy_apply` identifies the `s`-fold shift pointwise as
  `p ((r + s) % M)` on residues `r < M`, `shiftBy_period`
  says shifting by the full modulus `M` is the identity on
  residues, and `shiftBy_add` says shifts compose by adding
  their amounts.  A shifted catalogue therefore cannot be
  fuller than the original: `exists_uncovered_shiftBy`
  (a catalogue short of full stays short under every shift),
  `count_and_shiftBy_le` (overlap with a shifted catalogue
  is at most either catalogue's count) and
  `count_or_shiftBy_le` (union with a shifted catalogue is
  at most the sum of the counts).
* `ShiftInvariant p M`: the catalogue is unchanged by the
  successor shift on residues.  Then every residue agrees
  with residue `0` (`eq_zero_of_shiftInvariant`), so the
  count is `0` or the full `M`
  (`count_eq_zero_or_full_of_shiftInvariant`): a nonempty
  shift-invariant catalogue is everything
  (`count_eq_full_of_shiftInvariant_of_pos`), and a
  not-full one is empty
  (`count_eq_zero_of_shiftInvariant_of_lt`).  There is no
  partial shift-invariant catalogue to hide in.
* Payment assembly: if class payment itself is
  shift-invariant (`ShiftInvariantPaid f M`), paying the
  single class `0` pays every class
  (`classPaid_all_of_shiftInvariantPaid`,
  `q_of_one_class_of_shiftInvariantPaid`), with Guarded
  (`82 + 576 * u`, including a 40-class form) and affine
  Unified-style row specializations.  Dually,
  `q_of_shiftBy_count_full`: if some shift of a catalogue
  is full and the catalogue's own classes are paid, every
  parameter is paid -- but by count preservation the
  unshifted catalogue was already full, so shifting is
  never a way to manufacture coverage.

`Paid B` is the mixed-mode payment disjunction of
MixedCatalogueBridge (arrival / equal-clock merged / helper),
and `hinv` is an explicit binder on every theorem that needs
it (no `variable (inv ...)`).

This is an assembly/interface lemma only.  It exhibits no
shift-invariant concrete Guarded/Unified catalogue, pays no
residue class, does not prove Guarded 40/40 or Unified 40/40,
discharges neither callback, and does not prove Collatz. -/

namespace ShiftBridge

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

/-- The successor shift of a catalogue mod `M`. -/
def shiftCat (p : Nat → Bool) (M : Nat) : Nat → Bool :=
  fun r => p ((r + 1) % M)

/-- The `s`-fold cyclic shift of a catalogue mod `M`. -/
def shiftBy (M : Nat) : Nat → (Nat → Bool) → (Nat → Bool)
  | 0, p => p
  | s + 1, p => shiftCat (shiftBy M s p) M

/-- Reducing one summand first does not change a sum mod `M`. -/
theorem mod_add_mod (a b M : Nat) :
    (a % M + b) % M = (a + b) % M := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

/-- The `s`-fold shift is translation by `s` on residues. -/
theorem shiftBy_apply {M : Nat} (hM : 0 < M) :
    ∀ (s : Nat) (p : Nat → Bool) (r : Nat), r < M →
      shiftBy M s p r = p ((r + s) % M) := by
  intro s
  induction s with
  | zero =>
    intro p r hr
    show p r = p ((r + 0) % M)
    rw [Nat.add_zero, Nat.mod_eq_of_lt hr]
  | succ s ih =>
    intro p r hr
    show shiftBy M s p ((r + 1) % M) = p ((r + (s + 1)) % M)
    rw [ih p ((r + 1) % M) (Nat.mod_lt _ hM),
      mod_add_mod (r + 1) s M,
      show r + 1 + s = r + (s + 1) by omega]

/-- Shifting by the full modulus is the identity on residues. -/
theorem shiftBy_period {M : Nat} (hM : 0 < M) (p : Nat → Bool)
    {r : Nat} (hr : r < M) : shiftBy M M p r = p r := by
  rw [shiftBy_apply hM M p r hr, Nat.add_mod_right,
    Nat.mod_eq_of_lt hr]

/-- Shifts compose by adding their amounts, on residues. -/
theorem shiftBy_add {M : Nat} (hM : 0 < M) (s t : Nat)
    (p : Nat → Bool) {r : Nat} (hr : r < M) :
    shiftBy M (s + t) p r = shiftBy M t (shiftBy M s p) r := by
  rw [shiftBy_apply hM (s + t) p r hr,
    shiftBy_apply hM t (shiftBy M s p) r hr,
    shiftBy_apply hM s p ((r + t) % M) (Nat.mod_lt _ hM),
    mod_add_mod (r + t) s M,
    show r + t + s = r + (s + t) by omega]

/-- The shifted catalogue at `r + 1`, plus the value at `0`,
is the whole catalogue one residue further. -/
theorem count_succ_add (p : Nat → Bool) :
    ∀ M : Nat,
      count (fun r => p (r + 1)) M + (if p 0 then 1 else 0) =
        count p (M + 1) := by
  intro M
  induction M with
  | zero =>
    show 0 + (if p 0 then 1 else 0) =
      count p 0 + (if p 0 then 1 else 0)
    rfl
  | succ M ih =>
    show (count (fun r => p (r + 1)) M +
        (if p (M + 1) then 1 else 0)) + (if p 0 then 1 else 0) =
      count p (M + 1) + (if p (M + 1) then 1 else 0)
    omega

/-- Shifting a catalogue by one preserves its count exactly. -/
theorem count_shiftCat (p : Nat → Bool) :
    ∀ M : Nat, count (shiftCat p M) M = count p M := by
  intro M
  cases M with
  | zero => rfl
  | succ M =>
    show count (shiftCat p (M + 1)) M +
        (if shiftCat p (M + 1) M then 1 else 0) =
      count p (M + 1)
    have hcong : count (shiftCat p (M + 1)) M =
        count (fun r => p (r + 1)) M :=
      count_congr (fun r hr => by
        show p ((r + 1) % (M + 1)) = p (r + 1)
        rw [Nat.mod_eq_of_lt (by omega)])
    have hlast : shiftCat p (M + 1) M = p 0 := by
      show p ((M + 1) % (M + 1)) = p 0
      rw [Nat.mod_self]
    rw [hcong, hlast]
    exact count_succ_add p M

/-- Shifting a catalogue by any amount preserves its count
exactly: translation neither creates nor destroys coverage. -/
theorem count_shiftBy (M : Nat) :
    ∀ (s : Nat) (p : Nat → Bool),
      count (shiftBy M s p) M = count p M := by
  intro s
  induction s with
  | zero => intro p; rfl
  | succ s ih =>
    intro p
    show count (shiftCat (shiftBy M s p) M) M = count p M
    rw [count_shiftCat, ih]

/-- A catalogue short of full stays short under every shift:
some residue is uncovered by the shifted catalogue too. -/
theorem exists_uncovered_shiftBy {p : Nat → Bool} {M : Nat}
    (h : count p M < M) (s : Nat) :
    ∃ r : Nat, r < M ∧ shiftBy M s p r = false := by
  apply exists_false_of_count_lt
  rw [count_shiftBy]
  exact h

/-- Overlap with a shifted catalogue is at most either
catalogue's own count. -/
theorem count_and_shiftBy_le (p q : Nat → Bool) (M s : Nat) :
    count (fun r => p r && shiftBy M s q r) M ≤ count p M ∧
    count (fun r => p r && shiftBy M s q r) M ≤ count q M := by
  constructor
  · apply count_mono
    intro r _ hr
    simp only [Bool.and_eq_true] at hr
    exact hr.1
  · have hmono :
        count (fun r => p r && shiftBy M s q r) M ≤
          count (shiftBy M s q) M := by
      apply count_mono
      intro r _ hr
      simp only [Bool.and_eq_true] at hr
      exact hr.2
    rwa [count_shiftBy] at hmono

/-- Union with a shifted catalogue is at most the sum of the
two counts. -/
theorem count_or_shiftBy_le (p q : Nat → Bool) (M s : Nat) :
    count (fun r => p r || shiftBy M s q r) M ≤
      count p M + count q M := by
  have hor : ∀ (a b : Nat → Bool) (L : Nat),
      count (fun r => a r || b r) L ≤ count a L + count b L := by
    intro a b L
    induction L with
    | zero => exact Nat.zero_le _
    | succ L ih =>
      show count (fun r => a r || b r) L +
          (if a L || b L then 1 else 0) ≤
        (count a L + (if a L then 1 else 0)) +
          (count b L + (if b L then 1 else 0))
      cases ha : a L <;> cases hb : b L <;> simp <;> omega
  have h := hor p (shiftBy M s q) M
  rwa [count_shiftBy] at h

/-- A catalogue unchanged by the successor shift on residues. -/
def ShiftInvariant (p : Nat → Bool) (M : Nat) : Prop :=
  ∀ r : Nat, r < M → p ((r + 1) % M) = p r

/-- In a shift-invariant catalogue every residue agrees with
residue `0`. -/
theorem eq_zero_of_shiftInvariant {p : Nat → Bool} {M : Nat}
    (hinv : ShiftInvariant p M) :
    ∀ r : Nat, r < M → p r = p 0 := by
  intro r
  induction r with
  | zero => intro _; rfl
  | succ r ih =>
    intro hr
    have hstep : p (r + 1) = p r := by
      have h : p ((r + 1) % M) = p r := hinv r (by omega)
      rwa [Nat.mod_eq_of_lt hr] at h
    rw [hstep]
    exact ih (by omega)

/-- A shift-invariant catalogue has count `0` or the full `M`:
there is no partial shift-invariant catalogue. -/
theorem count_eq_zero_or_full_of_shiftInvariant
    {p : Nat → Bool} {M : Nat} (hinv : ShiftInvariant p M) :
    count p M = 0 ∨ count p M = M := by
  cases hp0 : p 0 with
  | false =>
    left
    apply count_eq_zero_of_all_false
    intro r hr
    rw [eq_zero_of_shiftInvariant hinv r hr, hp0]
  | true =>
    right
    apply count_eq_of_all
    intro r hr
    rw [eq_zero_of_shiftInvariant hinv r hr, hp0]

/-- A nonempty shift-invariant catalogue is everything. -/
theorem count_eq_full_of_shiftInvariant_of_pos
    {p : Nat → Bool} {M : Nat} (hinv : ShiftInvariant p M)
    (hpos : 0 < count p M) : count p M = M := by
  rcases count_eq_zero_or_full_of_shiftInvariant hinv with h | h
  · omega
  · exact h

/-- A not-full shift-invariant catalogue is empty. -/
theorem count_eq_zero_of_shiftInvariant_of_lt
    {p : Nat → Bool} {M : Nat} (hinv : ShiftInvariant p M)
    (hlt : count p M < M) : count p M = 0 := by
  rcases count_eq_zero_or_full_of_shiftInvariant hinv with h | h
  · exact h
  · omega

/-- Class payment unchanged by the successor shift of the
residue class. -/
def ShiftInvariantPaid (f : Nat → Nat) (M : Nat) : Prop :=
  ∀ r : Nat, r < M →
    (ClassPaid f ((r + 1) % M) M ↔ ClassPaid f r M)

/-- Under shift-invariant payment, paying class `0` pays
every class. -/
theorem classPaid_all_of_shiftInvariantPaid
    {f : Nat → Nat} {M : Nat} (hinv : ShiftInvariantPaid f M)
    (h0 : ClassPaid f 0 M) :
    ∀ r : Nat, r < M → ClassPaid f r M := by
  intro r
  induction r with
  | zero => intro _; exact h0
  | succ r ih =>
    intro hr
    have hstep : ClassPaid f ((r + 1) % M) M ↔ ClassPaid f r M :=
      hinv r (by omega)
    rw [Nat.mod_eq_of_lt hr] at hstep
    exact hstep.mpr (ih (by omega))

/-- One-class assembly: shift-invariant payment plus class
`0` paid gives the comparison for every parameter. -/
theorem q_of_one_class_of_shiftInvariantPaid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {f : Nat → Nat} {M : Nat} (hM : 0 < M)
    (hshift : ShiftInvariantPaid f M)
    (h0 : ClassPaid f 0 M) (u : Nat) : Q P (f u) := by
  apply q_of_paid hinv
  exact classPaid_all_of_shiftInvariantPaid hshift h0
    (u % M) (Nat.mod_lt u hM) u rfl

/-- Guarded specialization of the one-class assembly. -/
theorem q_guarded_of_one_class_of_shiftInvariantPaid
    {P : Nat → Prop} (hinv : ∀ n, P n ↔ P (T n))
    {M : Nat} (hM : 0 < M)
    (hshift : ShiftInvariantPaid (fun u => 82 + 576 * u) M)
    (h0 : ClassPaid (fun u => 82 + 576 * u) 0 M) (u : Nat) :
    Q P (82 + 576 * u) :=
  q_of_one_class_of_shiftInvariantPaid hinv hM hshift h0 u

/-- Guarded-40 form: shift-invariant payment among the 40
Guarded classes plus class `0` paid pays every Guarded
parameter. -/
theorem q_guarded40_of_one_class_of_shiftInvariantPaid
    {P : Nat → Prop} (hinv : ∀ n, P n ↔ P (T n))
    (hshift : ShiftInvariantPaid (fun u => 82 + 576 * u) 40)
    (h0 : ClassPaid (fun u => 82 + 576 * u) 0 40) (u : Nat) :
    Q P (82 + 576 * u) :=
  q_guarded_of_one_class_of_shiftInvariantPaid hinv (by omega)
    hshift h0 u

/-- Affine Unified-style row specialization of the one-class
assembly. -/
theorem q_affine_of_one_class_of_shiftInvariantPaid
    {P : Nat → Prop} (hinv : ∀ n, P n ↔ P (T n))
    {base step M : Nat} (hM : 0 < M)
    (hshift : ShiftInvariantPaid (fun n => base + step * n) M)
    (h0 : ClassPaid (fun n => base + step * n) 0 M) (n : Nat) :
    Q P (base + step * n) :=
  q_of_one_class_of_shiftInvariantPaid hinv hM hshift h0 n

/-- If some shift of a catalogue is full and the catalogue's
own classes are paid, every parameter is paid.  By count
preservation the unshifted catalogue was already full:
shifting manufactures no coverage. -/
theorem q_of_shiftBy_count_full {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {f : Nat → Nat} {p : Nat → Bool} {M s : Nat} (hM : 0 < M)
    (hcount : count (shiftBy M s p) M = M)
    (hpaid : ∀ r : Nat, r < M → p r = true → ClassPaid f r M)
    (u : Nat) : Q P (f u) := by
  apply q_of_paid hinv
  have hfull : count p M = M := by
    rwa [count_shiftBy] at hcount
  exact hpaid (u % M) (Nat.mod_lt u hM)
    (count_eq_imp_all hfull (u % M) (Nat.mod_lt u hM)) u rfl

/-- Guarded specialization of the shifted-full assembly. -/
theorem q_guarded_of_shiftBy_count_full {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {p : Nat → Bool} {M s : Nat} (hM : 0 < M)
    (hcount : count (shiftBy M s p) M = M)
    (hpaid : ∀ r : Nat, r < M → p r = true →
      ClassPaid (fun u => 82 + 576 * u) r M)
    (u : Nat) : Q P (82 + 576 * u) :=
  q_of_shiftBy_count_full hinv hM hcount hpaid u

/-- Affine Unified-style row specialization of the
shifted-full assembly. -/
theorem q_affine_of_shiftBy_count_full {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {base step M s : Nat} {p : Nat → Bool} (hM : 0 < M)
    (hcount : count (shiftBy M s p) M = M)
    (hpaid : ∀ r : Nat, r < M → p r = true →
      ClassPaid (fun n => base + step * n) r M)
    (n : Nat) : Q P (base + step * n) :=
  q_of_shiftBy_count_full hinv hM hcount hpaid n

end ShiftBridge
