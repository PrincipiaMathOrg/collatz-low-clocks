set_option maxRecDepth 10000
/- Pigeonhole / averaging bridge for shortcut-invariant
predicates.

OverlapBridge (n-236d4436cc) accounts for the overlap of two
catalogues at a common modulus, and UnionBoundBridge
(n-92eb0ed617) bounds a union by the sum of counts.  This file
is the threshold interface those counts feed into, standalone
with no imports: when counts are large enough, an overlap (or a
small/large weight, or a crowded fibre) is forced to exist,
whether or not anyone has computed where it is.

* `sum_le_of_disjoint` / `exists_overlap_of_sum_gt`: two
  catalogues `a b` on residues `< L` with
  `L < count a L + count b L` overlap somewhere: some residue
  `r < L` is covered by both.  In particular
  (`exists_overlap_of_both_gt_half`) two catalogues each
  covering more than half the residues overlap, with Guarded-40
  (`exists_overlap_guarded40`: counts summing past 40, e.g. each
  at least 21) and affine-row forms.  Forced overlap is not
  coverage: it says the two counts cannot be added, it does not
  pay any class.
* Averaging over residues: for weights `w : Nat → Nat`,
  `sumTo w M` is the total weight on residues `< M`.
  `exists_lt_or_mul_le_sumTo` and
  `exists_gt_or_sumTo_le_mul` are the two averaging
  dichotomies, with the usable corollaries
  `exists_le_of_sumTo_lt_mul_succ` (total below `M * (a + 1)`
  forces a residue of weight at most `a`) and
  `exists_gt_of_mul_lt_sumTo` (total above `M * a` forces a
  residue of weight above `a`).  E.g. a catalogue whose
  per-class clock bounds sum below `M * (a + 1)` has a class
  payable within clock `a` -- exhibiting that class still
  requires the concrete bounds.
* Fibre pigeonhole: a map `φ` sending residues `< N` into
  residues `< M` has `sum_fibreCount :` the fibre counts over
  `y < M` sum to exactly `N`.  Hence
  `le_mul_of_fibre_le` (every fibre at most `k` gives
  `N ≤ k * M`) and `exists_fibre_gt_of_mul_lt`
  (`k * M < N` forces a fibre with more than `k` preimages).
  E.g. more than `k * 40` parameters mapped into the 40 Guarded
  classes force `k + 1` of them into one class
  (`exists_fibre_gt_guarded40`).
* `q_of_forced_overlap_paid`: the one payment assembly --
  if every residue is covered by catalogue `a` or catalogue
  `b` and every covered class is paid, the comparison holds
  for every parameter, under the explicit invariance
  hypothesis `hinv`.  The pigeonhole results above do not
  supply that covering hypothesis; they only force overlaps
  and crowded fibres.

`Paid B` is the mixed-mode payment disjunction of
MixedCatalogueBridge (arrival / equal-clock merged / helper),
and `hinv` is an explicit binder on every theorem that needs
it (no `variable (inv ...)`).

This is a counting/interface lemma only.  It computes no
actual overlap, exhibits no payment for any concrete class,
pays no residue class, does not prove Guarded 40/40 or
Unified 40/40, discharges neither callback, and does not
prove Collatz.  Density below 1 is not proof coverage, and a
forced overlap is a warning against adding counts, not new
coverage. -/

namespace PigeonholeBridge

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

/-- Disjoint catalogues fit: if no residue `< L` is covered by
both `a` and `b`, their counts sum to at most `L`. -/
theorem sum_le_of_disjoint {a b : Nat → Bool} :
    ∀ {L : Nat},
      (∀ r : Nat, r < L → ¬ (a r = true ∧ b r = true)) →
      count a L + count b L ≤ L := by
  intro L
  induction L with
  | zero => intro _; exact Nat.zero_le _
  | succ L ih =>
    intro hdisj
    have ih' := ih (fun r hr => hdisj r (by omega))
    unfold count
    cases ha : a L <;> cases hb : b L <;> simp_all <;> omega

/-- Forced overlap: counts summing past `L` overlap somewhere.
The two counts therefore cannot be added as net coverage. -/
theorem exists_overlap_of_sum_gt {a b : Nat → Bool} {L : Nat}
    (h : L < count a L + count b L) :
    ∃ r : Nat, r < L ∧ a r = true ∧ b r = true := by
  rcases Classical.em
      (∃ r : Nat, r < L ∧ a r = true ∧ b r = true) with hcon | hcon
  · exact hcon
  · exfalso
    have hle := sum_le_of_disjoint (a := a) (b := b) (L := L)
      (fun r hr hboth => hcon ⟨r, hr, hboth.1, hboth.2⟩)
    omega

/-- Two catalogues each covering more than half the residues
overlap: `2 * count > L` for both. -/
theorem exists_overlap_of_both_gt_half {a b : Nat → Bool}
    {L : Nat} (ha : L < 2 * count a L)
    (hb : L < 2 * count b L) :
    ∃ r : Nat, r < L ∧ a r = true ∧ b r = true :=
  exists_overlap_of_sum_gt (by omega)

/-- Guarded-40 form: two catalogues on the 40 Guarded classes
whose counts sum past 40 (e.g. each at least 21) share a
class.  This forces an overlap; it pays no class. -/
theorem exists_overlap_guarded40 {a b : Nat → Bool}
    (h : 40 < count a 40 + count b 40) :
    ∃ r : Nat, r < 40 ∧ a r = true ∧ b r = true :=
  exists_overlap_of_sum_gt h

/-- Affine Unified-style row form at modulus `M`. -/
theorem exists_overlap_affine {a b : Nat → Bool} {M : Nat}
    (h : M < count a M + count b M) :
    ∃ r : Nat, r < M ∧ a r = true ∧ b r = true :=
  exists_overlap_of_sum_gt h

/-- `sumTo w M` is the total weight on residues `< M`. -/
def sumTo (w : Nat → Nat) : Nat → Nat
  | 0 => 0
  | M + 1 => sumTo w M + w M

/-- Averaging dichotomy, small side: some residue has weight
below `a`, or the total is at least `M * a`. -/
theorem exists_lt_or_mul_le_sumTo (w : Nat → Nat) :
    ∀ (M a : Nat),
      (∃ r : Nat, r < M ∧ w r < a) ∨ M * a ≤ sumTo w M := by
  intro M
  induction M with
  | zero =>
    intro a
    exact Or.inr (by simp [sumTo])
  | succ M ih =>
    intro a
    rcases ih a with ⟨r, hr, hwr⟩ | hsum
    · exact Or.inl ⟨r, by omega, hwr⟩
    · by_cases hw : w M < a
      · exact Or.inl ⟨M, by omega, hw⟩
      · refine Or.inr ?_
        unfold sumTo
        have h1 : (M + 1) * a = M * a + a := by
          rw [Nat.succ_mul]
        omega

/-- Averaging dichotomy, large side: some residue has weight
above `a`, or the total is at most `M * a`. -/
theorem exists_gt_or_sumTo_le_mul (w : Nat → Nat) :
    ∀ (M a : Nat),
      (∃ r : Nat, r < M ∧ a < w r) ∨ sumTo w M ≤ M * a := by
  intro M
  induction M with
  | zero =>
    intro a
    exact Or.inr (by simp [sumTo])
  | succ M ih =>
    intro a
    rcases ih a with ⟨r, hr, hwr⟩ | hsum
    · exact Or.inl ⟨r, by omega, hwr⟩
    · by_cases hw : a < w M
      · exact Or.inl ⟨M, by omega, hw⟩
      · refine Or.inr ?_
        unfold sumTo
        have h1 : (M + 1) * a = M * a + a := by
          rw [Nat.succ_mul]
        omega

/-- Total below `M * (a + 1)` forces a residue of weight at
most `a`: some class is at or below the average bound. -/
theorem exists_le_of_sumTo_lt_mul_succ {w : Nat → Nat}
    {M a : Nat} (h : sumTo w M < M * (a + 1)) :
    ∃ r : Nat, r < M ∧ w r ≤ a := by
  rcases exists_lt_or_mul_le_sumTo w M (a + 1) with
    ⟨r, hr, hwr⟩ | hsum
  · exact ⟨r, hr, by omega⟩
  · omega

/-- Total above `M * a` forces a residue of weight above
`a`: some class exceeds the average bound. -/
theorem exists_gt_of_mul_lt_sumTo {w : Nat → Nat}
    {M a : Nat} (h : M * a < sumTo w M) :
    ∃ r : Nat, r < M ∧ a < w r := by
  rcases exists_gt_or_sumTo_le_mul w M a with
    ⟨r, hr, hwr⟩ | hsum
  · exact ⟨r, hr, hwr⟩
  · omega

/-- `fibreCount φ y N` is the number of residues `r < N`
mapped by `φ` to `y`. -/
def fibreCount (φ : Nat → Nat) (y N : Nat) : Nat :=
  count (fun r => decide (φ r = y)) N

/-- Pointwise-equal weights below the bound have equal
totals. -/
theorem sumTo_congr {w v : Nat → Nat} :
    ∀ {M : Nat}, (∀ z : Nat, z < M → w z = v z) →
      sumTo w M = sumTo v M := by
  intro M
  induction M with
  | zero => intro _; rfl
  | succ M ih =>
    intro h
    unfold sumTo
    rw [ih (fun z hz => h z (by omega)), h M (by omega)]

/-- Incrementing one weight below the bound increments the
total by one. -/
theorem sumTo_update_add {w : Nat → Nat} :
    ∀ {M y : Nat}, y < M →
      sumTo (fun z => w z + (if z = y then 1 else 0)) M =
        sumTo w M + 1 := by
  intro M
  induction M with
  | zero => intro y hy; omega
  | succ M ih =>
    intro y hy
    unfold sumTo
    by_cases hyM : y = M
    · have h2 : sumTo (fun z => w z + (if z = y then 1 else 0)) M =
          sumTo w M :=
        sumTo_congr (fun z hz => by
          simp [show z ≠ y by omega])
      rw [h2]
      have h1 : w M + (if M = y then 1 else 0) = w M + 1 := by
        simp [show M = y by omega]
      rw [h1]
      omega
    · have hy' : y < M := by omega
      rw [ih hy']
      have h1 : w M + (if M = y then 1 else 0) = w M := by
        simp [show M ≠ y by omega]
      rw [h1]
      omega

/-- The zero weight has total zero. -/
theorem sumTo_zero : ∀ M : Nat, sumTo (fun _ => 0) M = 0 := by
  intro M
  induction M with
  | zero => rfl
  | succ M ih =>
    unfold sumTo
    rw [ih]

/-- Fibre counts sum to the domain size, when `φ` maps
residues `< N` into residues `< M`. -/
theorem sum_fibreCount {φ : Nat → Nat} {M : Nat} :
    ∀ {N : Nat}, (∀ r : Nat, r < N → φ r < M) →
      sumTo (fun y => fibreCount φ y N) M = N := by
  intro N
  induction N with
  | zero =>
    intro _
    have h0 : sumTo (fun y => fibreCount φ y 0) M =
        sumTo (fun _ => 0) M :=
      sumTo_congr (fun z _ => rfl)
    rw [h0]
    exact sumTo_zero M
  | succ N ih =>
    intro hφ
    have ih' := ih (fun r hr => hφ r (by omega))
    have hstep : ∀ y : Nat,
        fibreCount φ y (N + 1) =
          fibreCount φ y N + (if y = φ N then 1 else 0) := by
      intro y
      have hcount : ∀ p : Nat → Bool,
          count p (N + 1) =
            count p N + (if p N then 1 else 0) := fun p => rfl
      unfold fibreCount
      rw [hcount]
      by_cases hy : y = φ N
      · have hd : decide (φ N = y) = true := by
          simp only [decide_eq_true_eq]
          omega
        rw [hd]
        simp only [hy, ↓reduceIte]
      · have hd : decide (φ N = y) = false := by
          simp only [decide_eq_false_iff_not]
          omega
        rw [hd]
        simp only [Bool.false_eq_true, hy, ↓reduceIte]
    have hfun : (fun y => fibreCount φ y (N + 1)) =
        (fun y => fibreCount φ y N +
          (if y = φ N then 1 else 0)) :=
      funext hstep
    rw [hfun, sumTo_update_add (hφ N (by omega)), ih']

/-- Every fibre at most `k` bounds the domain: `N ≤ k * M`. -/
theorem le_mul_of_fibre_le {φ : Nat → Nat} {M N k : Nat}
    (hφ : ∀ r : Nat, r < N → φ r < M)
    (hfib : ∀ y : Nat, y < M → fibreCount φ y N ≤ k) :
    N ≤ k * M := by
  have hsum := sum_fibreCount (φ := φ) (M := M) (N := N) hφ
  rcases exists_gt_or_sumTo_le_mul
      (fun y => fibreCount φ y N) M k with
    ⟨y, hy, hgt⟩ | hle
  · exact absurd (hfib y hy) (by omega)
  · rw [hsum] at hle
    have hcomm : M * k = k * M := Nat.mul_comm M k
    omega

/-- Fibre pigeonhole: `k * M < N` forces a fibre with more
than `k` preimages. -/
theorem exists_fibre_gt_of_mul_lt {φ : Nat → Nat}
    {M N k : Nat}
    (hφ : ∀ r : Nat, r < N → φ r < M)
    (h : k * M < N) :
    ∃ y : Nat, y < M ∧ k < fibreCount φ y N := by
  rcases Classical.em
      (∃ y : Nat, y < M ∧ k < fibreCount φ y N) with hcon | hcon
  · exact hcon
  · exfalso
    have hle := le_mul_of_fibre_le hφ
      (fun y hy => Nat.le_of_not_lt
        (fun hgt => hcon ⟨y, hy, hgt⟩))
    omega

/-- Guarded-40 fibre form: more than `k * 40` parameters
mapped into the 40 Guarded classes force one class to receive
more than `k` of them. -/
theorem exists_fibre_gt_guarded40 {φ : Nat → Nat}
    {N k : Nat}
    (hφ : ∀ r : Nat, r < N → φ r < 40)
    (h : k * 40 < N) :
    ∃ y : Nat, y < 40 ∧ k < fibreCount φ y N :=
  exists_fibre_gt_of_mul_lt hφ h

/-- Payment assembly (the covering hypothesis is an input,
not a pigeonhole conclusion): if every residue mod `M` is
covered by catalogue `a` or catalogue `b`, and every covered
class is paid, the comparison holds for every parameter. -/
theorem q_of_forced_overlap_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {f : Nat → Nat} {a b : Nat → Bool} {M : Nat} (hM : 0 < M)
    (hcover : ∀ r : Nat, r < M → a r = true ∨ b r = true)
    (hpaid : ∀ r : Nat, r < M →
      a r = true ∨ b r = true → ClassPaid f r M)
    (u : Nat) : Q P (f u) := by
  have hr : u % M < M := Nat.mod_lt u hM
  exact q_of_paid hinv
    (hpaid (u % M) hr (hcover (u % M) hr) u rfl)

/-- Guarded specialization of the assembly. -/
theorem q_guarded_of_forced_overlap_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {a b : Nat → Bool} {M : Nat} (hM : 0 < M)
    (hcover : ∀ r : Nat, r < M → a r = true ∨ b r = true)
    (hpaid : ∀ r : Nat, r < M →
      a r = true ∨ b r = true →
      ClassPaid (fun u => 82 + 576 * u) r M)
    (u : Nat) : Q P (82 + 576 * u) :=
  q_of_forced_overlap_paid hinv hM hcover hpaid u

/-- Affine Unified-style row specialization of the
assembly. -/
theorem q_affine_of_forced_overlap_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {base step M : Nat} (hM : 0 < M)
    {a b : Nat → Bool}
    (hcover : ∀ r : Nat, r < M → a r = true ∨ b r = true)
    (hpaid : ∀ r : Nat, r < M →
      a r = true ∨ b r = true →
      ClassPaid (fun n => base + step * n) r M)
    (n : Nat) : Q P (base + step * n) :=
  q_of_forced_overlap_paid hinv hM hcover hpaid n

end PigeonholeBridge
