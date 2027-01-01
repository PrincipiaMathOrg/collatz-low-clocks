set_option maxRecDepth 10000
/- Union-bound bridge for shortcut-invariant predicates.

OverlapBridge accounts exactly for two or three catalogues at a
common modulus.  In practice a row accumulates classes from many
mechanisms -- dyadic merged classes at several depths, ternary
helper classes at several moduli, arrival classes -- and after
refinement to a common modulus `L` the first question is whether
the accumulated catalogues can possibly cover the row at all.
This file is the many-catalogue version of that accounting.
Catalogues are Boolean predicates on residues modulo `L`, kept in
a list `ps`; `anyCat ps r` says some catalogue covers residue
`r`, and `sumCount ps L` adds the individual covered-residue
counts.  Exactly:

* `count_any_le_sum`: the union count is at most the sum of the
  individual counts (the union bound).  Overlaps only make the
  union smaller, never larger, so adding raw counts is an upper
  bound on net coverage, not the coverage itself;
* `count_any_le_length_mul`: if each of the catalogues covers at
  most `m` residues, the union covers at most `ps.length * m`;
* `exists_uncovered_of_sum_lt` /
  `exists_uncovered_of_length_mul_lt`: if the sum of counts (or
  `ps.length * m`) falls short of `L`, some residue class modulo
  `L` is covered by no catalogue in the list -- a witness class
  still to pay, however the overlaps fall;
* `residual_ge`: the residual (uncovered) count is at least
  `L - sumCount ps L`;
* `le_sum_of_count_any_full` / `le_length_mul_of_count_any_full`:
  necessary conditions -- a full union forces
  `L ≤ sumCount ps L` and `L ≤ ps.length * m`, so a catalogue
  family failing either inequality cannot finish the row;
* `q_guarded_of_any_count_full` / `q_affine_of_any_count_full`:
  if the union count does reach `L` and every catalogue pays the
  parameters in its residues, the comparison `Q` holds for every
  parameter, Guarded family `B = 82 + 576 * u` and affine
  Unified-style rows alike, whichever catalogue paid each class.

`Paid B` is the mixed-mode payment disjunction of
MixedCatalogueBridge (arrival / equal-clock merged / helper), and
`hinv` is an explicit binder on every theorem that needs it (no
`variable (inv ...)`).

This is an assembly/counting interface only.  It computes no
actual overlap, exhibits no payment for any class, pays no
residue class, does not prove Guarded 40/40 or Unified 40/40,
discharges neither callback, and does not prove Collatz.
Two/three-catalogue inclusion-exclusion is OverlapBridge,
refinement to a common modulus is RefinementBridge, and the
concrete dyadic/ternary class lists are the inputs whose union
this interface would bound. -/

namespace UnionBoundBridge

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

/-- Invariance propagates along iterates. -/
theorem p_iter {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) (k n : Nat) :
    P (iter k n) ↔ P n := by
  induction k with
  | zero => exact Iff.rfl
  | succ k ih => exact (hinv (iter k n)).symm.trans ih

/-- Meeting values agree. -/
theorem p_agree_of_meet {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {x y a c : Nat}
    (h : iter a x = iter c y) : P x ↔ P y := by
  have hx : P x ↔ P (iter a x) := (p_iter hinv a x).symm
  have hy : P y ↔ P (iter c y) := (p_iter hinv c y).symm
  rw [h] at hx
  exact hx.trans hy.symm

/-- Any one payment mode gives the comparison. -/
theorem q_of_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {B : Nat}
    (h : Paid B) : Q P B := by
  unfold Q
  rcases h with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ | ⟨k, hk⟩ |
    ⟨H, a, c, b, d, ha, hb⟩
  · exact (p_agree_of_meet hinv (x := B) (y := 1)
        (a := a) (c := 0) ha).trans
      (p_agree_of_meet hinv (x := 9 * B - 1) (y := 1)
        (a := b) (c := 0) hb).symm
  · exact p_agree_of_meet hinv hk
  · exact (p_agree_of_meet hinv ha).trans
      (p_agree_of_meet hinv hb).symm

/-- `count p L` is the number of residues `r < L` with `p r`. -/
def count (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | L + 1 => count p L + (if p L then 1 else 0)

/-- `anyCat ps r`: some catalogue in the list covers residue `r`. -/
def anyCat : List (Nat → Bool) → Nat → Bool
  | [], _ => false
  | p :: ps, r => p r || anyCat ps r

/-- `sumCount ps L`: the individual covered-residue counts, added
with overlaps counted as many times as they occur. -/
def sumCount : List (Nat → Bool) → Nat → Nat
  | [], _ => 0
  | p :: ps, L => count p L + sumCount ps L

theorem count_le (p : Nat → Bool) (L : Nat) : count p L ≤ L := by
  induction L with
  | zero => exact Nat.zero_le _
  | succ L ih =>
    unfold count
    split <;> omega

/-- Two-catalogue union bound: the union counts no more than the
sum, with equality only when the overlap is empty. -/
theorem count_or_le (a b : Nat → Bool) (L : Nat) :
    count (fun r => a r || b r) L ≤ count a L + count b L := by
  induction L with
  | zero => exact Nat.zero_le _
  | succ L ih =>
    unfold count
    cases ha : a L <;> cases hb : b L <;> simp <;> omega

/-- The union bound for a list of catalogues: net coverage is at
most the sum of the individual counts, however they overlap. -/
theorem count_false (L : Nat) : count (fun _ => false) L = 0 := by
  induction L with
  | zero => rfl
  | succ L ih => unfold count; simp [ih]

theorem count_any_le_sum (ps : List (Nat → Bool)) (L : Nat) :
    count (anyCat ps) L ≤ sumCount ps L := by
  induction ps with
  | nil =>
    show count (fun _ => false) L ≤ 0
    rw [count_false]
    exact Nat.zero_le _
  | cons p ps ih =>
    have h := count_or_le p (anyCat ps) L
    show count (fun r => p r || anyCat ps r) L ≤
      count p L + sumCount ps L
    omega

/-- Bounded catalogues: if each covers at most `m` residues, the
sum of counts is at most `ps.length * m`. -/
theorem sumCount_le_length_mul {ps : List (Nat → Bool)}
    {L m : Nat}
    (h : ∀ p : Nat → Bool, p ∈ ps → count p L ≤ m) :
    sumCount ps L ≤ ps.length * m := by
  induction ps with
  | nil => exact Nat.zero_le _
  | cons p ps ih =>
    have hp : count p L ≤ m := h p (by simp)
    have ih' := ih (fun q hq => h q (List.mem_cons_of_mem p hq))
    unfold sumCount
    simp [List.length_cons, Nat.succ_mul]
    omega

/-- Bounded catalogues, union form: the union covers at most
`ps.length * m` residues. -/
theorem count_any_le_length_mul {ps : List (Nat → Bool)}
    {L m : Nat}
    (h : ∀ p : Nat → Bool, p ∈ ps → count p L ≤ m) :
    count (anyCat ps) L ≤ ps.length * m :=
  Nat.le_trans (count_any_le_sum ps L)
    (sumCount_le_length_mul h)

/-- Monotonicity: a catalogue contained in another counts no
more. -/
theorem count_mono {a b : Nat → Bool} {L : Nat}
    (hsub : ∀ r : Nat, r < L → a r = true → b r = true) :
    count a L ≤ count b L := by
  induction L with
  | zero => exact Nat.zero_le _
  | succ L ih =>
    unfold count
    have ih' := ih (fun r hr => hsub r (Nat.lt_succ_of_lt hr))
    cases ha : a L with
    | false => simp; cases b L <;> simp <;> omega
    | true =>
      have hb : b L = true := hsub L (Nat.lt_succ_self L) ha
      simp [hb]; omega

/-- Adding a catalogue never shrinks the union count. -/
theorem count_any_cons_ge (p : Nat → Bool)
    (ps : List (Nat → Bool)) (L : Nat) :
    count (anyCat ps) L ≤ count (anyCat (p :: ps)) L := by
  apply count_mono
  intro r _ hr
  unfold anyCat
  cases hp : p r <;> simp [hr]

/-- Residual count: uncovered + covered = modulus. -/
theorem count_not_add (p : Nat → Bool) (L : Nat) :
    count (fun r => !p r) L + count p L = L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    unfold count
    cases hp : p L <;> simp <;> omega

/-- Residual lower bound: at least `L - sumCount ps L` residue
classes are covered by no catalogue in the list.  Overlaps can
only push the residual higher. -/
theorem residual_ge (ps : List (Nat → Bool)) (L : Nat) :
    L - sumCount ps L ≤ count (fun r => !(anyCat ps r)) L := by
  have h1 := count_not_add (anyCat ps) L
  have h2 := count_any_le_sum ps L
  omega

/-- A full count covers every residue. -/
theorem count_eq_imp_all {p : Nat → Bool} {L : Nat}
    (h : count p L = L) : ∀ r : Nat, r < L → p r = true := by
  induction L with
  | zero => intro r hr; omega
  | succ L ih =>
    have hle := count_le p L
    unfold count at h
    cases hp : p L with
    | false =>
      simp [hp] at h
      omega
    | true =>
      simp [hp] at h
      have hL : count p L = L := by omega
      intro r hr
      by_cases hrn : r = L
      · rw [hrn]; exact hp
      · exact ih hL r (by omega)

/-- A positive count exhibits a covered residue. -/
theorem count_pos_imp_exists {p : Nat → Bool} {L : Nat}
    (h : 0 < count p L) : ∃ r : Nat, r < L ∧ p r = true := by
  induction L with
  | zero => simp [count] at h
  | succ L ih =>
    unfold count at h
    cases hp : p L with
    | true => exact ⟨L, Nat.lt_succ_self L, hp⟩
    | false =>
      simp [hp] at h
      obtain ⟨r, hr, hpr⟩ := ih h
      exact ⟨r, Nat.lt_succ_of_lt hr, hpr⟩

/-- A short count exhibits an uncovered residue. -/
theorem exists_uncovered_of_count_lt {p : Nat → Bool} {L : Nat}
    (h : count p L < L) : ∃ r : Nat, r < L ∧ p r = false := by
  have hnot := count_not_add p L
  have hpos : 0 < count (fun r => !p r) L := by omega
  obtain ⟨r, hr, hpr⟩ := count_pos_imp_exists hpos
  refine ⟨r, hr, ?_⟩
  cases hp : p r with
  | false => rfl
  | true => simp [hp] at hpr

/-- Shortfall obstruction: if the sum of individual counts falls
short of the modulus, some residue class is covered by no
catalogue in the list, however the overlaps fall. -/
theorem exists_uncovered_of_sum_lt {ps : List (Nat → Bool)}
    {L : Nat} (h : sumCount ps L < L) :
    ∃ r : Nat, r < L ∧ anyCat ps r = false :=
  exists_uncovered_of_count_lt
    (Nat.lt_of_le_of_lt (count_any_le_sum ps L) h)

/-- Bounded-catalogue obstruction: `ps.length * m < L` with each
catalogue covering at most `m` residues leaves a residue class
covered by none of them. -/
theorem exists_uncovered_of_length_mul_lt
    {ps : List (Nat → Bool)} {L m : Nat}
    (hbound : ∀ p : Nat → Bool, p ∈ ps → count p L ≤ m)
    (h : ps.length * m < L) :
    ∃ r : Nat, r < L ∧ anyCat ps r = false :=
  exists_uncovered_of_count_lt
    (Nat.lt_of_le_of_lt (count_any_le_length_mul hbound) h)

/-- Necessary condition: a full union forces the sum of counts
to reach the modulus. -/
theorem le_sum_of_count_any_full {ps : List (Nat → Bool)}
    {L : Nat} (hfull : count (anyCat ps) L = L) :
    L ≤ sumCount ps L := by
  have h := count_any_le_sum ps L
  omega

/-- Necessary condition, bounded form: a full union of
catalogues each covering at most `m` residues forces
`L ≤ ps.length * m`. -/
theorem le_length_mul_of_count_any_full
    {ps : List (Nat → Bool)} {L m : Nat}
    (hbound : ∀ p : Nat → Bool, p ∈ ps → count p L ≤ m)
    (hfull : count (anyCat ps) L = L) :
    L ≤ ps.length * m := by
  have h := count_any_le_length_mul hbound
  omega

/-- A covered residue is covered by a named catalogue in the
list. -/
theorem exists_mem_of_anyCat {ps : List (Nat → Bool)} {r : Nat}
    (h : anyCat ps r = true) :
    ∃ p : Nat → Bool, p ∈ ps ∧ p r = true := by
  induction ps with
  | nil => simp [anyCat] at h
  | cons p ps ih =>
    unfold anyCat at h
    cases hp : p r with
    | true => exact ⟨p, by simp, hp⟩
    | false =>
      simp [hp] at h
      obtain ⟨q, hq, hqr⟩ := ih h
      exact ⟨q, List.mem_cons_of_mem p hq, hqr⟩

/-- Many-catalogue assembly, Guarded family: if the union count
reaches the modulus and every catalogue pays the Guarded
parameters in its residues, every Guarded parameter is paid by
some catalogue and the comparison holds throughout. -/
theorem q_guarded_of_any_count_full {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {L : Nat} (hL : 0 < L)
    {ps : List (Nat → Bool)}
    (hpay : ∀ p : Nat → Bool, p ∈ ps → ∀ r u : Nat,
      u % L = r → p r = true → Paid (82 + 576 * u))
    (hfull : count (anyCat ps) L = L) :
    ∀ u : Nat, Q P (82 + 576 * u) := by
  intro u
  have hcov := count_eq_imp_all hfull (u % L) (Nat.mod_lt u hL)
  obtain ⟨p, hp, hpr⟩ := exists_mem_of_anyCat hcov
  exact q_of_paid hinv (hpay p hp (u % L) u rfl hpr)

/-- Many-catalogue assembly, affine Unified-style row: dyadic
merged classes, ternary helper classes, and arrival classes
refined to a common modulus `L` whose union count is `L` cover
the row, whichever catalogue paid each class. -/
theorem q_affine_of_any_count_full {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {L base step : Nat} (hL : 0 < L)
    {ps : List (Nat → Bool)}
    (hpay : ∀ p : Nat → Bool, p ∈ ps → ∀ r n : Nat,
      n % L = r → p r = true → Paid (base + step * n))
    (hfull : count (anyCat ps) L = L) :
    ∀ n : Nat, Q P (base + step * n) := by
  intro n
  have hcov := count_eq_imp_all hfull (n % L) (Nat.mod_lt n hL)
  obtain ⟨p, hp, hpr⟩ := exists_mem_of_anyCat hcov
  exact q_of_paid hinv (hpay p hp (n % L) n rfl hpr)

end UnionBoundBridge
