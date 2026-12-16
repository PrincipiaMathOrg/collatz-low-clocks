set_option maxRecDepth 10000
/- Overlap bridge for shortcut-invariant predicates.

Catalogue counts from different mechanisms cannot simply be added:
a dyadic merged class and a ternary helper class may cover some of
the same parameters, and every ternary note so far has had to say
"overlap with the binary paid classes not computed, so no net
density gain claimed".  This file is the counting interface for
that gap.  Two (or three) catalogues are recorded as Boolean
predicates `a b : Nat -> Bool` on residues modulo a common modulus
`L` (refine dyadic and ternary classes to a common multiple first;
see RefinementBridge).  Then, exactly:

* `count_or_add_count_and`: union count + overlap count =
  `count a + count b` (inclusion-exclusion), so the net coverage
  is the sum of the two counts minus the overlap, never more;
* `count_disjoint`: if the overlap is empty the counts do add;
* `count_not_add`: the residual (uncovered) count is
  `L - count (a || b)`, and a positive residual exhibits an
  uncovered residue (`exists_uncovered_of_count_lt`);
* `count_eq_imp_all` + `q_guarded_of_union_count_full` /
  `q_affine_of_union_count_full`: if the union count reaches `L`,
  every residue is covered by at least one catalogue and the
  comparison `Q` holds for every parameter, Guarded family
  `B = 82 + 576 * u` and affine Unified-style rows alike;
* `count_or3_inclusion_exclusion`: the three-catalogue version
  (e.g. arrival + merged + helper modes counted separately).

`Paid B` is the mixed-mode payment disjunction of
MixedCatalogueBridge (arrival / equal-clock merged / helper), and
`hinv` is an explicit binder on every theorem that needs it (no
`variable (inv ...)`).

This is an assembly/counting interface only.  It computes no
actual overlap, exhibits no payment for any class, pays no residue
class, does not prove Guarded 40/40 or Unified 40/40, discharges
neither callback, and does not prove Collatz.  Mixed-mode assembly
is MixedCatalogueBridge, refinement to a common modulus is
RefinementBridge, and the concrete dyadic/ternary class lists are
the inputs whose overlap this interface would account. -/

namespace OverlapBridge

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

theorem count_le (p : Nat → Bool) (L : Nat) : count p L ≤ L := by
  induction L with
  | zero => exact Nat.zero_le _
  | succ L ih =>
    unfold count
    split <;> omega

/-- Inclusion-exclusion for two catalogues at a common modulus:
union + overlap = sum of the two counts.  Net coverage is the
sum minus the overlap; adding raw counts overstates it by exactly
the overlap. -/
theorem count_or_add_count_and (a b : Nat → Bool) (L : Nat) :
    count (fun r => a r || b r) L + count (fun r => a r && b r) L =
      count a L + count b L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    unfold count
    cases ha : a L <;> cases hb : b L <;>
      simp <;> omega

/-- Net union count, subtraction form. -/
theorem count_or_eq (a b : Nat → Bool) (L : Nat) :
    count (fun r => a r || b r) L =
      count a L + count b L - count (fun r => a r && b r) L := by
  have h := count_or_add_count_and a b L
  omega

/-- Empty overlap counts zero. -/
theorem count_and_eq_zero_of_disjoint {a b : Nat → Bool} :
    ∀ {L : Nat},
      (∀ r : Nat, r < L → ¬ (a r = true ∧ b r = true)) →
      count (fun r => a r && b r) L = 0 := by
  intro L
  induction L with
  | zero => intro _; rfl
  | succ L ih =>
    intro hdisj
    unfold count
    have hL : (fun r => a r && b r) L = false := by
      cases h : (fun r => a r && b r) L with
      | false => rfl
      | true =>
        exfalso
        apply hdisj L (Nat.lt_succ_self L)
        cases ha : a L <;> cases hb : b L <;> simp [ha, hb] at h ⊢
    simp [hL]
    exact ih (fun r hr => hdisj r (Nat.lt_succ_of_lt hr))

/-- Disjoint catalogues: counts add, no correction needed. -/
theorem count_disjoint {a b : Nat → Bool} {L : Nat}
    (hdisj : ∀ r : Nat, r < L → ¬ (a r = true ∧ b r = true)) :
    count (fun r => a r || b r) L = count a L + count b L := by
  have h := count_or_add_count_and a b L
  have hand := count_and_eq_zero_of_disjoint hdisj
  omega

/-- Monotonicity: a catalogue contained in another counts no more. -/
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

/-- Residual count: uncovered + covered = modulus. -/
theorem count_not_add (p : Nat → Bool) (L : Nat) :
    count (fun r => !p r) L + count p L = L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    unfold count
    cases hp : p L <;> simp <;> omega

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

/-- A short count exhibits an uncovered residue: the residual is
not just a number, it has a witness class still to pay. -/
theorem exists_uncovered_of_count_lt {p : Nat → Bool} {L : Nat}
    (h : count p L < L) : ∃ r : Nat, r < L ∧ p r = false := by
  have hnot := count_not_add p L
  have hpos : 0 < count (fun r => !p r) L := by omega
  obtain ⟨r, hr, hpr⟩ := count_pos_imp_exists hpos
  refine ⟨r, hr, ?_⟩
  cases hp : p r with
  | false => rfl
  | true => simp [hp] at hpr

/-- Three-catalogue inclusion-exclusion (arrival + merged +
helper counted separately): union + pairwise overlaps =
singles + triple overlap. -/
theorem count_or3_inclusion_exclusion (a b c : Nat → Bool) (L : Nat) :
    count (fun r => a r || b r || c r) L +
        (count (fun r => a r && b r) L +
         count (fun r => a r && c r) L +
         count (fun r => b r && c r) L) =
      (count a L + count b L + count c L) +
        count (fun r => a r && b r && c r) L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    unfold count
    cases ha : a L <;> cases hb : b L <;> cases hc : c L <;>
      simp <;> omega

/-- Two catalogues whose union count reaches the modulus cover
the whole Guarded family: every parameter's residue is in at
least one catalogue, whichever mode paid it. -/
theorem q_guarded_of_union_count_full {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {L : Nat} (hL : 0 < L)
    {a b : Nat → Bool}
    (ha : ∀ r u : Nat, u % L = r → a r = true →
      Paid (82 + 576 * u))
    (hb : ∀ r u : Nat, u % L = r → b r = true →
      Paid (82 + 576 * u))
    (hfull : count (fun r => a r || b r) L = L) :
    ∀ u : Nat, Q P (82 + 576 * u) := by
  intro u
  have hcov := count_eq_imp_all hfull (u % L) (Nat.mod_lt u hL)
  cases har : a (u % L) with
  | true => exact q_of_paid hinv (ha (u % L) u rfl har)
  | false =>
    have hbr : b (u % L) = true := by
      cases hb' : b (u % L) with
      | true => rfl
      | false => simp [har, hb'] at hcov
    exact q_of_paid hinv (hb (u % L) u rfl hbr)

/-- Same union-full assembly for an affine Unified-style row:
dyadic merged classes and ternary helper classes, refined to a
common modulus `L`, whose union count is `L`, cover the row. -/
theorem q_affine_of_union_count_full {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {L base step : Nat} (hL : 0 < L)
    {a b : Nat → Bool}
    (ha : ∀ r n : Nat, n % L = r → a r = true →
      Paid (base + step * n))
    (hb : ∀ r n : Nat, n % L = r → b r = true →
      Paid (base + step * n))
    (hfull : count (fun r => a r || b r) L = L) :
    ∀ n : Nat, Q P (base + step * n) := by
  intro n
  have hcov := count_eq_imp_all hfull (n % L) (Nat.mod_lt n hL)
  cases har : a (n % L) with
  | true => exact q_of_paid hinv (ha (n % L) n rfl har)
  | false =>
    have hbr : b (n % L) = true := by
      cases hb' : b (n % L) with
      | true => rfl
      | false => simp [har, hb'] at hcov
    exact q_of_paid hinv (hb (n % L) n rfl hbr)

/-- Residual form: if the union count falls short, some residue
class modulo `L` is in neither catalogue -- the exact statement
behind "overlap not computed, no net gain claimed" is that the
shortfall `L - count (a || b)` counts those classes. -/
theorem exists_residue_in_neither_of_union_count_lt
    {L : Nat} {a b : Nat → Bool}
    (h : count (fun r => a r || b r) L < L) :
    ∃ r : Nat, r < L ∧ a r = false ∧ b r = false := by
  obtain ⟨r, hr, hpr⟩ := exists_uncovered_of_count_lt h
  refine ⟨r, hr, ?_, ?_⟩
  · cases ha : a r with
    | false => rfl
    | true => simp [ha] at hpr
  · cases hb : b r with
    | false => rfl
    | true => simp [hb] at hpr

end OverlapBridge
