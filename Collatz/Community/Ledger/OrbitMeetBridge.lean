set_option maxRecDepth 10000
/- Orbit-meet bridge for shortcut-invariant predicates.

Catalogue payment is usually stated in one of three modes:
both arms arrive at `1`, the arms meet at an equal clock, or a
helper meets both arms.  All three are instances of one notion:
the two forward orbits intersect.  This file isolates that
notion, `Meet x y := ∃ a b, iter a x = iter b y`, with no
requirement that the clocks agree, and records exactly what it
does and does not give:

* `meet_refl`, `meet_symm`, `meet_trans`: `Meet` is an
  equivalence relation.  Transitivity is the chain rule behind
  helper chains: if `x` meets `y` and `y` meets `z`, then `x`
  meets `z`, by iterating both meeting values to a common
  clock offset.
* `meet_iter_left` / `meet_iter_right` and
  `meet_shift_left_iff` / `meet_shift_right_iff`: shifting
  either side along its own orbit neither creates nor destroys
  a meeting.  In particular a meeting can always be moved to
  any later point of either orbit.
* `meet_of_equal_clock`, `meet_of_arrival_one`, and
  `meet_of_common_helper`: the three catalogue modes
  (equal-clock merged, arrival, helper) each give a meeting of
  the two arms.
* `meet_tail`: a meeting persists along the common tail:
  `iter (a + t) x = iter (b + t) y` for every `t`.  Note the
  clocks stay offset by `b - a`; an unequal-clock meeting does
  NOT by itself give an equal-clock meeting.
  `meet_equal_clock_of_cycle` gives the extra hypothesis that
  does convert: if the meeting value is periodic with the
  clock offset as a period, the clocks can be equalized.
* `p_agree_of_meet`, `q_of_meet`, `paid_of_meet`: under the
  explicit invariance hypothesis `hinv`, meeting arms agree
  on `P`, i.e. the comparison `Q P B` holds, and a meeting is
  a payment in the mixed-mode sense of MixedCatalogueBridge
  (helper `H = B`).
* `q_of_two_meets`: a helper meeting both arms (at any
  clocks) gives `Q`, by transitivity.
* `q_guarded_of_residue_meets` / `q_affine_of_residue_meets`:
  a residue catalogue in which every class's arms meet (at
  any clocks, possibly different clocks per class) assembles
  to `Q` for every parameter, Guarded family `B = 82 + 576*u`
  and affine Unified-style rows alike.

`Paid B` is the mixed-mode payment disjunction of
MixedCatalogueBridge (arrival / equal-clock merged / helper),
and `hinv` is an explicit binder on every theorem that needs
it (no `variable (inv ...)`).

This is an assembly/interface lemma only.  It exhibits no
meeting for any concrete pair, pays no residue class, does
not prove Guarded 40/40 or Unified 40/40, discharges neither
callback, and does not prove Collatz.  Whether the arms of a
given class meet at all -- at equal or unequal clocks --
remains the work. -/

namespace OrbitMeetBridge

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

/-- The forward orbits of `x` and `y` intersect, at possibly
different clocks. -/
def Meet (x y : Nat) : Prop :=
  ∃ a b : Nat, iter a x = iter b y

theorem iter_add (a b n : Nat) : iter (a + b) n = iter a (iter b n) := by
  induction a with
  | zero => simp [iter]
  | succ a ih =>
    have h : a + 1 + b = (a + b) + 1 := by omega
    rw [h]
    show T (iter (a + b) n) = T (iter a (iter b n))
    rw [ih]

theorem iter_add' (a b n : Nat) : iter (a + b) n = iter b (iter a n) := by
  rw [Nat.add_comm a b, iter_add]

theorem p_iter {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) (k n : Nat) :
    P n ↔ P (iter k n) := by
  induction k with
  | zero => exact Iff.rfl
  | succ k ih =>
    show P n ↔ P (T (iter k n))
    exact ih.trans (hinv (iter k n))

theorem meet_refl (x : Nat) : Meet x x :=
  ⟨0, 0, rfl⟩

theorem meet_symm {x y : Nat} (h : Meet x y) : Meet y x := by
  obtain ⟨a, b, hab⟩ := h
  exact ⟨b, a, hab.symm⟩

theorem meet_trans {x y z : Nat} (h₁ : Meet x y) (h₂ : Meet y z) :
    Meet x z := by
  obtain ⟨a, b, hab⟩ := h₁
  obtain ⟨c, d, hcd⟩ := h₂
  refine ⟨a + c, d + b, ?_⟩
  rw [iter_add', iter_add', hab, ← hcd, ← iter_add', ← iter_add',
    Nat.add_comm c b]

theorem meet_iter_left (k x : Nat) : Meet (iter k x) x :=
  ⟨0, k, rfl⟩

theorem meet_iter_right (k x : Nat) : Meet x (iter k x) :=
  ⟨k, 0, rfl⟩

theorem meet_shift_left_iff {x y : Nat} :
    Meet (T x) y ↔ Meet x y := by
  constructor
  · rintro ⟨a, b, hab⟩
    refine ⟨a + 1, b, ?_⟩
    show T (iter a x) = iter b y
    have h : iter a (T x) = T (iter a x) := by
      have := iter_add a 1 x
      simpa [iter] using this.symm
    rw [← h]
    exact hab
  · rintro ⟨a, b, hab⟩
    cases a with
    | zero =>
      refine ⟨0, b + 1, ?_⟩
      show T x = iter (b + 1) y
      show T x = T (iter b y)
      have hx : x = iter b y := hab
      rw [hx]
    | succ a =>
      refine ⟨a, b, ?_⟩
      have h : iter a (T x) = T (iter a x) := by
        have := iter_add a 1 x
        simpa [iter] using this.symm
      rw [h]
      exact hab

theorem meet_shift_right_iff {x y : Nat} :
    Meet x (T y) ↔ Meet x y :=
  ⟨fun h => meet_symm (meet_shift_left_iff.mp (meet_symm h)),
   fun h => meet_symm (meet_shift_left_iff.mpr (meet_symm h))⟩

theorem meet_of_equal_clock {x y k : Nat}
    (h : iter k x = iter k y) : Meet x y :=
  ⟨k, k, h⟩

theorem meet_of_arrival_one {x y a b : Nat}
    (ha : iter a x = 1) (hb : iter b y = 1) : Meet x y :=
  ⟨a, b, by rw [ha, hb]⟩

theorem meet_of_common_helper {x y H a c b d : Nat}
    (h₁ : iter a x = iter c H) (h₂ : iter b y = iter d H) :
    Meet x y :=
  meet_trans ⟨a, c, h₁⟩ (meet_symm ⟨b, d, h₂⟩)

theorem meet_tail {x y : Nat} (h : Meet x y) :
    ∃ a b : Nat, ∀ t : Nat, iter (a + t) x = iter (b + t) y := by
  obtain ⟨a, b, hab⟩ := h
  refine ⟨a, b, fun t => ?_⟩
  rw [iter_add', iter_add', hab]

/-- An unequal-clock meeting equalizes only with extra input:
if the meeting value returns to itself after the clock offset,
both arms can be read at the later clock. -/
theorem meet_equal_clock_of_cycle {x y a b : Nat}
    (hab : iter a x = iter b y) (hle : a ≤ b)
    (hcyc : iter (b - a) (iter a x) = iter a x) :
    iter b x = iter b y := by
  have h1 : iter b x = iter (b - a) (iter a x) := by
    calc iter b x = iter (a + (b - a)) x := by
            rw [Nat.add_sub_cancel' hle]
      _ = iter (b - a) (iter a x) := iter_add' a (b - a) x
  rw [h1, hcyc, hab]

theorem p_agree_of_meet {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {x y : Nat} (h : Meet x y) :
    P x ↔ P y := by
  obtain ⟨a, b, hab⟩ := h
  exact (p_iter hinv a x).trans
    (by rw [hab]; exact (p_iter hinv b y).symm)

theorem q_of_meet {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {B : Nat}
    (h : Meet B (9 * B - 1)) : Q P B :=
  p_agree_of_meet hinv h

theorem paid_of_meet {B : Nat} (h : Meet B (9 * B - 1)) :
    Paid B := by
  obtain ⟨a, b, hab⟩ := h
  exact Or.inr (Or.inr ⟨B, a, a, b, a, rfl, hab.symm⟩)

theorem q_of_two_meets {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {B H : Nat}
    (h₁ : Meet B H) (h₂ : Meet (9 * B - 1) H) : Q P B :=
  q_of_meet hinv (meet_trans h₁ (meet_symm h₂))

theorem q_guarded_of_residue_meets {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {M : Nat}
    (h : ∀ r : Nat, r < M → ∀ u : Nat, u % M = r →
      Meet (82 + 576 * u) (9 * (82 + 576 * u) - 1))
    (hM : 0 < M) (u : Nat) :
    Q P (82 + 576 * u) :=
  q_of_meet hinv (h (u % M) (Nat.mod_lt u hM) u rfl)

theorem q_affine_of_residue_meets {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {M base step : Nat}
    (h : ∀ r : Nat, r < M → ∀ n : Nat, n % M = r →
      Meet (base + step * n) (9 * (base + step * n) - 1))
    (hM : 0 < M) (n : Nat) :
    Q P (base + step * n) :=
  q_of_meet hinv (h (n % M) (Nat.mod_lt n hM) n rfl)

end OrbitMeetBridge
