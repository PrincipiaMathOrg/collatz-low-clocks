set_option maxRecDepth 10000
/- Catalogue-density bridge for shortcut-invariant predicates.

Catalogue notes constantly quote densities: a dyadic class is
`1 / 2^d` of a row, a ternary class is `1 / 3^e`, a union covers
some fraction, a residual is what is left.  OverlapBridge and
UnionBoundBridge account for counts at a common modulus;
RefinementBridge says refining a catalogue neither creates nor
destroys coverage.  This file is the density layer on top of
those counts, stated with cross-multiplied natural-number
inequalities so no rational-number library is needed:
`DensLe p L a b` means `count p L * b ≤ a * L`, i.e. the
covered fraction `count p L / L` is at most `a / b`, and
`DensEq p L a b` is the corresponding equality.  Exactly:

* `count_refine`: refining a catalogue modulo `L` to modulo
  `k * L` multiplies its count by exactly `k` -- each covered
  class lifts to `k` covered classes and no others;
* `densEq_refine` / `densLe_refine`: refinement therefore
  preserves density exactly.  A lift of an already-paid class
  (mod 81 to mod 243, depth `d` to depth `d + e`) has the same
  density as its parent and is not new coverage;
* `count_single` / `densEq_single`: one residue class modulo
  `L` has density exactly `1 / L`, with dyadic (`1 / 2^d`) and
  ternary (`1 / 3^e`) instances -- the density quoted for one
  merged or helper class;
* `count_or_disjoint` / `densEq_or_disjoint`: disjoint
  catalogues have densities that add (cross-multiplied form);
  without disjointness only the union bound
  `densLe_or_add` holds: union density is at most the sum of
  the densities, so adding quoted densities of overlapping
  catalogues overstates net coverage;
* `densEq_one_iff_count_eq` / `densEq_one_iff_all`: density
  exactly `1` iff every residue is covered -- there is no
  density-`1` catalogue with a residual class;
* `exists_uncovered_of_dens_lt_one`: density strictly below
  `1` (cross-multiplied: `count p L < L`) exhibits a residue
  class covered by nothing, however close to `1` the density is;
* `residual_density`: covered density `a / b` forces the
  residual count to satisfy `count (not p) L * b + a * L = b * L`;
* `q_guarded_of_density_one` / `q_affine_of_density_one`: a
  density-`1` catalogue whose residues all pay gives the
  comparison `Q` for every parameter, Guarded family
  `B = 82 + 576 * u` and affine Unified-style rows alike.

`Paid B` is the mixed-mode payment disjunction of
MixedCatalogueBridge (arrival / equal-clock merged / helper),
and `hinv` is an explicit binder on every theorem that needs
it (no `variable (inv ...)`).

This is a counting/assembly interface only.  It computes no
actual density, exhibits no payment for any class, pays no
residue class, does not prove Guarded 40/40 or Unified 40/40,
discharges neither callback, and does not prove Collatz.
Density below `1` is not proof coverage, and density `1` of a
catalogue is only as good as the payment of each of its
classes, which remains the work. -/

namespace CatalogueDensityBridge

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

/-- Density at most `a / b`, cross-multiplied:
`count p L / L ≤ a / b` iff `count p L * b ≤ a * L`. -/
def DensLe (p : Nat → Bool) (L a b : Nat) : Prop :=
  count p L * b ≤ a * L

/-- Density exactly `a / b`, cross-multiplied. -/
def DensEq (p : Nat → Bool) (L a b : Nat) : Prop :=
  count p L * b = a * L

theorem count_le (p : Nat → Bool) (L : Nat) : count p L ≤ L := by
  induction L with
  | zero => exact Nat.zero_le _
  | succ L ih =>
    unfold count
    split <;> omega

/-- Counts only depend on values below the modulus. -/
theorem count_congr {p q : Nat → Bool} {L : Nat}
    (h : ∀ r : Nat, r < L → p r = q r) :
    count p L = count q L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    unfold count
    rw [ih (fun r hr => h r (Nat.lt_succ_of_lt hr)),
      h L (Nat.lt_succ_self L)]

/-- Splitting a count at an offset. -/
theorem count_add (p : Nat → Bool) (m n : Nat) :
    count p (m + n) = count p m + count (fun s => p (m + s)) n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    have h1 : count p (m + (n + 1))
        = count p (m + n) + (if p (m + n) then 1 else 0) := rfl
    have h2 : count (fun s => p (m + s)) (n + 1)
        = count (fun s => p (m + s)) n
          + (if p (m + n) then 1 else 0) := rfl
    rw [h1, h2, ih]
    omega

/-- One refined block counts exactly the parent catalogue. -/
theorem count_block (p : Nat → Bool) (k L : Nat) :
    count (fun s => p ((k * L + s) % L)) L = count p L := by
  apply count_congr
  intro r hr
  have h1 : (k * L + r) % L = r % L := by
    rw [Nat.add_comm (k * L) r, Nat.add_mul_mod_self_right]
  rw [h1, Nat.mod_eq_of_lt hr]

/-- Refinement multiplies the count by exactly the refinement
factor: each covered class lifts to `k` covered classes. -/
theorem count_refine (p : Nat → Bool) (k L : Nat) :
    count (fun s => p (s % L)) (k * L) = k * count p L := by
  induction k with
  | zero => simp [count]
  | succ k ih =>
    have h1 : (k + 1) * L = k * L + L := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [h1, count_add, ih]
    have h2 : count (fun s => p ((k * L + s) % L)) L
        = count p L := count_block p k L
    rw [h2]
    rw [Nat.succ_mul]

/-- Refinement preserves density exactly (equality form):
a lift has the same density as its parent class. -/
theorem densEq_refine {p : Nat → Bool} {k L a b : Nat}
    (hk : 0 < k) :
    DensEq (fun s => p (s % L)) (k * L) a b ↔ DensEq p L a b := by
  unfold DensEq
  rw [count_refine]
  constructor
  · intro h
    apply Nat.mul_right_cancel (m := k) hk
    have h2 : count p L * b * k = (k * count p L) * b := by ac_rfl
    have h3 : a * L * k = a * (k * L) := by ac_rfl
    rw [h2, h3]; exact h
  · intro h
    have h2 : (k * count p L) * b = k * (a * L) := by
      have h3 : (k * count p L) * b = k * (count p L * b) := by ac_rfl
      rw [h3, h]
    rw [h2]; ac_rfl

/-- Refinement preserves density bounds. -/
theorem densLe_refine {p : Nat → Bool} {k L a b : Nat}
    (hk : 0 < k) :
    DensLe (fun s => p (s % L)) (k * L) a b ↔ DensLe p L a b := by
  unfold DensLe
  rw [count_refine]
  constructor
  · intro h
    have h2 : k * (count p L * b) ≤ k * (a * L) := by
      have h3 : k * (count p L * b) = (k * count p L) * b := by ac_rfl
      have h4 : k * (a * L) = a * (k * L) := by ac_rfl
      rw [h3, h4]; exact h
    exact Nat.le_of_mul_le_mul_left h2 hk
  · intro h
    have h2 : k * (count p L * b) ≤ k * (a * L) :=
      Nat.mul_le_mul_left k h
    have h3 : (k * count p L) * b = k * (count p L * b) := by ac_rfl
    have h4 : a * (k * L) = k * (a * L) := by ac_rfl
    omega

theorem count_false (L : Nat) : count (fun _ => false) L = 0 := by
  induction L with
  | zero => rfl
  | succ L ih =>
    have h : count (fun _ => false) (L + 1)
        = count (fun _ => false) L := rfl
    rw [h]; exact ih

/-- One residue class counts once. -/
theorem count_single {r L : Nat} (hr : r < L) :
    count (fun s => s == r) L = 1 := by
  induction L with
  | zero => omega
  | succ L ih =>
    unfold count
    by_cases h : r = L
    · subst h
      have h1 : count (fun s => s == r) r = 0 := by
        have hlt : ∀ s : Nat, s < r → (s == r) = false := by
          intro s hs
          simp [Nat.ne_of_lt hs]
        have h2 := count_congr (p := fun s => s == r)
          (q := fun _ => false) (L := r) hlt
        rw [h2]
        exact count_false r
      simp [h1]
    · have hr' : r < L := by omega
      rw [ih hr']
      have : (L == r) = false := by
        simp [Nat.ne_of_gt hr']
      simp [this]

/-- One residue class modulo `L` has density exactly `1 / L`. -/
theorem densEq_single {r L : Nat} (hr : r < L) :
    DensEq (fun s => s == r) L 1 L := by
  unfold DensEq
  rw [count_single hr]

/-- One dyadic class at depth `d` has density `1 / 2^d`. -/
theorem densEq_single_dyadic {r d : Nat} (hr : r < 2 ^ d) :
    DensEq (fun s => s == r) (2 ^ d) 1 (2 ^ d) :=
  densEq_single hr

/-- One ternary class at modulus `3^e` has density `1 / 3^e`. -/
theorem densEq_single_ternary {r e : Nat} (hr : r < 3 ^ e) :
    DensEq (fun s => s == r) (3 ^ e) 1 (3 ^ e) :=
  densEq_single hr

/-- Disjoint catalogues: counts add. -/
theorem count_or_disjoint {a b : Nat → Bool} {L : Nat}
    (hdisj : ∀ r : Nat, r < L → a r = true → b r = false) :
    count (fun r => a r || b r) L = count a L + count b L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    unfold count
    rw [ih (fun r hr => hdisj r (Nat.lt_succ_of_lt hr))]
    cases ha : a L with
    | false => cases b L <;> simp <;> omega
    | true =>
      have hb : b L = false := hdisj L (Nat.lt_succ_self L) ha
      simp [hb]; omega

/-- Disjoint catalogues: densities add (cross-multiplied,
common denominator `b * d`). -/
theorem densEq_or_disjoint {a b : Nat → Bool} {L x y u v : Nat}
    (hdisj : ∀ r : Nat, r < L → a r = true → b r = false)
    (ha : DensEq a L x y) (hb : DensEq b L u v) :
    DensEq (fun r => a r || b r) L (x * v + u * y) (y * v) := by
  unfold DensEq at *
  rw [count_or_disjoint hdisj]
  have h1 : (count a L + count b L) * (y * v)
      = (count a L * y) * v + (count b L * v) * y := by
    rw [Nat.add_mul]; congr 1 <;> ac_rfl
  rw [h1, ha, hb, Nat.add_mul]
  congr 1 <;> ac_rfl

/-- Two-catalogue union bound on counts. -/
theorem count_or_le (a b : Nat → Bool) (L : Nat) :
    count (fun r => a r || b r) L ≤ count a L + count b L := by
  induction L with
  | zero => exact Nat.zero_le _
  | succ L ih =>
    unfold count
    cases ha : a L <;> cases hb : b L <;> simp <;> omega

/-- Without disjointness, union density is at most the sum of
the densities: adding quoted densities of overlapping
catalogues overstates net coverage. -/
theorem densLe_or_add {a b : Nat → Bool} {L x y u v : Nat}
    (ha : DensLe a L x y) (hb : DensLe b L u v) :
    DensLe (fun r => a r || b r) L (x * v + u * y) (y * v) := by
  unfold DensLe at *
  have hle := count_or_le a b L
  have h1 : count (fun r => a r || b r) L * (y * v)
      ≤ (count a L + count b L) * (y * v) :=
    Nat.mul_le_mul_right _ hle
  have h2 : (count a L + count b L) * (y * v)
      = (count a L * y) * v + (count b L * v) * y := by
    rw [Nat.add_mul]; congr 1 <;> ac_rfl
  have h3 : (count a L * y) * v ≤ (x * L) * v :=
    Nat.mul_le_mul_right v ha
  have h4 : (count b L * v) * y ≤ (u * L) * y :=
    Nat.mul_le_mul_right y hb
  have h5 : (x * v + u * y) * L = (x * L) * v + (u * L) * y := by
    rw [Nat.add_mul]; congr 1 <;> ac_rfl
  omega

/-- Full count covers every residue. -/
theorem count_eq_imp_all {p : Nat → Bool} {L : Nat}
    (h : count p L = L) :
    ∀ r : Nat, r < L → p r = true := by
  induction L with
  | zero => intro r hr; omega
  | succ L ih =>
    intro r hr
    unfold count at h
    have hle := count_le p L
    cases hp : p L with
    | false =>
      simp [hp] at h
      omega
    | true =>
      simp [hp] at h
      have hcount : count p L = L := by omega
      by_cases hrl : r = L
      · subst hrl; exact hp
      · exact ih hcount r (by omega)

/-- Every residue covered gives full count. -/
theorem count_eq_of_all {p : Nat → Bool} {L : Nat}
    (h : ∀ r : Nat, r < L → p r = true) :
    count p L = L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    unfold count
    rw [ih (fun r hr => h r (Nat.lt_succ_of_lt hr)),
      h L (Nat.lt_succ_self L)]
    simp

/-- Density exactly `1` iff the count is full. -/
theorem densEq_one_iff_count_eq {p : Nat → Bool} {L : Nat} :
    DensEq p L 1 1 ↔ count p L = L := by
  unfold DensEq
  simp

/-- Density exactly `1` iff every residue is covered: no
density-`1` catalogue has a residual class. -/
theorem densEq_one_iff_all {p : Nat → Bool} {L : Nat} :
    DensEq p L 1 1 ↔ ∀ r : Nat, r < L → p r = true := by
  rw [densEq_one_iff_count_eq]
  constructor
  · exact count_eq_imp_all
  · exact count_eq_of_all

/-- Density strictly below `1` exhibits an uncovered residue,
however close to `1` the density is. -/
theorem exists_uncovered_of_dens_lt_one {p : Nat → Bool}
    {L : Nat} (h : count p L < L) :
    ∃ r : Nat, r < L ∧ p r = false := by
  induction L with
  | zero => omega
  | succ L ih =>
    unfold count at h
    cases hp : p L with
    | false => exact ⟨L, Nat.lt_succ_self L, hp⟩
    | true =>
      simp [hp] at h
      rcases ih h with ⟨r, hr, hpr⟩
      exact ⟨r, Nat.lt_succ_of_lt hr, hpr⟩

/-- Residual count: uncovered + covered = modulus. -/
theorem count_not_add (p : Nat → Bool) (L : Nat) :
    count (fun r => !p r) L + count p L = L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    unfold count
    cases hp : p L <;> simp <;> omega

/-- Covered density `a / b` pins the residual count:
`count (not p) L * b + a * L = b * L`. -/
theorem residual_density {p : Nat → Bool} {L a b : Nat}
    (h : DensEq p L a b) :
    count (fun r => !p r) L * b + a * L = b * L := by
  unfold DensEq at h
  have hsum := count_not_add p L
  have h1 : (count (fun r => !p r) L + count p L) * b = L * b := by
    rw [hsum]
  rw [Nat.add_mul, h] at h1
  have h2 : L * b = b * L := Nat.mul_comm L b
  omega

/-- Density-`1` catalogue assembly, Guarded family: if every
covered residue pays its parameters and the density is `1`,
the comparison holds for every parameter. -/
theorem q_guarded_of_density_one {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {p : Nat → Bool} {L : Nat}
    (hL : 0 < L) (hdens : DensEq p L 1 1)
    (hpay : ∀ u : Nat, p (u % L) = true →
      Paid (82 + 576 * u)) :
    ∀ u : Nat, Q P (82 + 576 * u) := by
  intro u
  apply q_of_paid hinv
  apply hpay
  exact (densEq_one_iff_all.mp hdens) (u % L)
    (Nat.mod_lt u hL)

/-- Density-`1` catalogue assembly, affine Unified-style row. -/
theorem q_affine_of_density_one {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {p : Nat → Bool}
    {L base step : Nat}
    (hL : 0 < L) (hdens : DensEq p L 1 1)
    (hpay : ∀ n : Nat, p (n % L) = true →
      Paid (base + step * n)) :
    ∀ n : Nat, Q P (base + step * n) := by
  intro n
  apply q_of_paid hinv
  apply hpay
  exact (densEq_one_iff_all.mp hdens) (n % L)
    (Nat.mod_lt n hL)

end CatalogueDensityBridge
