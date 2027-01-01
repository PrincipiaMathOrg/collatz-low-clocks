set_option maxRecDepth 10000
/- Fractional packing / covering catalogue bridge for
shortcut-invariant predicates.

GreedyBridge (n-314d5e0df8) packs catalogues with multiplicity
at most one, MatchingBridge (n-814eec8f0f) assigns distinct
representatives, WeightedCatalogueBridge weights residues, and
BonferroniBridge (n-43f6242ce3) / LayerCakeBridge
(n-723a7855bc) double-count multiplicity.  This file is the
integer-weight fractional interface: catalogues themselves carry
nonnegative integer weights `a`, and the load at a residue is
the total weight of catalogues covering it.

* Double counting (`wMass_eq_loadSum`): weighted catalogue mass
  `sum a_i * count p_i M` equals total load
  `sum_{r<M} load r` exactly.
* Fractional packing (`packing_bound`): if every catalogue
  covers at least `k` classes below `M` and every load is at
  most `D`, then `k * (total weight) <= D * M`.  Guarded-40
  form included.  Overlap is allowed, but it is charged
  against the load budget `D` at every class.
* Fractional covering (`covering_bound`, the dual): if every
  catalogue covers at most `k` classes below `M` and every load
  is at least `1`, then `M <= k * (total weight)`.  Small
  catalogues need large total weight to cover everything.
* Both bounds are sharp (three full catalogues attain packing
  equality at `M = 40`; three copies of a 2-class catalogue
  covering disjoint pairs attain covering equality at `M = 6`
  with `k = 2`), and the load hypothesis is essential: three
  copies of `{0}` at `M = 2` violate the `D = 1` packing bound
  exactly because the load at `0` is `3`.
* Payment assembly `q_of_fractional_cover`: load at least `1`
  at every class below `M` (so some catalogue covers each
  class) plus those covered classes paid pays every parameter,
  with Guarded (`82 + 576 * u`, including the 40-class form)
  and affine Unified-style row forms, plus gap localization.
  Exhibiting concrete weighted catalogues and paying their
  classes remains the work; a packing bound alone proves no
  fullness and pays nothing.

`Paid B` is the mixed-mode payment disjunction of
MixedCatalogueBridge (arrival / equal-clock merged / helper),
and `hinv` is an explicit binder on every theorem that needs
it (no `variable (inv ...)`).

This is an assembly/interface lemma only.  It exhibits no
catalogue for a concrete Guarded/Unified family, pays no
residue class, does not prove Guarded 40/40 or Unified 40/40,
discharges neither callback, and does not prove Collatz. -/


namespace FractionalPackingBridge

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

/-- A weighted catalogue list: pairs of a nonnegative integer
weight and a Boolean catalogue. -/
abbrev WCat := List (Nat × (Nat → Bool))

/-- Load at `r`: total weight of catalogues covering `r`. -/
def wLoad : WCat → Nat → Nat
  | [], _ => 0
  | (a, p) :: ws, r => (if p r then a else 0) + wLoad ws r

/-- Total weight of the list. -/
def wTotal : WCat → Nat
  | [] => 0
  | (a, _) :: ws => a + wTotal ws

/-- Weighted mass below `M`: `sum a_i * count p_i M`. -/
def wMass : WCat → Nat → Nat
  | [], _ => 0
  | (a, p) :: ws, M => a * count p M + wMass ws M

/-- Total load below `M`: `sum_{r<M} wLoad ws r`. -/
def loadSum (ws : WCat) : Nat → Nat
  | 0 => 0
  | M + 1 => loadSum ws M + wLoad ws M

/-- Multiplicity: number of catalogues in `cs` covering `r`. -/
def mult : List (Nat → Bool) → Nat → Nat
  | [], _ => 0
  | p :: cs, r => (if p r then 1 else 0) + mult cs r

/-- Covered by at least one catalogue in `cs`. -/
def anyCat (cs : List (Nat → Bool)) (r : Nat) : Bool :=
  decide (0 < mult cs r)

/-- The underlying unweighted catalogue list. -/
def cats (ws : WCat) : List (Nat → Bool) := ws.map Prod.snd

theorem count_le (p : Nat → Bool) (M : Nat) : count p M ≤ M := by
  induction M with
  | zero => exact Nat.zero_le 0
  | succ n ih =>
    show count p n + (if p n then 1 else 0) ≤ n + 1
    split <;> omega

theorem count_const_true (M : Nat) :
    count (fun _ => true) M = M := by
  induction M with
  | zero => rfl
  | succ n ih =>
    show count (fun _ => true) n + (if true then 1 else 0) = n + 1
    rw [ih]; rfl

/-- One step of double counting: extending `M` by one residue
adds exactly that residue's load to the weighted mass. -/
theorem wMass_succ (ws : WCat) (M : Nat) :
    wMass ws (M + 1) = wMass ws M + wLoad ws M := by
  induction ws with
  | nil => rfl
  | cons hd ws ih =>
    obtain ⟨a, p⟩ := hd
    show a * count p (M + 1) + wMass ws (M + 1) =
      (a * count p M + wMass ws M) +
        ((if p M then a else 0) + wLoad ws M)
    rw [ih]
    show a * (count p M + (if p M then 1 else 0)) + _ = _
    rw [Nat.left_distrib]
    cases hp : p M <;> simp <;> omega

/-- Double counting: weighted mass equals total load. -/
theorem wMass_eq_loadSum (ws : WCat) (M : Nat) :
    wMass ws M = loadSum ws M := by
  induction M with
  | zero =>
    induction ws with
    | nil => rfl
    | cons hd ws ih =>
      obtain ⟨a, p⟩ := hd
      show a * count p 0 + wMass ws 0 = 0
      rw [ih]
      rfl
  | succ n ih =>
    show wMass ws (n + 1) = loadSum ws n + wLoad ws n
    rw [wMass_succ, ih]

/-- Bounded loads bound the total load. -/
theorem loadSum_le {ws : WCat} {D : Nat} :
    ∀ {M : Nat}, (∀ r : Nat, r < M → wLoad ws r ≤ D) →
      loadSum ws M ≤ D * M := by
  intro M
  induction M with
  | zero => intro _; exact Nat.zero_le _
  | succ n ih =>
    intro h
    show loadSum ws n + wLoad ws n ≤ D * (n + 1)
    have h1 := ih (fun r hr => h r (by omega))
    have h2 := h n (by omega)
    rw [Nat.mul_succ]
    omega

/-- Loads at least one give total load at least `M`. -/
theorem le_loadSum {ws : WCat} :
    ∀ {M : Nat}, (∀ r : Nat, r < M → 1 ≤ wLoad ws r) →
      M ≤ loadSum ws M := by
  intro M
  induction M with
  | zero => intro _; exact Nat.zero_le _
  | succ n ih =>
    intro h
    show n + 1 ≤ loadSum ws n + wLoad ws n
    have h1 := ih (fun r hr => h r (by omega))
    have h2 := h n (by omega)
    omega

/-- Large catalogues give large weighted mass. -/
theorem mul_wTotal_le_wMass {k M : Nat} :
    ∀ (ws : WCat),
      (∀ a : Nat, ∀ p : Nat → Bool, (a, p) ∈ ws → k ≤ count p M) →
      k * wTotal ws ≤ wMass ws M := by
  intro ws
  induction ws with
  | nil => intro _; exact Nat.zero_le _
  | cons hd ws ih =>
    obtain ⟨a, p⟩ := hd
    intro h
    show k * (a + wTotal ws) ≤ a * count p M + wMass ws M
    have h1 : k * a ≤ a * count p M := by
      rw [Nat.mul_comm k a]
      exact Nat.mul_le_mul_left a
        (h a p (List.Mem.head ws))
    have h2 := ih (fun a' p' hm =>
      h a' p' (List.Mem.tail (a, p) hm))
    rw [Nat.left_distrib]
    omega

/-- Small catalogues give small weighted mass. -/
theorem wMass_le_mul_wTotal {k M : Nat} :
    ∀ (ws : WCat),
      (∀ a : Nat, ∀ p : Nat → Bool, (a, p) ∈ ws → count p M ≤ k) →
      wMass ws M ≤ k * wTotal ws := by
  intro ws
  induction ws with
  | nil => intro _; exact Nat.zero_le _
  | cons hd ws ih =>
    obtain ⟨a, p⟩ := hd
    intro h
    show a * count p M + wMass ws M ≤ k * (a + wTotal ws)
    have h1 : a * count p M ≤ k * a := by
      rw [Nat.mul_comm k a]
      exact Nat.mul_le_mul_left a
        (h a p (List.Mem.head ws))
    have h2 := ih (fun a' p' hm =>
      h a' p' (List.Mem.tail (a, p) hm))
    rw [Nat.left_distrib]
    omega

/-- Fractional packing bound: catalogues covering at least `k`
classes each, loads at most `D`, give `k * total <= D * M`.
Overlap is charged against the load budget. -/
theorem packing_bound {k D M : Nat} {ws : WCat}
    (hcount : ∀ a : Nat, ∀ p : Nat → Bool, (a, p) ∈ ws →
      k ≤ count p M)
    (hload : ∀ r : Nat, r < M → wLoad ws r ≤ D) :
    k * wTotal ws ≤ D * M := by
  have h1 := mul_wTotal_le_wMass ws hcount
  rw [wMass_eq_loadSum] at h1
  exact Nat.le_trans h1 (loadSum_le hload)

/-- Guarded-40 packing bound. -/
theorem packing_bound_guarded40 {k D : Nat} {ws : WCat}
    (hcount : ∀ a : Nat, ∀ p : Nat → Bool, (a, p) ∈ ws →
      k ≤ count p 40)
    (hload : ∀ r : Nat, r < 40 → wLoad ws r ≤ D) :
    k * wTotal ws ≤ D * 40 :=
  packing_bound hcount hload

/-- Fractional covering bound (dual): catalogues covering at
most `k` classes each, loads at least `1`, give
`M <= k * total`. -/
theorem covering_bound {k M : Nat} {ws : WCat}
    (hcount : ∀ a : Nat, ∀ p : Nat → Bool, (a, p) ∈ ws →
      count p M ≤ k)
    (hload : ∀ r : Nat, r < M → 1 ≤ wLoad ws r) :
    M ≤ k * wTotal ws := by
  have h1 := le_loadSum hload
  rw [← wMass_eq_loadSum] at h1
  exact Nat.le_trans h1 (wMass_le_mul_wTotal ws hcount)

/-- Guarded-40 covering bound. -/
theorem covering_bound_guarded40 {k : Nat} {ws : WCat}
    (hcount : ∀ a : Nat, ∀ p : Nat → Bool, (a, p) ∈ ws →
      count p 40 ≤ k)
    (hload : ∀ r : Nat, r < 40 → 1 ≤ wLoad ws r) :
    40 ≤ k * wTotal ws :=
  covering_bound hcount hload

/-- Packing sharpness: three full catalogues of weight `1` at
`M = 40` attain `k * total = D * M` with `k = 40`, `D = 3`. -/
theorem packing_sharp :
    40 * wTotal [(1, fun _ => true), (1, fun _ => true),
        (1, fun _ => true)] = 3 * 40 ∧
      ∀ r : Nat, r < 40 →
        wLoad [(1, fun _ => true), (1, fun _ => true),
          (1, fun _ => true)] r = 3 := by
  constructor
  · decide
  · intro r _
    rfl

/-- Covering sharpness: three disjoint 2-class catalogues of
weight `1` at `M = 6` attain `M = k * total` with `k = 2`,
loads exactly `1`. -/
theorem covering_sharp :
    6 = 2 * wTotal [(1, fun r => decide (r = 0 ∨ r = 1)),
        (1, fun r => decide (r = 2 ∨ r = 3)),
        (1, fun r => decide (r = 4 ∨ r = 5))] ∧
      ∀ r : Nat, r < 6 →
        wLoad [(1, fun r => decide (r = 0 ∨ r = 1)),
          (1, fun r => decide (r = 2 ∨ r = 3)),
          (1, fun r => decide (r = 4 ∨ r = 5))] r = 1 := by
  constructor
  · decide
  · intro r hr
    have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
    rcases this with h|h|h|h|h|h <;> subst h <;> decide

/-- The load hypothesis is essential: three copies of `{0}` at
`M = 2` each cover `k = 1` class, but `k * total = 3 > 1 * 2`;
the load at `0` is `3`, not at most `D = 1`. -/
theorem load_hypothesis_essential :
    ¬ (1 * wTotal [(1, fun r => decide (r = 0)),
        (1, fun r => decide (r = 0)),
        (1, fun r => decide (r = 0))] ≤ 1 * 2) ∧
      wLoad [(1, fun r => decide (r = 0)),
        (1, fun r => decide (r = 0)),
        (1, fun r => decide (r = 0))] 0 = 3 := by
  decide

/-- Positive load means some underlying catalogue covers `r`. -/
theorem anyCat_of_load_pos :
    ∀ (ws : WCat) (r : Nat), 0 < wLoad ws r →
      anyCat (cats ws) r = true := by
  intro ws
  induction ws with
  | nil => intro r h; exact absurd h (Nat.not_lt_zero _)
  | cons hd ws ih =>
    obtain ⟨a, p⟩ := hd
    intro r h
    show anyCat (p :: cats ws) r = true
    unfold anyCat at *
    show decide (0 < (if p r then 1 else 0) + mult (cats ws) r) =
      true
    by_cases hp : p r = true
    · rw [hp]
      simp
      omega
    · have hpf : p r = false := by
        cases hpr : p r with
        | false => rfl
        | true => exact absurd hpr hp
      have hpos : 0 < wLoad ws r := by
        have := h
        have this2 : 0 < (if p r then a else 0) + wLoad ws r := this
        rw [hpf] at this2
        simpa using this2
      have ih' := ih r hpos
      rw [hpf]
      simp only [Bool.false_eq_true, ite_false, Nat.zero_add]
      exact ih'

/-- Payment assembly: load at least `1` at every class below
`M` and covered classes paid pays every parameter. -/
theorem q_of_fractional_cover {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {f : Nat → Nat} {ws : WCat} {M : Nat} (hM : 0 < M)
    (hload : ∀ r : Nat, r < M → 1 ≤ wLoad ws r)
    (hp : ∀ r : Nat, r < M → anyCat (cats ws) r = true →
      ClassPaid f r M) :
    ∀ v : Nat, Q P (f v) := by
  intro v
  have hr : v % M < M := Nat.mod_lt v hM
  exact q_of_paid hinv
    (hp (v % M) hr
      (anyCat_of_load_pos ws (v % M) (hload (v % M) hr)) v rfl)

/-- Guarded form: family `82 + 576 * v`. -/
theorem q_guarded_of_fractional_cover {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {ws : WCat} {M : Nat} (hM : 0 < M)
    (hload : ∀ r : Nat, r < M → 1 ≤ wLoad ws r)
    (hp : ∀ r : Nat, r < M → anyCat (cats ws) r = true →
      ClassPaid (fun v => 82 + 576 * v) r M) :
    ∀ v : Nat, Q P (82 + 576 * v) :=
  q_of_fractional_cover hinv hM hload hp

/-- Guarded-40 form. -/
theorem q_guarded40_of_fractional_cover {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {ws : WCat}
    (hload : ∀ r : Nat, r < 40 → 1 ≤ wLoad ws r)
    (hp : ∀ r : Nat, r < 40 → anyCat (cats ws) r = true →
      ClassPaid (fun v => 82 + 576 * v) r 40) :
    ∀ v : Nat, Q P (82 + 576 * v) :=
  q_of_fractional_cover hinv (by decide) hload hp

/-- Affine Unified-style row form: family `a + b * v`. -/
theorem q_affine_of_fractional_cover {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {a b : Nat} {ws : WCat} {M : Nat} (hM : 0 < M)
    (hload : ∀ r : Nat, r < M → 1 ≤ wLoad ws r)
    (hp : ∀ r : Nat, r < M → anyCat (cats ws) r = true →
      ClassPaid (fun v => a + b * v) r M) :
    ∀ v : Nat, Q P (a + b * v) :=
  q_of_fractional_cover hinv hM hload hp

/-- Gap localization: with all weights positive, a class with
load `0` is covered by no catalogue, so fractional covering
cannot pay it.  (Positivity is essential: a zero-weight
catalogue can cover a class while contributing no load.) -/
theorem anyCat_false_of_load_zero_pos :
    ∀ (ws : WCat) (r : Nat),
      (∀ a : Nat, ∀ p : Nat → Bool, (a, p) ∈ ws → 0 < a) →
      wLoad ws r = 0 → anyCat (cats ws) r = false := by
  intro ws
  induction ws with
  | nil => intro r _ _; rfl
  | cons hd ws ih =>
    obtain ⟨a, p⟩ := hd
    intro r hpos hload
    have hpf : p r = false := by
      cases hpr : p r with
      | false => rfl
      | true =>
        exfalso
        have ha : 0 < a := hpos a p (List.Mem.head ws)
        have := hload
        have this2 : (if p r then a else 0) + wLoad ws r = 0 := this
        rw [hpr] at this2
        simp at this2
        omega
    have htail : wLoad ws r = 0 := by
      have := hload
      have this2 : (if p r then a else 0) + wLoad ws r = 0 := this
      rw [hpf] at this2
      simpa using this2
    have ih' := ih r
      (fun a' p' hm => hpos a' p' (List.Mem.tail (a, p) hm)) htail
    show decide (0 < (if p r then 1 else 0) +
      mult (cats ws) r) = false
    rw [hpf]
    simp only [Bool.false_eq_true, ite_false, Nat.zero_add]
    exact ih'

theorem exists_uncovered_of_load_zero_pos {ws : WCat} {M : Nat}
    (hpos : ∀ a : Nat, ∀ p : Nat → Bool, (a, p) ∈ ws → 0 < a)
    (h : ∃ r : Nat, r < M ∧ wLoad ws r = 0) :
    ∃ r : Nat, r < M ∧ anyCat (cats ws) r = false := by
  rcases h with ⟨r, hr, hload⟩
  exact ⟨r, hr, anyCat_false_of_load_zero_pos ws r hpos hload⟩

/-- Zero-weight catalogues are invisible to load: covering a
class with weight `0` leaves its load at `0`. -/
theorem zero_weight_invisible :
    wLoad [(0, fun _ => true)] 0 = 0 ∧
      anyCat (cats [(0, fun _ => true)]) 0 = true := by
  decide

end FractionalPackingBridge
