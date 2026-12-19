set_option maxRecDepth 10000
/- Transfer / subfamily-splitting bridge for shortcut-invariant
predicates.

Catalogue work on the Guarded family `B = 82 + 576 * u` and on
affine Unified-style rows `B = base + step * n` is routinely done
one subfamily at a time: a fixed residue class of the parameter,
the even and odd parameters separately, or a reparametrized row.
The earlier bridges assemble residue catalogues of a whole family
(MixedCatalogueBridge), refine classes (RefinementBridge), count
overlaps (OverlapBridge), and join two families at a common rank
(CommonRankBridge).  This file is the splitting interface,
standalone:

* `q_of_subfamilies` / `paid_of_subfamilies`: if the comparison
  (resp. a payment) holds on every subfamily `u = k * v + r`,
  `r < k`, it holds for every parameter; `q_iff_subfamilies` is
  the equivalence, so splitting neither creates nor destroys
  coverage.
* `q_guarded_of_subfamilies` / `q_affine_of_subfamilies`: the
  subfamilies of the Guarded family and of an affine row are
  themselves affine rows, `82 + 576 * r + (576 * k) * v` resp.
  `base + step * r + (step * k) * v`, so a catalogue proved row
  by row on the split rows assembles to the whole family.
  `q_guarded40_of_subfamilies` is the 40-way split and
  `q_guarded_even_odd` / `q_affine_even_odd` the parity split.
* `q_of_subfamily_catalogues`: each subfamily may itself be paid
  by a residue catalogue modulo `M` in its own parameter.
* `q_transfer_of_surj`: the comparison transfers along any
  surjective reparametrization of the parameter.
* `q_transfer_of_eventually` : a finite initial segment checked
  directly plus the shifted tail `u = v + N` assemble to the
  whole family.

Explicit `(hinv : ∀ n, P n ↔ P (T n))` binder per theorem, no
`variable (inv ...)`.  This is an assembly/interface lemma only:
it exhibits no payment for any concrete parameter or class,
pays no residue class, does not prove Guarded 40/40 or Unified
40/40, discharges neither callback, and does not prove Collatz. -/

namespace TransferBridge

/-- Shortcut Collatz step. -/
def T (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- `iter k n` is the k-fold shortcut iterate. -/
def iter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => T (iter k n)

/-- The comparison statement for a buyer index `B`. -/
def Q (P : Nat → Prop) (B : Nat) : Prop :=
  P B ↔ P (9 * B - 1)

/-- The three catalogue payment modes for one buyer `B`:
arrival (both arms reach 1), merged (arms meet at equal clock),
helper (some `H` whose orbit meets both arms), as in
MixedCatalogueBridge. -/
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

/-- Every parameter lies in exactly one subfamily
`u = k * v + r` with `r < k` (for `k > 0`). -/
theorem exists_subfamily {k u : Nat} (hk : 0 < k) :
    ∃ r v : Nat, r < k ∧ u = k * v + r :=
  ⟨u % k, u / k, Nat.mod_lt u hk, by
    have h := Nat.div_add_mod u k
    omega⟩

/-- Splitting assembly for the comparison: the comparison on
every subfamily `u = k * v + r`, `r < k`, gives it for every
parameter. -/
theorem q_of_subfamilies {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {f : Nat → Nat} {k : Nat}
    (hk : 0 < k)
    (h : ∀ r : Nat, r < k → ∀ v : Nat, Q P (f (k * v + r))) :
    ∀ u : Nat, Q P (f u) := by
  intro u
  obtain ⟨r, v, hr, hu⟩ := exists_subfamily (k := k) (u := u) hk
  rw [hu]
  exact h r hr v

/-- Splitting assembly for payments: a payment on every
subfamily gives a payment (hence the comparison) for every
parameter. -/
theorem paid_of_subfamilies {f : Nat → Nat} {k : Nat}
    (hk : 0 < k)
    (h : ∀ r : Nat, r < k → ∀ v : Nat, Paid (f (k * v + r))) :
    ∀ u : Nat, Paid (f u) := by
  intro u
  obtain ⟨r, v, hr, hu⟩ := exists_subfamily (k := k) (u := u) hk
  rw [hu]
  exact h r hr v

/-- Splitting is an equivalence: the comparison for every
parameter iff it holds on every subfamily.  Splitting neither
creates nor destroys coverage. -/
theorem q_iff_subfamilies {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {f : Nat → Nat} {k : Nat}
    (hk : 0 < k) :
    (∀ u : Nat, Q P (f u)) ↔
      ∀ r : Nat, r < k → ∀ v : Nat, Q P (f (k * v + r)) :=
  ⟨fun h r _ v => h (k * v + r),
   fun h => q_of_subfamilies hinv hk h⟩

/-- Guarded subfamilies are affine rows: splitting the Guarded
parameter `u = k * v + r` gives the row
`B = (82 + 576 * r) + (576 * k) * v`.  The comparison on each
split row assembles to the whole Guarded family. -/
theorem q_guarded_of_subfamilies {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {k : Nat} (hk : 0 < k)
    (h : ∀ r : Nat, r < k → ∀ v : Nat,
      Q P ((82 + 576 * r) + (576 * k) * v)) :
    ∀ u : Nat, Q P (82 + 576 * u) := by
  apply q_of_subfamilies hinv hk
  intro r hr v
  have heq : 82 + 576 * (k * v + r)
      = (82 + 576 * r) + (576 * k) * v := by
    rw [Nat.mul_add, ← Nat.mul_assoc]; omega
  rw [heq]
  exact h r hr v

/-- The 40-way Guarded split: the comparison on the 40 split
rows `B = (82 + 576 * r) + 23040 * v`, `r < 40`, assembles to
the whole Guarded family.  (Paying those rows is exactly the
remaining work.) -/
theorem q_guarded40_of_subfamilies {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    (h : ∀ r : Nat, r < 40 → ∀ v : Nat,
      Q P ((82 + 576 * r) + 23040 * v)) :
    ∀ u : Nat, Q P (82 + 576 * u) :=
  q_guarded_of_subfamilies hinv (by omega) h

/-- Guarded parity split: even parameters `u = 2 * v` and odd
parameters `u = 2 * v + 1` assemble to the whole family. -/
theorem q_guarded_even_odd {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    (heven : ∀ v : Nat, Q P (82 + 1152 * v))
    (hodd : ∀ v : Nat, Q P (658 + 1152 * v)) :
    ∀ u : Nat, Q P (82 + 576 * u) := by
  apply q_guarded_of_subfamilies hinv (k := 2) (by omega)
  intro r hr v
  rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
  · simpa using heven v
  · simpa using hodd v

/-- Affine-row subfamilies are affine rows: splitting
`n = k * v + r` in `B = base + step * n` gives
`B = (base + step * r) + (step * k) * v`. -/
theorem q_affine_of_subfamilies {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {base step k : Nat}
    (hk : 0 < k)
    (h : ∀ r : Nat, r < k → ∀ v : Nat,
      Q P ((base + step * r) + (step * k) * v)) :
    ∀ n : Nat, Q P (base + step * n) := by
  apply q_of_subfamilies hinv hk
  intro r hr v
  have heq : base + step * (k * v + r)
      = (base + step * r) + (step * k) * v := by
    rw [Nat.mul_add, ← Nat.mul_assoc]; omega
  rw [heq]
  exact h r hr v

/-- Affine-row parity split. -/
theorem q_affine_even_odd {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {base step : Nat}
    (heven : ∀ v : Nat, Q P (base + (2 * step) * v))
    (hodd : ∀ v : Nat, Q P ((base + step) + (2 * step) * v)) :
    ∀ n : Nat, Q P (base + step * n) := by
  apply q_affine_of_subfamilies hinv (k := 2) (by omega)
  intro r hr v
  rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
  · have heq : (base + step * 0) + (step * 2) * v
        = base + (2 * step) * v := by
      rw [Nat.mul_comm step 2]; omega
    rw [heq]
    exact heven v
  · have heq : (base + step * 1) + (step * 2) * v
        = (base + step) + (2 * step) * v := by
      rw [Nat.mul_comm step 2]; omega
    rw [heq]
    exact hodd v

/-- Each subfamily paid by its own residue catalogue: subfamily
`r < k` is paid class by class modulo `M` in its own parameter
`v`; together the `k * M` classes assemble to the comparison
for every parameter. -/
theorem q_of_subfamily_catalogues {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {f : Nat → Nat} {k M : Nat}
    (hk : 0 < k) (hM : 0 < M)
    (h : ∀ r : Nat, r < k → ∀ s : Nat, s < M →
      ∀ v : Nat, v % M = s → Paid (f (k * v + r))) :
    ∀ u : Nat, Q P (f u) := by
  apply q_of_subfamilies hinv hk
  intro r hr v
  exact q_of_paid hinv (h r hr (v % M) (Nat.mod_lt v hM) v rfl)

/-- Guarded form: the `k` split rows each paid by a residue
catalogue modulo `M` in the split parameter assemble to the
whole Guarded family. -/
theorem q_guarded_of_subfamily_catalogues {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {k M : Nat}
    (hk : 0 < k) (hM : 0 < M)
    (h : ∀ r : Nat, r < k → ∀ s : Nat, s < M →
      ∀ v : Nat, v % M = s →
        Paid ((82 + 576 * r) + (576 * k) * v)) :
    ∀ u : Nat, Q P (82 + 576 * u) := by
  apply q_guarded_of_subfamilies hinv hk
  intro r hr v
  exact q_of_paid hinv (h r hr (v % M) (Nat.mod_lt v hM) v rfl)

/-- Transfer along a surjective reparametrization: if every
parameter is `φ v` for some `v`, the comparison on the
reparametrized family gives it on the original family. -/
theorem q_transfer_of_surj {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {f φ : Nat → Nat}
    (hφ : ∀ u : Nat, ∃ v : Nat, φ v = u)
    (h : ∀ v : Nat, Q P (f (φ v))) :
    ∀ u : Nat, Q P (f u) := by
  intro u
  obtain ⟨v, hv⟩ := hφ u
  rw [← hv]
  exact h v

/-- Shift transfer: a finite initial segment `u < N` checked
directly plus the shifted tail `u = v + N` assemble to the
whole family. -/
theorem q_transfer_of_eventually {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {f : Nat → Nat} {N : Nat}
    (hinit : ∀ u : Nat, u < N → Q P (f u))
    (htail : ∀ v : Nat, Q P (f (v + N))) :
    ∀ u : Nat, Q P (f u) := by
  intro u
  by_cases hu : u < N
  · exact hinit u hu
  · have heq : u = (u - N) + N := by omega
    rw [heq]
    exact htail (u - N)

/-- Guarded shift transfer. -/
theorem q_guarded_of_eventually {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) {N : Nat}
    (hinit : ∀ u : Nat, u < N → Q P (82 + 576 * u))
    (htail : ∀ v : Nat, Q P ((82 + 576 * N) + 576 * v)) :
    ∀ u : Nat, Q P (82 + 576 * u) := by
  apply q_transfer_of_eventually hinv hinit
  intro v
  have heq : 82 + 576 * (v + N) = (82 + 576 * N) + 576 * v := by
    rw [Nat.mul_add]; omega
  rw [heq]
  exact htail v

end TransferBridge
