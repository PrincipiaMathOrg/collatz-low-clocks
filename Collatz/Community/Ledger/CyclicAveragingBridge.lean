set_option maxRecDepth 10000
/- Cyclic-averaging (shift-overlap) catalogue bridge for
shortcut-invariant predicates.

ShiftBridge (n-48525528f7) shows one cyclic shift preserves a
catalogue count exactly; OverlapBridge / BonferroniBridge
(n-43f6242ce3) / LayerCakeBridge (n-723a7855bc) double-count
multiplicity for a fixed family; FractionalPackingBridge
(n-0f035b38db) charges overlap against a load budget.  This
file averages over *all* cyclic shifts instead: for catalogues
`p q` below `M`, the overlap of `p` with the `s`-shift of `q`
is `overlap p q M s`, and

* `sum_overlap_eq`: the overlaps summed over all `M` shifts
  equal `count p M * count q M` exactly (double counting the
  pairs `(s, r)`; each covered `r` meets every residue of `q`
  exactly once as `s` varies).
* Hence some shift has small overlap
  (`exists_shift_overlap_le`: `M * overlap <= count p * count q`)
  and some (possibly different) shift has large overlap
  (`exists_shift_overlap_ge`), with Guarded-40 forms.  Via
  `count_union_add_overlap`, the small-overlap shift has a
  large union: `M * (count p + count q) <=
  count p * count q + M * count (union at that shift)`.
* Shifting manufactures no coverage: if
  `count p M + count q M < M` then *every* shift union is short
  and leaves a concrete uncovered residue
  (`exists_uncovered_shift_of_counts_lt`).
* Averaging is essential: for the singleton catalogues at
  `M = 40` the unshifted overlap is `1`, so
  `40 * overlap = 40 > 1 = count p * count q`; the bound holds
  only for some shift, not every shift
  (`singleton_overlap_zero_shift`).  Full catalogues attain
  equality at every shift (`overlap_full`).

Payment assembly `q_of_shift_union_paid`: a shift whose union
with `p` is full below `M`, with `p`-covered and
shifted-`q`-covered classes paid, pays every parameter, with
Guarded (`82 + 576 * u`, including the 40-class form) and
affine Unified-style row forms.  Exhibiting concrete
catalogues, a full shift union, and its class payments remains
the work; averaging alone pays nothing.

`Paid B` is the mixed-mode payment disjunction of
MixedCatalogueBridge (arrival / equal-clock merged / helper),
and `hinv` is an explicit binder on every theorem that needs
it (no `variable (inv ...)`).

This is an assembly/interface lemma only.  It exhibits no
catalogue for a concrete Guarded/Unified family, pays no
residue class, does not prove Guarded 40/40 or Unified 40/40,
discharges neither callback, and does not prove Collatz. -/


namespace CyclicAveragingBridge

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

/-- `count p L` is the number of residues `r < L` with `p r`. -/
def count (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | L + 1 => count p L + (if p L then 1 else 0)

/-- `sumTo f L` is `f 0 + ... + f (L - 1)`. -/
def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | L + 1 => sumTo f L + f L

theorem sumTo_congr {f g : Nat → Nat} {L : Nat}
    (h : ∀ r : Nat, r < L → f r = g r) :
    sumTo f L = sumTo g L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    show sumTo f L + f L = sumTo g L + g L
    rw [ih (fun r hr => h r (by omega)), h L (by omega)]

theorem sumTo_add (f g : Nat → Nat) : ∀ L : Nat,
    sumTo (fun r => f r + g r) L = sumTo f L + sumTo g L := by
  intro L
  induction L with
  | zero => rfl
  | succ L ih =>
    show sumTo (fun r => f r + g r) L + (f L + g L) =
      (sumTo f L + f L) + (sumTo g L + g L)
    rw [ih]; omega

theorem sumTo_zero : ∀ L : Nat, sumTo (fun _ => 0) L = 0 := by
  intro L
  induction L with
  | zero => rfl
  | succ L ih => show sumTo (fun _ => 0) L + 0 = 0; rw [ih]

theorem sumTo_const_mul (c : Nat) (f : Nat → Nat) : ∀ L : Nat,
    sumTo (fun r => c * f r) L = c * sumTo f L := by
  intro L
  induction L with
  | zero => simp [sumTo]
  | succ L ih =>
    show sumTo (fun r => c * f r) L + c * f L =
      c * (sumTo f L + f L)
    rw [ih, Nat.mul_add]

theorem sumTo_le_const {f : Nat → Nat} {c : Nat} :
    ∀ L : Nat, (∀ r : Nat, r < L → f r ≤ c) →
      sumTo f L ≤ L * c := by
  intro L
  induction L with
  | zero => intro _; exact Nat.zero_le _
  | succ L ih =>
    intro h
    show sumTo f L + f L ≤ (L + 1) * c
    have h1 := ih (fun r hr => h r (by omega))
    have h2 := h L (by omega)
    rw [Nat.succ_mul]; omega

theorem const_le_sumTo {f : Nat → Nat} {c : Nat} :
    ∀ L : Nat, (∀ r : Nat, r < L → c ≤ f r) →
      L * c ≤ sumTo f L := by
  intro L
  induction L with
  | zero => intro _; simp [sumTo]
  | succ L ih =>
    intro h
    show (L + 1) * c ≤ sumTo f L + f L
    have h1 := ih (fun r hr => h r (by omega))
    have h2 := h L (by omega)
    rw [Nat.succ_mul]; omega

theorem sumTo_lt_const {f : Nat → Nat} {c : Nat} :
    ∀ L : Nat, 0 < L → (∀ r : Nat, r < L → f r < c) →
      sumTo f L < L * c := by
  intro L
  induction L with
  | zero => intro hL; omega
  | succ L ih =>
    intro _ h
    show sumTo f L + f L < (L + 1) * c
    rw [Nat.succ_mul]
    cases L with
    | zero =>
      show sumTo f 0 + f 0 < 0 * c + c
      have h2 := h 0 (by omega)
      simp [sumTo]; omega
    | succ L =>
      have h1 := ih (by omega) (fun r hr => h r (by omega))
      have h2 := h (L + 1) (by omega)
      omega

/-- Double sums commute. -/
theorem sumTo_swap (F : Nat → Nat → Nat) : ∀ a b : Nat,
    sumTo (fun s => sumTo (F s) b) a =
      sumTo (fun r => sumTo (fun s => F s r) a) b := by
  intro a
  induction a with
  | zero =>
    intro b
    show (0 : Nat) = sumTo (fun r => sumTo (fun s => F s r) 0) b
    have hfun : (fun r => sumTo (fun s => F s r) 0) =
        (fun _ => 0) := rfl
    rw [hfun, sumTo_zero]
  | succ a ih =>
    intro b
    show sumTo (fun s => sumTo (F s) b) a + sumTo (F a) b =
      sumTo (fun r => sumTo (fun s => F s r) (a + 1)) b
    rw [ih b]
    have hcong :
        sumTo (fun r => sumTo (fun s => F s r) (a + 1)) b =
          sumTo (fun r => sumTo (fun s => F s r) a + F a r) b :=
      sumTo_congr (fun r _ => rfl)
    rw [hcong, sumTo_add]

/-- Count is the sum of indicators. -/
theorem count_eq_sumTo (p : Nat → Bool) : ∀ L : Nat,
    count p L = sumTo (fun r => if p r then 1 else 0) L := by
  intro L
  induction L with
  | zero => rfl
  | succ L ih =>
    show count p L + (if p L then 1 else 0) =
      sumTo (fun r => if p r then 1 else 0) L +
        (if p L then 1 else 0)
    rw [ih]

theorem count_congr {p q : Nat → Bool} {L : Nat}
    (h : ∀ r : Nat, r < L → p r = q r) :
    count p L = count q L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    show count p L + (if p L then 1 else 0) =
      count q L + (if q L then 1 else 0)
    rw [ih (fun r hr => h r (by omega)), h L (by omega)]

theorem count_le (p : Nat → Bool) (L : Nat) : count p L ≤ L := by
  induction L with
  | zero => exact Nat.zero_le _
  | succ L ih =>
    show count p L + (if p L then 1 else 0) ≤ L + 1
    split <;> omega

theorem count_eq_of_all {p : Nat → Bool} {L : Nat}
    (h : ∀ r : Nat, r < L → p r = true) : count p L = L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    show count p L + (if p L then 1 else 0) = L + 1
    rw [ih (fun r hr => h r (by omega)), h L (by omega)]
    simp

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

/-- The successor shift of a catalogue mod `M`
(as in ShiftBridge n-48525528f7). -/
def shiftCat (p : Nat → Bool) (M : Nat) : Nat → Bool :=
  fun r => p ((r + 1) % M)

/-- The `s`-fold cyclic shift of a catalogue mod `M`. -/
def shiftBy (M : Nat) : Nat → (Nat → Bool) → (Nat → Bool)
  | 0, p => p
  | s + 1, p => shiftCat (shiftBy M s p) M

theorem mod_add_mod (a b M : Nat) :
    (a % M + b) % M = (a + b) % M := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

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

/-- Overlap of `p` with the `s`-shift of `q` below `M`. -/
def overlap (p q : Nat → Bool) (M s : Nat) : Nat :=
  count (fun r => p r && q ((r + s) % M)) M

/-- Union of `p` with the `s`-shift of `q`, as a catalogue. -/
def unionShift (p q : Nat → Bool) (M s : Nat) : Nat → Bool :=
  fun r => p r || q ((r + s) % M)

/-- For fixed covered `r`, as `s` ranges over all shifts the
indicator of `q ((r + s) % M)` sums to `count q M`. -/
theorem sumTo_shift_indicator {q : Nat → Bool} {M : Nat}
    (hM : 0 < M) (r : Nat) :
    sumTo (fun s => if q ((r + s) % M) then 1 else 0) M =
      count q M := by
  have hcong :
      sumTo (fun s => if q ((r + s) % M) then 1 else 0) M =
        sumTo (fun s => if shiftBy M r q s then 1 else 0) M := by
    apply sumTo_congr
    intro s hs
    rw [shiftBy_apply hM r q s hs,
      show s + r = r + s by omega]
  rw [hcong, ← count_eq_sumTo, count_shiftBy]

/-- The inner sum over shifts at a fixed residue. -/
theorem sumTo_overlap_inner {p q : Nat → Bool} {M : Nat}
    (hM : 0 < M) (r : Nat) :
    sumTo (fun s =>
        if p r && q ((r + s) % M) then 1 else 0) M =
      if p r then count q M else 0 := by
  by_cases hp : p r = true
  · rw [if_pos hp]
    have hcong :
        sumTo (fun s =>
            if p r && q ((r + s) % M) then 1 else 0) M =
          sumTo (fun s => if q ((r + s) % M) then 1 else 0) M := by
      apply sumTo_congr
      intro s _
      rw [hp]
      simp
    rw [hcong, sumTo_shift_indicator hM r]
  · have hpf : p r = false := by
      cases h : p r with
      | false => rfl
      | true => exact absurd h hp
    rw [if_neg hp]
    calc sumTo (fun s =>
            if p r && q ((r + s) % M) then 1 else 0) M
        = sumTo (fun _ => 0) M := by
          apply sumTo_congr
          intro s _
          rw [hpf]
          simp
      _ = 0 := sumTo_zero M

theorem sumTo_indicator_mul (p : Nat → Bool) (c : Nat) :
    ∀ L : Nat,
      sumTo (fun r => if p r then c else 0) L = count p L * c := by
  intro L
  induction L with
  | zero => simp [sumTo, count]
  | succ L ih =>
    show sumTo (fun r => if p r then c else 0) L +
        (if p L then c else 0) =
      (count p L + (if p L then 1 else 0)) * c
    rw [ih, Nat.add_mul]
    cases hp : p L with
    | false => simp
    | true => simp

/-- **Cyclic averaging**: overlaps summed over all shifts
equal the product of the counts exactly. -/
theorem sum_overlap_eq {p q : Nat → Bool} {M : Nat}
    (hM : 0 < M) :
    sumTo (fun s => overlap p q M s) M =
      count p M * count q M := by
  have h1 :
      sumTo (fun s => overlap p q M s) M =
        sumTo (fun s => sumTo (fun r =>
          if p r && q ((r + s) % M) then 1 else 0) M) M := by
    apply sumTo_congr
    intro s _
    exact count_eq_sumTo _ M
  rw [h1, sumTo_swap]
  have h2 :
      sumTo (fun r => sumTo (fun s =>
          if p r && q ((r + s) % M) then 1 else 0) M) M =
        sumTo (fun r => if p r then count q M else 0) M := by
    apply sumTo_congr
    intro r _
    exact sumTo_overlap_inner hM r
  rw [h2, sumTo_indicator_mul]

/-- Some shift has overlap at most the average. -/
theorem exists_shift_overlap_le {p q : Nat → Bool} {M : Nat}
    (hM : 0 < M) :
    ∃ s : Nat, s < M ∧
      M * overlap p q M s ≤ count p M * count q M := by
  rcases Classical.em (∃ s : Nat, s < M ∧
      M * overlap p q M s ≤ count p M * count q M) with hex | hex
  · exact hex
  · exfalso
    have hall : ∀ s : Nat, s < M →
        count p M * count q M < M * overlap p q M s := by
      intro s hs
      rcases Nat.lt_or_ge (M * overlap p q M s)
          (count p M * count q M + 1) with h | h
      · exact absurd ⟨s, hs, by omega⟩ hex
      · omega
    have hsum := const_le_sumTo (f := fun s => M * overlap p q M s)
      (c := count p M * count q M + 1) M
      (fun s hs => hall s hs)
    rw [sumTo_const_mul, sum_overlap_eq hM] at hsum
    have hmul : M * (count p M * count q M + 1) =
        M * (count p M * count q M) + M := by
      rw [Nat.mul_add, Nat.mul_one]
    omega

/-- Some shift has overlap at least the average. -/
theorem exists_shift_overlap_ge {p q : Nat → Bool} {M : Nat}
    (hM : 0 < M) :
    ∃ s : Nat, s < M ∧
      count p M * count q M ≤ M * overlap p q M s := by
  rcases Classical.em (∃ s : Nat, s < M ∧
      count p M * count q M ≤ M * overlap p q M s) with hex | hex
  · exact hex
  · exfalso
    have hall : ∀ s : Nat, s < M →
        M * overlap p q M s < count p M * count q M := by
      intro s hs
      rcases Nat.lt_or_ge (count p M * count q M)
          (M * overlap p q M s + 1) with h | h
      · exact absurd ⟨s, hs, by omega⟩ hex
      · omega
    have hsum := sumTo_lt_const (f := fun s => M * overlap p q M s)
      (c := count p M * count q M) M hM
      (fun s hs => hall s hs)
    rw [sumTo_const_mul, sum_overlap_eq hM] at hsum
    omega

/-- Guarded-40 small-overlap shift. -/
theorem exists_shift40_overlap_le (p q : Nat → Bool) :
    ∃ s : Nat, s < 40 ∧
      40 * overlap p q 40 s ≤ count p 40 * count q 40 :=
  exists_shift_overlap_le (by decide)

/-- Guarded-40 large-overlap shift. -/
theorem exists_shift40_overlap_ge (p q : Nat → Bool) :
    ∃ s : Nat, s < 40 ∧
      count p 40 * count q 40 ≤ 40 * overlap p q 40 s :=
  exists_shift_overlap_ge (by decide)

/-- Union count plus overlap count is the sum of counts,
at every shift. -/
theorem count_union_add_overlap (p q : Nat → Bool)
    (M s : Nat) :
    count (unionShift p q M s) M + overlap p q M s =
      count p M + count q M := by
  have hq : count q M =
      count (fun r => q ((r + s) % M)) M := by
    cases M with
    | zero => rfl
    | succ M =>
      have hcong :
          count (fun r => q ((r + s) % (M + 1))) (M + 1) =
            count (shiftBy (M + 1) s q) (M + 1) := by
        apply count_congr
        intro r hr
        rw [shiftBy_apply (by omega) s q r hr]
      rw [hcong, count_shiftBy]
  show count (unionShift p q M s) M +
      count (fun r => p r && q ((r + s) % M)) M =
    count p M + count q M
  rw [hq, count_eq_sumTo, count_eq_sumTo, count_eq_sumTo,
    count_eq_sumTo, ← sumTo_add, ← sumTo_add]
  apply sumTo_congr
  intro r _
  cases hp : p r <;> cases hqq : q ((r + s) % M) <;>
    simp [unionShift, hp, hqq]

/-- The small-overlap shift has a large union. -/
theorem exists_shift_union_ge {p q : Nat → Bool} {M : Nat}
    (hM : 0 < M) :
    ∃ s : Nat, s < M ∧
      M * (count p M + count q M) ≤
        count p M * count q M +
          M * count (unionShift p q M s) M := by
  rcases exists_shift_overlap_le (p := p) (q := q) hM with ⟨s, hs, hle⟩
  refine ⟨s, hs, ?_⟩
  have hunion := count_union_add_overlap p q M s
  have hmul :
      M * count (unionShift p q M s) M + M * overlap p q M s =
        M * (count p M + count q M) := by
    rw [← Nat.mul_add, hunion]
  omega

/-- Guarded-40 large-union shift. -/
theorem exists_shift40_union_ge (p q : Nat → Bool) :
    ∃ s : Nat, s < 40 ∧
      40 * (count p 40 + count q 40) ≤
        count p 40 * count q 40 +
          40 * count (unionShift p q 40 s) 40 :=
  exists_shift_union_ge (by decide)

/-- Shifting manufactures no coverage: if the counts sum to
less than `M`, every shift union leaves a concrete uncovered
residue. -/
theorem exists_uncovered_shift_of_counts_lt
    {p q : Nat → Bool} {M : Nat}
    (h : count p M + count q M < M) (s : Nat) :
    ∃ r : Nat, r < M ∧ unionShift p q M s r = false := by
  apply exists_false_of_count_lt
  have hunion := count_union_add_overlap p q M s
  omega

/-- Full catalogues attain equality at every shift. -/
theorem overlap_full (M s : Nat) :
    overlap (fun _ => true) (fun _ => true) M s = M := by
  apply count_eq_of_all
  intro r _
  rfl

/-- Averaging is essential: the unshifted singleton overlap
at `M = 40` violates the average bound; only some shift
satisfies it. -/
theorem singleton_overlap_zero_shift :
    overlap (fun r => decide (r = 0))
        (fun r => decide (r = 0)) 40 0 = 1 ∧
      count (fun r => decide (r = 0)) 40 = 1 ∧
      40 * overlap (fun r => decide (r = 0))
          (fun r => decide (r = 0)) 40 0 >
        count (fun r => decide (r = 0)) 40 *
          count (fun r => decide (r = 0)) 40 := by
  decide

/-- Payment assembly: a shift whose union with `p` is full
below `M`, with `p`-covered and shifted-`q`-covered classes
paid, pays every parameter. -/
theorem q_of_shift_union_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {f : Nat → Nat} {p q : Nat → Bool} {M s : Nat} (hM : 0 < M)
    (hfull : ∀ r : Nat, r < M → unionShift p q M s r = true)
    (hp : ∀ r : Nat, r < M → p r = true → ClassPaid f r M)
    (hq : ∀ r : Nat, r < M → q ((r + s) % M) = true →
      ClassPaid f r M) :
    ∀ v : Nat, Q P (f v) := by
  intro v
  have hr : v % M < M := Nat.mod_lt v hM
  have hunion := hfull (v % M) hr
  cases hpr : p (v % M) with
  | true => exact q_of_paid hinv (hp (v % M) hr hpr v rfl)
  | false =>
    have hqq : q ((v % M + s) % M) = true := by
      cases h : q ((v % M + s) % M) with
      | true => rfl
      | false =>
        exfalso
        simp only [unionShift, hpr, h, Bool.false_or] at hunion
        exact absurd hunion (by decide)
    exact q_of_paid hinv (hq (v % M) hr hqq v rfl)

/-- Guarded form: family `82 + 576 * v`. -/
theorem q_guarded_of_shift_union_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {p q : Nat → Bool} {M s : Nat} (hM : 0 < M)
    (hfull : ∀ r : Nat, r < M → unionShift p q M s r = true)
    (hp : ∀ r : Nat, r < M → p r = true →
      ClassPaid (fun v => 82 + 576 * v) r M)
    (hq : ∀ r : Nat, r < M → q ((r + s) % M) = true →
      ClassPaid (fun v => 82 + 576 * v) r M) :
    ∀ v : Nat, Q P (82 + 576 * v) :=
  q_of_shift_union_paid hinv hM hfull hp hq

/-- Guarded-40 form. -/
theorem q_guarded40_of_shift_union_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {p q : Nat → Bool} {s : Nat}
    (hfull : ∀ r : Nat, r < 40 → unionShift p q 40 s r = true)
    (hp : ∀ r : Nat, r < 40 → p r = true →
      ClassPaid (fun v => 82 + 576 * v) r 40)
    (hq : ∀ r : Nat, r < 40 → q ((r + s) % 40) = true →
      ClassPaid (fun v => 82 + 576 * v) r 40) :
    ∀ v : Nat, Q P (82 + 576 * v) :=
  q_of_shift_union_paid hinv (by decide) hfull hp hq

/-- Affine Unified-style row form: family `a + b * v`. -/
theorem q_affine_of_shift_union_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {a b : Nat} {p q : Nat → Bool} {M s : Nat} (hM : 0 < M)
    (hfull : ∀ r : Nat, r < M → unionShift p q M s r = true)
    (hp : ∀ r : Nat, r < M → p r = true →
      ClassPaid (fun v => a + b * v) r M)
    (hq : ∀ r : Nat, r < M → q ((r + s) % M) = true →
      ClassPaid (fun v => a + b * v) r M) :
    ∀ v : Nat, Q P (a + b * v) :=
  q_of_shift_union_paid hinv hM hfull hp hq

end CyclicAveragingBridge
