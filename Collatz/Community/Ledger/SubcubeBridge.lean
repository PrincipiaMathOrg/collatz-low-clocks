set_option maxRecDepth 10000
/- Dyadic subcube (block) catalogue bridge for
shortcut-invariant predicates.

PartitionBridge (n-d0e7b5773b) treats arbitrary block
partitions of residues, IntervalBridge (n-bac0abc79c)
interval catalogues, RefinementBridge (n-f9c373f5c5)
refinement of residue classes, and CompactnessBridge
(n-349e608e94) dyadic branchwise catalogues.  This file
is the concrete dyadic-block interface: residues are
grouped into blocks of size `2^s` by their high part
`r / 2^s`, a catalogue depending only on the high part
is a lift, and its count over `K` whole blocks is
exactly `2^s` times the high-part count.  Standalone,
no imports.

* Blocks are disjoint and every residue lies in exactly
  one block (`blockCat_disjoint`, `exists_unique_block`):
  block counts over distinct blocks may be added, unlike
  overlapping catalogue counts.
* A lifted catalogue `liftCat s q r = q (r / 2^s)` is
  constant on each block (`liftCat_apply_of_mem_block`),
  and `count_liftCat`: over `K * 2^s` residues its count
  is `2^s * count q K` exactly, so lifting neither
  creates nor destroys density
  (`count_liftCat_mul`).  In particular one whole block
  has count exactly `2^s` (`count_blockCat`), a lift is
  full iff the high-part catalogue is full
  (`liftCat_full_iff`), and a short high-part catalogue
  leaves a whole uncovered block
  (`exists_uncovered_block_of_short`).
* Refinement composes: lifting by `s + t` is lifting by
  `s` then by `t` (`liftCat_add`), so refining a dyadic
  catalogue in stages is not new coverage.
* Payment assembly: if every block `k < K` is paid
  (every class in the block paid), every parameter is
  paid (`q_of_blocks_paid`), with Guarded
  (`82 + 576 * u`, including the 40-class form as five
  blocks of size 8) and affine Unified-style row forms.
  Exhibiting a concrete block decomposition of a
  Guarded/Unified family and paying its blocks remains
  the work.

`Paid B` is the mixed-mode payment disjunction of
MixedCatalogueBridge (arrival / equal-clock merged /
helper), and `hinv` is an explicit binder on every
theorem that needs it (no `variable (inv ...)`).

This is an assembly/interface lemma only.  It exhibits
no block decomposition for a concrete Guarded/Unified
family, pays no residue class, does not prove Guarded
40/40 or Unified 40/40, discharges neither callback,
and does not prove Collatz. -/

namespace SubcubeBridge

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

/-- The dyadic block catalogue: block `k` at scale `s`
is the set of residues with high part `r / 2^s = k`. -/
def blockCat (s k r : Nat) : Bool := decide (r / 2 ^ s = k)

/-- A catalogue depending only on the high part
`r / 2^s`: constant on each dyadic block of size `2^s`. -/
def liftCat (s : Nat) (q : Nat → Bool) (r : Nat) : Bool :=
  q (r / 2 ^ s)

/-- Every class in block `k` at scale `s`, modulo `M`,
is paid. -/
def BlockPaid (f : Nat → Nat) (s k M : Nat) : Prop :=
  ∀ r : Nat, r < M → r / 2 ^ s = k → ClassPaid f r M

theorem count_congr {p q : Nat → Bool} {M : Nat}
    (h : ∀ r : Nat, r < M → p r = q r) :
    count p M = count q M := by
  induction M with
  | zero => rfl
  | succ M ih =>
    have ih' := ih (fun r hr => h r (Nat.lt_succ_of_lt hr))
    show count p M + (if p M then 1 else 0) =
      count q M + (if q M then 1 else 0)
    rw [ih', h M (Nat.lt_succ_self M)]

theorem count_const (b : Bool) (M : Nat) :
    count (fun _ => b) M = if b then M else 0 := by
  induction M with
  | zero => cases b <;> rfl
  | succ M ih =>
    show count (fun _ => b) M + (if b then 1 else 0) =
      if b then M + 1 else 0
    rw [ih]
    cases b <;> simp

theorem count_add_shift (p : Nat → Bool) (M N : Nat) :
    count p (M + N) =
      count p M + count (fun r => p (M + r)) N := by
  induction N with
  | zero => simp [count]
  | succ N ih =>
    have h1 : M + (N + 1) = (M + N) + 1 := by omega
    rw [h1]
    show count p (M + N) + (if p (M + N) then 1 else 0) =
      count p M + (count (fun r => p (M + r)) N +
        (if p (M + N) then 1 else 0))
    rw [ih]
    omega

theorem count_le (p : Nat → Bool) (M : Nat) :
    count p M ≤ M := by
  induction M with
  | zero => exact Nat.zero_le _
  | succ M ih =>
    show count p M + (if p M then 1 else 0) ≤ M + 1
    cases h : p M <;> simp [h] <;> omega

theorem count_eq_of_all {p : Nat → Bool} {M : Nat}
    (h : ∀ r : Nat, r < M → p r = true) :
    count p M = M := by
  induction M with
  | zero => rfl
  | succ M ih =>
    have ih' := ih (fun r hr => h r (Nat.lt_succ_of_lt hr))
    show count p M + (if p M then 1 else 0) = M + 1
    rw [h M (Nat.lt_succ_self M)]
    simp [ih']

theorem all_of_count_eq {p : Nat → Bool} {M : Nat}
    (h : count p M = M) :
    ∀ r : Nat, r < M → p r = true := by
  induction M with
  | zero => intro r hr; exact absurd hr (Nat.not_lt_zero r)
  | succ M ih =>
    intro r hr
    have hle := count_le p M
    have h' : count p M + (if p M then 1 else 0) = M + 1 := h
    have hM : p M = true := by
      cases hp : p M with
      | false =>
        rw [hp] at h'
        simp at h'
        omega
      | true => rfl
    have hcount : count p M = M := by
      rw [hM] at h'
      simp at h'
      omega
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr' | rfl
    · exact ih hcount r hr'
    · exact hM

theorem mem_block_iff {s k r : Nat} :
    blockCat s k r = true ↔ r / 2 ^ s = k := by
  simp [blockCat]

/-- Distinct dyadic blocks are disjoint. -/
theorem blockCat_disjoint {s k l r : Nat} (h : k ≠ l) :
    ¬ (blockCat s k r = true ∧ blockCat s l r = true) := by
  intro hboth
  exact h ((mem_block_iff.mp hboth.1).symm.trans
    (mem_block_iff.mp hboth.2))

/-- Every residue lies in exactly one dyadic block. -/
theorem exists_unique_block (s r : Nat) :
    ∃ k : Nat, blockCat s k r = true ∧
      ∀ l : Nat, blockCat s l r = true → l = k :=
  ⟨r / 2 ^ s, mem_block_iff.mpr rfl,
    fun l hl => (mem_block_iff.mp hl).symm⟩

/-- A lifted catalogue is constant on each block. -/
theorem liftCat_apply_of_mem_block {s k r : Nat}
    (q : Nat → Bool) (h : r / 2 ^ s = k) :
    liftCat s q r = q k := by
  simp [liftCat, h]

/-- A block catalogue is the lift of a singleton
high-part catalogue. -/
theorem blockCat_eq_liftCat (s k : Nat) :
    blockCat s k = liftCat s (fun j => decide (j = k)) := by
  funext r
  simp [blockCat, liftCat]

/-- The count of a lifted catalogue over `K` whole
blocks is exactly `2^s` times the high-part count:
lifting manufactures no coverage. -/
theorem count_liftCat (s : Nat) (q : Nat → Bool) (K : Nat) :
    count (liftCat s q) (K * 2 ^ s) = 2 ^ s * count q K := by
  have ha : 0 < 2 ^ s := Nat.pow_pos (by decide)
  induction K with
  | zero => simp [count]
  | succ K ih =>
    have hsplit : (K + 1) * 2 ^ s = K * 2 ^ s + 2 ^ s := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [hsplit, count_add_shift, ih]
    have hshift :
        count (fun r => liftCat s q (K * 2 ^ s + r)) (2 ^ s) =
          if q K then 2 ^ s else 0 := by
      have hcong :
          count (fun r => liftCat s q (K * 2 ^ s + r)) (2 ^ s) =
            count (fun _ => q K) (2 ^ s) := by
        apply count_congr
        intro r hr
        show q ((K * 2 ^ s + r) / 2 ^ s) = q K
        have hdiv : (K * 2 ^ s + r) / 2 ^ s = K := by
          rw [Nat.add_comm (K * 2 ^ s) r, Nat.mul_comm K (2 ^ s),
            Nat.add_mul_div_left r K ha, Nat.div_eq_of_lt hr,
            Nat.zero_add]
        rw [hdiv]
      rw [hcong, count_const]
    rw [hshift]
    show 2 ^ s * count q K + (if q K then 2 ^ s else 0) =
      2 ^ s * (count q K + (if q K then 1 else 0))
    cases hq : q K <;> simp [hq, Nat.mul_add]

/-- Cross-multiplied density form: the lifted density
over `K` blocks equals the high-part density. -/
theorem count_liftCat_mul (s : Nat) (q : Nat → Bool) (K : Nat) :
    count (liftCat s q) (K * 2 ^ s) * K =
      count q K * (K * 2 ^ s) := by
  rw [count_liftCat]
  ac_rfl

theorem count_singleton_succ (k : Nat) :
    count (fun j => decide (j = k)) (k + 1) = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    show count (fun j => decide (j = k + 1)) (k + 1) +
        (if decide (k + 1 = k + 1) then 1 else 0) = 1
    have hzero :
        count (fun j => decide (j = k + 1)) (k + 1) = 0 := by
      have hcong :
          count (fun j => decide (j = k + 1)) (k + 1) =
            count (fun _ => false) (k + 1) := by
        apply count_congr
        intro r hr
        simp [show r ≠ k + 1 by omega]
      rw [hcong, count_const]
      simp
    rw [hzero]
    simp

theorem count_singleton_of_lt {k K : Nat} (h : k < K) :
    count (fun j => decide (j = k)) K = 1 := by
  obtain ⟨d, rfl⟩ : ∃ d, K = (k + 1) + d :=
    ⟨K - (k + 1), by omega⟩
  rw [count_add_shift, count_singleton_succ]
  have hzero :
      count (fun r => decide ((k + 1) + r = k)) d = 0 := by
    have hcong :
        count (fun r => decide ((k + 1) + r = k)) d =
          count (fun _ => false) d := by
      apply count_congr
      intro r _
      simp [show (k + 1) + r ≠ k by omega]
    rw [hcong, count_const]
    simp
  rw [hzero]

/-- One whole dyadic block has count exactly its size. -/
theorem count_blockCat {s k K : Nat} (h : k < K) :
    count (blockCat s k) (K * 2 ^ s) = 2 ^ s := by
  rw [blockCat_eq_liftCat, count_liftCat,
    count_singleton_of_lt h, Nat.mul_one]

/-- A lift is full over `K` blocks iff the high-part
catalogue is full. -/
theorem liftCat_full_iff {s K : Nat} {q : Nat → Bool} :
    (∀ r : Nat, r < K * 2 ^ s → liftCat s q r = true) ↔
      ∀ j : Nat, j < K → q j = true := by
  have ha : 0 < 2 ^ s := Nat.pow_pos (by decide)
  constructor
  · intro h j hj
    have hr : j * 2 ^ s < K * 2 ^ s :=
      Nat.mul_lt_mul_of_pos_right hj ha
    have := h (j * 2 ^ s) hr
    rwa [liftCat, Nat.mul_div_cancel j ha] at this
  · intro h r hr
    exact h (r / 2 ^ s) ((Nat.div_lt_iff_lt_mul ha).mpr hr)

/-- A short high-part catalogue leaves a whole
uncovered dyadic block. -/
theorem exists_uncovered_block_of_short {s K : Nat}
    {q : Nat → Bool} {j : Nat} (hj : j < K)
    (hq : q j = false) :
    ∃ r : Nat, r < K * 2 ^ s ∧ liftCat s q r = false ∧
      ∀ r' : Nat, r' / 2 ^ s = j → liftCat s q r' = false := by
  have ha : 0 < 2 ^ s := Nat.pow_pos (by decide)
  refine ⟨j * 2 ^ s, Nat.mul_lt_mul_of_pos_right hj ha, ?_, ?_⟩
  · rw [liftCat, Nat.mul_div_cancel j ha]
    exact hq
  · intro r' hr'
    rw [liftCat_apply_of_mem_block q hr']
    exact hq

/-- Refinement composes: lifting by `s + t` is lifting
by `s` and then by `t`. -/
theorem liftCat_add (s t : Nat) (q : Nat → Bool) :
    liftCat (s + t) q = liftCat s (liftCat t q) := by
  funext r
  show q (r / 2 ^ (s + t)) = q (r / 2 ^ s / 2 ^ t)
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]

/-- Payment assembly: every block paid pays every
parameter. -/
theorem q_of_blocks_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {f : Nat → Nat} {s K : Nat} (hK : 0 < K)
    (hblocks : ∀ k : Nat, k < K →
      BlockPaid f s k (K * 2 ^ s)) :
    ∀ u : Nat, Q P (f u) := by
  have ha : 0 < 2 ^ s := Nat.pow_pos (by decide)
  intro u
  have hM : 0 < K * 2 ^ s := Nat.mul_pos hK ha
  have hr : u % (K * 2 ^ s) < K * 2 ^ s := Nat.mod_lt u hM
  have hk : u % (K * 2 ^ s) / 2 ^ s < K :=
    (Nat.div_lt_iff_lt_mul ha).mpr hr
  exact q_of_paid hinv
    (hblocks _ hk (u % (K * 2 ^ s)) hr rfl u rfl)

/-- Guarded form: family `82 + 576 * u`. -/
theorem q_guarded_of_blocks_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {s K : Nat} (hK : 0 < K)
    (hblocks : ∀ k : Nat, k < K →
      BlockPaid (fun u => 82 + 576 * u) s k (K * 2 ^ s)) :
    ∀ u : Nat, Q P (82 + 576 * u) :=
  q_of_blocks_paid hinv hK hblocks

/-- Guarded-40 form: the 40 classes as five dyadic
blocks of size 8 (scale `s = 3`, `K = 5`). -/
theorem q_guarded40_of_blocks_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    (hblocks : ∀ k : Nat, k < 5 →
      BlockPaid (fun u => 82 + 576 * u) 3 k 40) :
    ∀ u : Nat, Q P (82 + 576 * u) := by
  have h := q_guarded_of_blocks_paid hinv (s := 3) (K := 5)
    (by decide) (fun k hk => hblocks k hk)
  exact h

/-- Affine Unified-style row form: family `a + b * u`. -/
theorem q_affine_of_blocks_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {a b s K : Nat} (hK : 0 < K)
    (hblocks : ∀ k : Nat, k < K →
      BlockPaid (fun u => a + b * u) s k (K * 2 ^ s)) :
    ∀ u : Nat, Q P (a + b * u) :=
  q_of_blocks_paid hinv hK hblocks

/-- Gap localization: if some parameter is not paid,
its dyadic block is not paid. -/
theorem exists_unpaid_block_of_not_paid
    {f : Nat → Nat} {s K : Nat} (hK : 0 < K)
    (h : ∃ u : Nat, ¬ Paid (f u)) :
    ∃ k : Nat, k < K ∧ ¬ BlockPaid f s k (K * 2 ^ s) := by
  have ha : 0 < 2 ^ s := Nat.pow_pos (by decide)
  rcases h with ⟨u, hu⟩
  have hM : 0 < K * 2 ^ s := Nat.mul_pos hK ha
  have hr : u % (K * 2 ^ s) < K * 2 ^ s := Nat.mod_lt u hM
  exact ⟨u % (K * 2 ^ s) / 2 ^ s,
    (Nat.div_lt_iff_lt_mul ha).mpr hr,
    fun hb => hu (hb (u % (K * 2 ^ s)) hr rfl u rfl)⟩

end SubcubeBridge
