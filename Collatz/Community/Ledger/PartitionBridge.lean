set_option maxRecDepth 10000
/- Partition / block bridge for shortcut-invariant predicates.

CatalogueCoverBridge (n-e189173b29) assembles a residue
catalogue class by class, SymmetryBridge (n-437c660a8f)
assembles by involution orbits, and PigeonholeBridge
(n-e607e7ccd0) counts fibres of a map into residues.  This
file is the general block-partition interface those sit
inside, standalone with no imports: residues `< M` are
grouped into blocks by a block map `β`, and payment is
organised block by block instead of class by class.

* `BlockPaid β f M b`: every residue class `r < M` in block
  `b` (i.e. `β r = b`) is paid for the family `f`.
  `classPaid_of_blockPaid` / `blockPaid_of_classPaid_all`
  say block payment and class payment are the same data,
  grouped differently; `paid_of_blocks_paid` and
  `q_of_blocks_paid` assemble: if `β` sends residues `< M`
  into blocks `< K` and every block is paid, every parameter
  is paid and the comparison `Q` holds, under the explicit
  invariance hypothesis `hinv`.  Guarded (`82 + 576 * u`,
  including a 40-class form) and affine Unified-style row
  specializations follow.  `q_of_two_blocks` is the
  two-block split by a Boolean predicate.
* `exists_unpaid_block_of_not_paid`: an unpaid parameter
  localizes to a single unpaid block, so a blockwise proof
  that fails, fails somewhere nameable.
* Counting: `blockCount β b M` is the number of residues
  `< M` in block `b`, and `sum_blockCount_eq` says the block
  counts over `b < K` sum to exactly `M` when `β` maps into
  `< K` -- a partition neither creates nor destroys residues,
  so block counts may be added (unlike overlapping catalogue
  counts).  `exists_empty_block_of_lt`: more blocks than
  residues forces an empty block, and `blockPaid_empty`
  notes an empty block is paid vacuously -- it contributes
  no coverage.
* Refinement/coarsening: if `β'` refines `β` on residues
  `< M` (same `β'`-block implies same `β`-block), a paid
  coarse block pays each fine block inside it
  (`blockPaid_fine_of_coarse`, `blocksPaid_fine_of_coarse`);
  conversely if every fine block is paid then every coarse
  block `g ∘ β` is paid (`blockPaid_coarse_of_fine`).
  Splitting or merging blocks therefore neither creates nor
  destroys coverage; the work is always paying the classes
  in some block decomposition.

`Paid B` is the mixed-mode payment disjunction of
MixedCatalogueBridge (arrival / equal-clock merged / helper),
and `hinv` is an explicit binder on every theorem that needs
it (no `variable (inv ...)`).

This is an assembly/interface lemma only.  It exhibits no
partition of any concrete Guarded/Unified catalogue, pays no
residue class, does not prove Guarded 40/40 or Unified 40/40,
discharges neither callback, and does not prove Collatz. -/

namespace PartitionBridge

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

/-- Every residue class `r < M` in block `b` of the block
map `β` is paid for the family `f`. -/
def BlockPaid (β : Nat → Nat) (f : Nat → Nat) (M b : Nat) : Prop :=
  ∀ r : Nat, r < M → β r = b → ClassPaid f r M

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

/-- A paid block pays each of its classes. -/
theorem classPaid_of_blockPaid {β : Nat → Nat}
    {f : Nat → Nat} {M r : Nat} (hr : r < M)
    (h : BlockPaid β f M (β r)) : ClassPaid f r M :=
  h r hr rfl

/-- If every class is paid, every block is paid: grouping
classes into blocks loses nothing. -/
theorem blockPaid_of_classPaid_all {β : Nat → Nat}
    {f : Nat → Nat} {M : Nat}
    (h : ∀ r : Nat, r < M → ClassPaid f r M) (b : Nat) :
    BlockPaid β f M b :=
  fun r hr _ => h r hr

/-- Block assembly, payment form: if `β` sends residues
`< M` into blocks `< K` and every such block is paid, every
parameter is paid. -/
theorem paid_of_blocks_paid {β : Nat → Nat}
    {f : Nat → Nat} {M K : Nat} (hM : 0 < M)
    (hβ : ∀ r : Nat, r < M → β r < K)
    (hpaid : ∀ b : Nat, b < K → BlockPaid β f M b)
    (u : Nat) : Paid (f u) := by
  have hr : u % M < M := Nat.mod_lt u hM
  exact (hpaid (β (u % M)) (hβ (u % M) hr)) (u % M) hr rfl u rfl

/-- Block assembly: under the same hypotheses the comparison
holds for every parameter, given explicit invariance. -/
theorem q_of_blocks_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {β : Nat → Nat} {f : Nat → Nat} {M K : Nat} (hM : 0 < M)
    (hβ : ∀ r : Nat, r < M → β r < K)
    (hpaid : ∀ b : Nat, b < K → BlockPaid β f M b)
    (u : Nat) : Q P (f u) :=
  q_of_paid hinv (paid_of_blocks_paid hM hβ hpaid u)

/-- Guarded specialization of the block assembly. -/
theorem q_guarded_of_blocks_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {β : Nat → Nat} {M K : Nat} (hM : 0 < M)
    (hβ : ∀ r : Nat, r < M → β r < K)
    (hpaid : ∀ b : Nat, b < K →
      BlockPaid β (fun u => 82 + 576 * u) M b)
    (u : Nat) : Q P (82 + 576 * u) :=
  q_of_blocks_paid hinv hM hβ hpaid u

/-- Guarded-40 form: the 40 Guarded classes partitioned into
`K` blocks, every block paid. -/
theorem q_guarded40_of_blocks_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {β : Nat → Nat} {K : Nat}
    (hβ : ∀ r : Nat, r < 40 → β r < K)
    (hpaid : ∀ b : Nat, b < K →
      BlockPaid β (fun u => 82 + 576 * u) 40 b)
    (u : Nat) : Q P (82 + 576 * u) :=
  q_guarded_of_blocks_paid hinv (by omega) hβ hpaid u

/-- Affine Unified-style row specialization. -/
theorem q_affine_of_blocks_paid {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {β : Nat → Nat} {base step M K : Nat} (hM : 0 < M)
    (hβ : ∀ r : Nat, r < M → β r < K)
    (hpaid : ∀ b : Nat, b < K →
      BlockPaid β (fun n => base + step * n) M b)
    (n : Nat) : Q P (base + step * n) :=
  q_of_blocks_paid hinv hM hβ hpaid n

/-- Two-block split: classes satisfying a Boolean predicate
paid, classes failing it paid, hence everything paid. -/
theorem q_of_two_blocks {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n))
    {f : Nat → Nat} {p : Nat → Bool} {M : Nat} (hM : 0 < M)
    (hyes : ∀ r : Nat, r < M → p r = true → ClassPaid f r M)
    (hno : ∀ r : Nat, r < M → p r = false → ClassPaid f r M)
    (u : Nat) : Q P (f u) := by
  refine q_of_blocks_paid hinv hM
    (β := fun r => if p r then 0 else 1) (K := 2) ?_ ?_ u
  · intro r _
    cases p r <;> simp
  · intro b hb r hr hβr
    cases hp : p r with
    | true => exact hyes r hr hp
    | false => exact hno r hr hp

/-- Gap localization: an unpaid parameter lies in an unpaid
block, so a blockwise argument that fails, fails at a
nameable block. -/
theorem exists_unpaid_block_of_not_paid {β : Nat → Nat}
    {f : Nat → Nat} {M K : Nat} (hM : 0 < M)
    (hβ : ∀ r : Nat, r < M → β r < K)
    {u : Nat} (h : ¬ Paid (f u)) :
    ∃ b : Nat, b < K ∧ ¬ BlockPaid β f M b := by
  have hr : u % M < M := Nat.mod_lt u hM
  refine ⟨β (u % M), hβ (u % M) hr, ?_⟩
  intro hblock
  exact h (hblock (u % M) hr rfl u rfl)

/-- `count p L` is the number of residues `r < L` with `p r`
(as in OverlapBridge). -/
def count (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | L + 1 => count p L + (if p L then 1 else 0)

/-- `sumTo w K` is the total weight on blocks `b < K`. -/
def sumTo (w : Nat → Nat) : Nat → Nat
  | 0 => 0
  | K + 1 => sumTo w K + w K

/-- The number of residues `< M` in block `b`. -/
def blockCount (β : Nat → Nat) (b M : Nat) : Nat :=
  count (fun r => decide (β r = b)) M

/-- Pointwise-equal weights below the bound have equal
totals. -/
theorem sumTo_congr {w v : Nat → Nat} :
    ∀ {K : Nat}, (∀ b : Nat, b < K → w b = v b) →
      sumTo w K = sumTo v K := by
  intro K
  induction K with
  | zero => intro _; rfl
  | succ K ih =>
    intro h
    unfold sumTo
    rw [ih (fun b hb => h b (by omega)), h K (by omega)]

/-- Incrementing one weight below the bound increments the
total by one. -/
theorem sumTo_increment {w : Nat → Nat} {c : Nat} :
    ∀ {K : Nat}, c < K →
      sumTo (fun b => w b + (if b = c then 1 else 0)) K =
        sumTo w K + 1 := by
  intro K
  induction K with
  | zero => intro hc; omega
  | succ K ih =>
    intro hc
    unfold sumTo
    by_cases hck : c = K
    · have hcong : sumTo (fun b => w b + (if b = c then 1 else 0)) K =
          sumTo w K :=
        sumTo_congr (fun b hb => by
          rw [ite_eq_right (by omega : ¬ b = c)]; omega)
      rw [hcong, ite_eq_left hck.symm]
      omega
    · have hcK : c < K := by omega
      rw [ih hcK, ite_eq_right (fun h => hck h.symm)]
      omega

/-- The zero weight has total zero. -/
theorem sumTo_zero : ∀ {K : Nat}, sumTo (fun _ => 0) K = 0 := by
  intro K
  induction K with
  | zero => rfl
  | succ K ih => unfold sumTo; rw [ih]

/-- Partition counting: block counts over `b < K` sum to
exactly `M`.  A partition neither creates nor destroys
residues, so -- unlike overlapping catalogue counts -- block
counts may be added. -/
theorem sum_blockCount_eq {β : Nat → Nat} {K : Nat} :
    ∀ {M : Nat}, (∀ r : Nat, r < M → β r < K) →
      sumTo (fun b => blockCount β b M) K = M := by
  intro M
  induction M with
  | zero =>
    intro _
    exact (sumTo_congr (K := K) (fun b _ => rfl)).trans sumTo_zero
  | succ M ih =>
    intro hβ
    have ih' := ih (fun r hr => hβ r (by omega))
    have hstep : ∀ b : Nat,
        blockCount β b (M + 1) =
          blockCount β b M + (if b = β M then 1 else 0) := by
      intro b
      have hcount : ∀ p : Nat → Bool,
          count p (M + 1) = count p M + (if p M then 1 else 0) :=
        fun p => rfl
      unfold blockCount
      rw [hcount]
      by_cases hb : β M = b
      · rw [ite_eq_left (by simp [hb]), ite_eq_left hb.symm]
      · rw [ite_eq_right (by simp [hb]), ite_eq_right (fun h => hb h.symm)]
    rw [sumTo_congr (fun b _ => hstep b),
      sumTo_increment (hβ M (by omega)), ih']

/-- If every weight below the bound is at least one, the
total is at least the bound. -/
theorem le_sumTo_of_one_le {w : Nat → Nat} :
    ∀ {K : Nat}, (∀ b : Nat, b < K → 1 ≤ w b) → K ≤ sumTo w K := by
  intro K
  induction K with
  | zero => intro _; exact Nat.zero_le _
  | succ K ih =>
    intro h
    unfold sumTo
    have ih' := ih (fun b hb => h b (by omega))
    have hK := h K (by omega)
    omega

/-- More blocks than residues forces an empty block. -/
theorem exists_empty_block_of_lt {β : Nat → Nat} {M K : Nat}
    (hβ : ∀ r : Nat, r < M → β r < K) (h : M < K) :
    ∃ b : Nat, b < K ∧ blockCount β b M = 0 := by
  rcases Classical.em
      (∃ b : Nat, b < K ∧ blockCount β b M = 0) with hempty | hempty
  · exact hempty
  · exfalso
    have hge : K ≤ sumTo (fun b => blockCount β b M) K :=
      le_sumTo_of_one_le (fun b hb => by
        by_cases hc : blockCount β b M = 0
        · exact absurd ⟨b, hb, hc⟩ hempty
        · omega)
    rw [sum_blockCount_eq hβ] at hge
    omega

/-- An empty block is paid vacuously; it contributes no
coverage. -/
theorem blockPaid_empty {β : Nat → Nat} {f : Nat → Nat}
    {M b : Nat}
    (hempty : ∀ r : Nat, r < M → β r ≠ b) :
    BlockPaid β f M b :=
  fun r hr hβr => absurd hβr (hempty r hr)

/-- `β'` refines `β` on residues `< M`: sharing a `β'`-block
implies sharing a `β`-block. -/
def Refines (β' β : Nat → Nat) (M : Nat) : Prop :=
  ∀ r s : Nat, r < M → s < M → β' r = β' s → β r = β s

/-- A paid coarse block pays each fine block inside it. -/
theorem blockPaid_fine_of_coarse {β' β : Nat → Nat}
    {f : Nat → Nat} {M r : Nat} (hr : r < M)
    (href : Refines β' β M)
    (h : BlockPaid β f M (β r)) :
    BlockPaid β' f M (β' r) :=
  fun s hs hβ's => h s hs (href s r hs hr hβ's)

/-- If every coarse block is paid, every fine block is paid:
refining a partition creates no new work and no new
coverage. -/
theorem blocksPaid_fine_of_coarse {β' β : Nat → Nat}
    {f : Nat → Nat} {M K K' : Nat}
    (hβ : ∀ r : Nat, r < M → β r < K)
    (_hβ' : ∀ r : Nat, r < M → β' r < K')
    (_href : Refines β' β M)
    (hpaid : ∀ b : Nat, b < K → BlockPaid β f M b)
    (b' : Nat) (_hb' : b' < K') :
    BlockPaid β' f M b' := by
  intro s hs hβ's
  exact (hpaid (β s) (hβ s hs)) s hs rfl

/-- If every fine block is paid, every merged (coarse) block
`g ∘ β` is paid: merging blocks destroys no coverage. -/
theorem blockPaid_coarse_of_fine {β g : Nat → Nat}
    {f : Nat → Nat} {M K : Nat}
    (hβ : ∀ r : Nat, r < M → β r < K)
    (hpaid : ∀ b : Nat, b < K → BlockPaid β f M b)
    (c : Nat) :
    BlockPaid (fun r => g (β r)) f M c :=
  fun r hr _ => (hpaid (β r) (hβ r hr)) r hr rfl

end PartitionBridge
