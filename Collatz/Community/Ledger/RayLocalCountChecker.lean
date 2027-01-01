import Mathlib

/-!
# Compositional local count checker for a pruned binary payment tree

`live` and `atLevel` are kelvinleung's definitions from note n-4801978cfc
(RayLocalContraction), carried here because that file is not yet landed.
This module adds first-payment counts `firstPaid`, the exact checkpoint
recurrence, the h=18, k=7 rate derivation, and a positive-join certificate
interface: a `JoinCert` stops at paid nodes (positive joins) and splits
elsewhere without ever certifying that an internal node was unpaid.
-/

namespace CollatzConjecture.RayLocalCountChecker

variable {S : Type} (child : S → Bool → S) (paid : S → Bool)

/-- Count open descendants, pruning an entire subtree on a paid comparison.
(kelvinleung, n-4801978cfc) -/
def live : ℕ → S → ℕ
  | 0, s => if paid s then 0 else 1
  | d + 1, s => if paid s then 0 else
      live d (child s false) + live d (child s true)

/-- The guard is required only at descendants reached before payment.
(kelvinleung, n-4801978cfc) -/
def atLevel (guard : S → Prop) : ℕ → S → Prop
  | 0, s => guard s
  | d + 1, s => paid s = false → ∀ b, atLevel guard d (child s b)

/-- `firstPaid i s` counts first payments at distance exactly `i` below `s`,
pruning already-paid subtrees: a paid node contributes only at distance 0,
and its descendants are never counted again. -/
def firstPaid : ℕ → S → ℕ
  | 0, s => if paid s then 1 else 0
  | i + 1, s => if paid s then 0 else
      firstPaid i (child s false) + firstPaid i (child s true)

/-- Weighted first-payment potential: a paid node stops with the full
remaining weight `2^k`; otherwise the weight splits over the children.
Equivalently `joinWeight k s = ∑ i ∈ range (k+1), 2^(k-i) * firstPaid i s`
(`joinWeight_eq_sum`). -/
def joinWeight : ℕ → S → ℕ
  | 0, s => if paid s then 1 else 0
  | k + 1, s => if paid s then 2 ^ (k + 1) else
      joinWeight k (child s false) + joinWeight k (child s true)

variable {child paid}

theorem live_paid {d : ℕ} {s : S} (h : paid s = true) :
    live child paid d s = 0 := by
  cases d <;> simp [live, h]

theorem firstPaid_succ_paid {i : ℕ} {s : S} (h : paid s = true) :
    firstPaid child paid (i + 1) s = 0 := by
  simp [firstPaid, h]

theorem joinWeight_paid {k : ℕ} {s : S} (h : paid s = true) :
    joinWeight child paid k s = 2 ^ k := by
  cases k <;> simp [joinWeight, h]

theorem live_succ_of_not_paid {d : ℕ} {s : S} (e : paid s = false) :
    live child paid (d + 1) s
      = live child paid d (child s false) + live child paid d (child s true) := by
  simp [live, e]

theorem firstPaid_succ_of_not_paid {i : ℕ} {s : S} (e : paid s = false) :
    firstPaid child paid (i + 1) s
      = firstPaid child paid i (child s false)
        + firstPaid child paid i (child s true) := by
  simp [firstPaid, e]

theorem joinWeight_succ_of_not_paid {k : ℕ} {s : S} (e : paid s = false) :
    joinWeight child paid (k + 1) s
      = joinWeight child paid k (child s false)
        + joinWeight child paid k (child s true) := by
  simp [joinWeight, e]

/-- One-step recurrence: doubling the open count at horizon `h` gives the
open count at horizon `h+1` plus the first payments at distance `h+1`. -/
theorem two_mul_live (h : ℕ) (s : S) :
    2 * live child paid h s
      = live child paid (h + 1) s + firstPaid child paid (h + 1) s := by
  induction h generalizing s with
  | zero =>
    cases e : paid s with
    | true => simp [live, firstPaid, e]
    | false =>
      simp only [live, firstPaid, e, Bool.false_eq_true, ite_false]
      cases el : paid (child s false) <;> cases er : paid (child s true) <;>
        simp [live, firstPaid, el, er]
  | succ h ih =>
    cases e : paid s with
    | true => simp [live, firstPaid, e]
    | false =>
      have hl := ih (child s false)
      have hr := ih (child s true)
      rw [live_succ_of_not_paid e, live_succ_of_not_paid e,
        firstPaid_succ_of_not_paid e]
      omega

/-- Exact checkpoint recurrence. For all `h k`,
`2^k * R_h(s) = R_{h+k}(s) + ∑ i ∈ Icc 1 k, 2^(k-i) * L_{h+i}(s)`,
where `R = live` and `L = firstPaid`. Paid subtrees are pruned, so no
descendant is counted twice. -/
theorem recurrence (h k : ℕ) (s : S) :
    2 ^ k * live child paid h s
      = live child paid (h + k) s
        + (∑ i ∈ Finset.range k,
            2 ^ (k - 1 - i) * firstPaid child paid (h + 1 + i) s) := by
  induction k generalizing h with
  | zero => simp
  | succ k ih =>
    have step := two_mul_live (child := child) (paid := paid) h s
    have ih' := ih (h := h + 1)
    have hsum : (∑ i ∈ Finset.range (k + 1),
          2 ^ (k + 1 - 1 - i) * firstPaid child paid (h + 1 + i) s)
        = 2 ^ k * firstPaid child paid (h + 1) s
          + (∑ i ∈ Finset.range k,
            2 ^ (k - 1 - i) * firstPaid child paid (h + 1 + 1 + i) s) := by
      rw [Finset.sum_range_succ']
      have hterm : 2 ^ (k + 1 - 1 - 0) * firstPaid child paid (h + 1 + 0) s
          = 2 ^ k * firstPaid child paid (h + 1) s := by
        congr 2 <;> omega
      rw [hterm]
      have hsumEq : (∑ i ∈ Finset.range k,
            2 ^ (k + 1 - 1 - (i + 1)) * firstPaid child paid (h + 1 + (i + 1)) s)
          = (∑ i ∈ Finset.range k,
            2 ^ (k - 1 - i) * firstPaid child paid (h + 1 + 1 + i) s) := by
        apply Finset.sum_congr rfl
        intro i _
        congr 2 <;> omega
      omega
    rw [hsum, pow_succ]
    have hgoal : live child paid (h + (k + 1)) s
        = live child paid (h + 1 + k) s := by
      have he : h + (k + 1) = h + 1 + k := by omega
      rw [he]
    rw [hgoal]
    have : 2 ^ k * 2 * live child paid h s
        = 2 ^ k * live child paid (h + 1) s
          + 2 ^ k * firstPaid child paid (h + 1) s := by
      rw [Nat.mul_assoc, step, Nat.mul_add]
    rw [this, ih']
    ring

/-- The h=18, k=7 checkpoint hypothesis: a sufficiently large weighted
first-payment count in the next seven levels forces the contraction
`17 * R_25 ≤ 13 * R_18`. -/
theorem checkpoint_rate {s : S}
    (bound : 2163 * live child paid 18 s
      ≤ 17 * (∑ i ∈ Finset.range 7,
          2 ^ (6 - i) * firstPaid child paid (19 + i) s)) :
    17 * live child paid 25 s ≤ 13 * live child paid 18 s := by
  have hrec := recurrence (child := child) (paid := paid) 18 7 s
  change 128 * live child paid 18 s
      = live child paid 25 s
        + (∑ i ∈ Finset.range 7, 2 ^ (6 - i) * firstPaid child paid (19 + i) s) at hrec
  omega

/-- Open leaves plus weighted first payments exhaust the full binary tree. -/
theorem live_add_joinWeight (k : ℕ) (s : S) :
    live child paid k s + joinWeight child paid k s = 2 ^ k := by
  induction k generalizing s with
  | zero =>
    cases e : paid s <;> simp [live, joinWeight, e]
  | succ k ih =>
    cases e : paid s with
    | true => simp [live, joinWeight, e]
    | false =>
      have hl := ih (child s false)
      have hr := ih (child s true)
      rw [live_succ_of_not_paid e, joinWeight_succ_of_not_paid e, pow_succ]
      omega

theorem joinWeight_le (k : ℕ) (s : S) :
    joinWeight child paid k s ≤ 2 ^ k := by
  have h := live_add_joinWeight (child := child) (paid := paid) k s
  omega

/-- `joinWeight` is the weighted sum of first-payment counts. -/
theorem joinWeight_eq_sum (k : ℕ) (s : S) :
    joinWeight child paid k s
      = (∑ i ∈ Finset.range (k + 1), 2 ^ (k - i) * firstPaid child paid i s) := by
  induction k generalizing s with
  | zero => simp [joinWeight, firstPaid]
  | succ k ih =>
    cases e : paid s with
    | true =>
      rw [joinWeight_paid e, Finset.sum_range_succ']
      simp [firstPaid, e, firstPaid_succ_paid e]
    | false =>
      have hl := ih (child s false)
      have hr := ih (child s true)
      rw [joinWeight_succ_of_not_paid e, hl, hr]
      conv_rhs => rw [Finset.sum_range_succ']
      have h0 : 2 ^ (k + 1 - 0) * firstPaid child paid 0 s = 0 := by
        simp [firstPaid, e]
      rw [h0, add_zero, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Finset.mem_range] at hi
      rw [firstPaid_succ_of_not_paid e, Nat.mul_add]
      congr 1 <;> congr 2 <;> omega

/-- Splitting the weighted sum at horizon `h`: the first `h` levels scale
by `2^k`, and the remaining term is exactly the checkpoint weighted sum. -/
theorem joinWeight_add (h k : ℕ) (s : S) :
    joinWeight child paid (h + k) s
      = 2 ^ k * joinWeight child paid h s
        + (∑ i ∈ Finset.range k,
            2 ^ (k - 1 - i) * firstPaid child paid (h + 1 + i) s) := by
  rw [joinWeight_eq_sum, joinWeight_eq_sum, Finset.mul_sum]
  have hsplit : (∑ i ∈ Finset.range (h + k + 1),
        2 ^ (h + k - i) * firstPaid child paid i s)
      = (∑ i ∈ Finset.range (h + 1),
          2 ^ (h + k - i) * firstPaid child paid i s)
        + (∑ i ∈ Finset.range k,
          2 ^ (k - 1 - i) * firstPaid child paid (h + 1 + i) s) := by
    rw [show h + k + 1 = (h + 1) + k by omega, Finset.sum_range_add]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_range] at hi
    congr 2 <;> omega
  rw [hsplit]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Finset.mem_range] at hi
  rw [← Nat.mul_assoc, ← pow_add]
  congr 2
  omega

/-- Positive-join certificate: `JoinCert k s w` certifies weight `w` of
first payments within `k` levels below `s`. A certificate stops at a paid
node (a positive join) with the full remaining weight, or splits into the
two children. Splitting never requires proving the node was unpaid: if it
was in fact paid, its true weight is the full `2^(k+1)`, which caps the
children's certified weights. So the compiler checks positive joins only
and never certifies absence of an earlier join. -/
inductive JoinCert (child : S → Bool → S) (paid : S → Bool) : ℕ → S → ℕ → Prop
  | zero {k : ℕ} {s : S} : JoinCert child paid k s 0
  | paidStop {k : ℕ} {s : S} (h : paid s = true) : JoinCert child paid k s (2 ^ k)
  | split {k : ℕ} {s : S} {a b : ℕ}
      (hl : JoinCert child paid k (child s false) a)
      (hr : JoinCert child paid k (child s true) b) :
      JoinCert child paid (k + 1) s (a + b)

/-- Soundness: certified weight never exceeds the true weighted
first-payment potential. -/
theorem JoinCert.sound {k : ℕ} {s : S} {w : ℕ}
    (cert : JoinCert child paid k s w) :
    w ≤ joinWeight child paid k s := by
  refine JoinCert.rec (motive := fun k s w _ => w ≤ joinWeight child paid k s)
    ?_ ?_ ?_ cert
  · exact Nat.zero_le _
  · intro k s h
    rw [joinWeight_paid h]
  · intro k s a b hl hr ihl ihr
    cases e : paid s with
    | true =>
      rw [joinWeight_paid e, pow_succ]
      have ha := joinWeight_le (child := child) (paid := paid) k (child s false)
      have hb := joinWeight_le (child := child) (paid := paid) k (child s true)
      omega
    | false =>
      rw [joinWeight_succ_of_not_paid e]
      omega

/-- Completeness: the full weight is always certifiable by splitting down
to paid nodes. -/
theorem JoinCert.complete (k : ℕ) (s : S) :
    JoinCert child paid k s (joinWeight child paid k s) := by
  induction k generalizing s with
  | zero =>
    cases e : paid s with
    | true =>
      rw [joinWeight_paid e]
      exact JoinCert.paidStop (child := child) (paid := paid) e
    | false => simpa [joinWeight, e] using JoinCert.zero (child := child) (paid := paid)
  | succ k ih =>
    cases e : paid s with
    | true =>
      rw [joinWeight_paid e]
      exact JoinCert.paidStop (child := child) (paid := paid) e
    | false =>
      rw [joinWeight_succ_of_not_paid e]
      exact JoinCert.split (ih _) (ih _)

/-- A checkpoint certificate at horizon 18/25: a positive-join certificate
of weight `w` within 25 levels, together with the arithmetic bound that
turns it into the contraction rate. The exact open count `live 18 s` is
the validated prefix count; everything beyond it is positive joins. -/
structure CheckpointCert (child : S → Bool → S) (paid : S → Bool) (s : S) where
  weight : ℕ
  cert : JoinCert child paid 25 s weight
  bound : 2163 * live child paid 18 s
    + 17 * 128 * (2 ^ 18 - live child paid 18 s) ≤ 17 * weight

/-- A checkpoint certificate yields the contraction hypothesis
`17 * R_25 ≤ 13 * R_18` consumed by the geometric/adaptive checkpoint rule. -/
theorem CheckpointCert.rate {s : S} (c : CheckpointCert child paid s) :
    17 * live child paid 25 s ≤ 13 * live child paid 18 s := by
  have hsound := c.cert.sound
  have hsplit := joinWeight_add (child := child) (paid := paid) 18 7 s
  change joinWeight child paid 25 s
      = 128 * joinWeight child paid 18 s
        + (∑ i ∈ Finset.range 7, 2 ^ (6 - i) * firstPaid child paid (19 + i) s) at hsplit
  have hexhaust := live_add_joinWeight (child := child) (paid := paid) 18 s
  change live child paid 18 s + joinWeight child paid 18 s = 262144 at hexhaust
  have hrec := recurrence (child := child) (paid := paid) 18 7 s
  change 128 * live child paid 18 s
      = live child paid 25 s
        + (∑ i ∈ Finset.range 7, 2 ^ (6 - i) * firstPaid child paid (19 + i) s) at hrec
  have hb := c.bound
  omega

end CollatzConjecture.RayLocalCountChecker
