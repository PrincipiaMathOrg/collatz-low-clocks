import Collatz.Community.Ledger.Row314AffineWordReplay

/-!
# Repeated returns of the pair `(X, 27 * X - 7)`

`HeightOneAffineOriginalComparison.buyer_iff` sends the buyer `B = 10 + 72 * z` and `9 * B - 1` to
the pair `(X, 27 * X - 7)` with `X = 4 + 27 * z`.  A *return block* is a class `X = t + 2 ^ e * k`
on which `e` original steps send the pair to `(c + a * k, 27 * (c + a * k) - 7)`, the same shape; a
*merge block* sends both entries to `c + a * k`.  The literal tables `returns` and `merges` are
checked by `Row314AffineWordReplay.run`.

`word` composes any finite list of return blocks after a chain with odd multiplier: the admissible
parameters form one full progression with stride `2 ^ span L`.  `three_*` and `sparse_*` place this
on the buyer grids `82 + 576 * u` and `10 + 144 * v`, for every list `L`, hence for every number of
returns.
-/

namespace CollatzConjecture.HeightOneJointReturn

open Row314AffineWordReplay (run sound)

/-- The class `t + 2 ^ e * k`, taken by `e` steps to `c + a * k`. -/
structure Block where
  e : ℕ
  t : ℕ
  c : ℕ
  a : ℕ
  deriving DecidableEq

/-- Return blocks: all first returns of the shape with at most 12 steps. -/
def returns : List Block := [
  ⟨5,17,5,9⟩,
  ⟨7,51,11,27⟩,
  ⟨7,53,4,9⟩,
  ⟨7,89,19,27⟩,
  ⟨8,21,1,9⟩,
  ⟨8,45,5,27⟩,
  ⟨9,11,2,81⟩,
  ⟨9,30,5,81⟩,
  ⟨9,87,14,81⟩,
  ⟨9,212,4,9⟩,
  ⟨9,289,46,81⟩,
  ⟨9,355,19,27⟩,
  ⟨9,403,64,81⟩,
  ⟨10,22,2,81⟩,
  ⟨10,60,5,81⟩,
  ⟨10,84,1,9⟩,
  ⟨10,477,38,81⟩,
  ⟨10,483,13,27⟩,
  ⟨10,515,41,81⟩,
  ⟨10,551,131,243⟩,
  ⟨10,709,19,27⟩,
  ⟨10,805,64,81⟩,
  ⟨10,943,224,243⟩,
  ⟨11,158,19,243⟩,
  ⟨11,245,10,81⟩,
  ⟨11,321,13,81⟩,
  ⟨11,385,46,243⟩,
  ⟨11,571,68,243⟩,
  ⟨11,954,38,81⟩,
  ⟨11,965,13,27⟩,
  ⟨11,1102,131,243⟩,
  ⟨11,1481,176,243⟩,
  ⟨11,1485,59,81⟩,
  ⟨11,1523,181,243⟩,
  ⟨11,1611,64,81⟩,
  ⟨11,1675,199,243⟩,
  ⟨11,1725,205,243⟩,
  ⟨11,1835,218,243⟩,
  ⟨11,1911,227,243⟩,
  ⟨11,1953,232,243⟩,
  ⟨12,29,2,243⟩,
  ⟨12,35,1,81⟩,
  ⟨12,88,2,81⟩,
  ⟨12,105,19,729⟩,
  ⟨12,163,10,243⟩,
  ⟨12,347,62,729⟩,
  ⟨12,535,32,243⟩,
  ⟨12,583,104,729⟩,
  ⟨12,695,124,729⟩,
  ⟨12,1091,65,243⟩,
  ⟨12,1099,22,81⟩,
  ⟨12,1319,235,729⟩,
  ⟨12,1857,37,81⟩,
  ⟨12,1900,113,243⟩,
  ⟨12,1908,38,81⟩,
  ⟨12,2085,124,243⟩,
  ⟨12,2309,46,81⟩,
  ⟨12,2507,149,243⟩,
  ⟨12,2555,455,729⟩,
  ⟨12,2917,58,81⟩,
  ⟨12,3045,181,243⟩,
  ⟨12,3350,199,243⟩,
  ⟨12,3881,691,729⟩
]

/-- Merge blocks: all first merges with at most 12 steps. -/
def merges : List Block := [
  ⟨10,133,11,81⟩,
  ⟨11,389,47,243⟩,
  ⟨11,1985,236,243⟩,
  ⟨12,1121,200,729⟩,
  ⟨12,1374,245,729⟩,
  ⟨12,1473,263,729⟩,
  ⟨12,1541,92,243⟩,
  ⟨12,1925,344,729⟩,
  ⟨12,2149,128,243⟩,
  ⟨12,2941,524,729⟩,
  ⟨12,3363,200,243⟩
]

def Returns (b : Block) : Prop :=
  b.a % 2 = 1 ∧ 7 ≤ 27 * b.t ∧ 7 ≤ 27 * b.c ∧
    run b.e b.t (2 ^ b.e) = some (b.c, b.a) ∧
    run b.e (27 * b.t - 7) (27 * 2 ^ b.e) = some (27 * b.c - 7, 27 * b.a)

def Merges (b : Block) : Prop :=
  b.a % 2 = 1 ∧ 7 ≤ 27 * b.t ∧
    run b.e b.t (2 ^ b.e) = some (b.c, b.a) ∧
    run b.e (27 * b.t - 7) (27 * 2 ^ b.e) = some (b.c, b.a)

instance (b : Block) : Decidable (Returns b) := by unfold Returns; infer_instance
instance (b : Block) : Decidable (Merges b) := by unfold Merges; infer_instance

theorem returns_length : returns.length = 63 := rfl
theorem merges_length : merges.length = 11 := rfl

set_option maxRecDepth 50000 in
theorem returns_checked : ∀ b ∈ returns, Returns b := by decide +kernel

set_option maxRecDepth 50000 in
theorem merges_checked : ∀ b ∈ merges, Merges b := by decide +kernel

private theorem upper (t s k : ℕ) (pos : 7 ≤ 27 * t) :
    27 * (t + s * k) - 7 = 27 * t - 7 + 27 * s * k := by
  rw [Nat.mul_add, Nat.mul_assoc]
  exact Nat.sub_add_comm pos

theorem return_steps {b : Block} (hb : Returns b) (k : ℕ) :
    shortcutStep^[b.e] (b.t + 2 ^ b.e * k) = b.c + b.a * k ∧
      shortcutStep^[b.e] (27 * (b.t + 2 ^ b.e * k) - 7) = 27 * (b.c + b.a * k) - 7 := by
  obtain ⟨_, start, finish, low, high⟩ := hb
  refine ⟨sound _ _ _ _ _ low k, ?_⟩
  rw [upper _ _ _ start, upper _ _ _ finish]
  exact sound _ _ _ _ _ high k

theorem merge_steps {b : Block} (hb : Merges b) (k : ℕ) :
    shortcutStep^[b.e] (b.t + 2 ^ b.e * k) = b.c + b.a * k ∧
      shortcutStep^[b.e] (27 * (b.t + 2 ^ b.e * k) - 7) = b.c + b.a * k := by
  obtain ⟨_, start, low, high⟩ := hb
  refine ⟨sound _ _ _ _ _ low k, ?_⟩
  rw [upper _ _ _ start]
  exact sound _ _ _ _ _ high k

/-- After `N` steps the two points `lo k`, `hi k` have the shape with head `c + A * k`. -/
def Chain (lo hi : ℕ → ℕ) (N c A : ℕ) : Prop :=
  ∀ k, shortcutStep^[N] (lo k) = c + A * k ∧ shortcutStep^[N] (hi k) = 27 * (c + A * k) - 7

/-- An odd multiplier reaches every class modulo a power of two. -/
theorem solve {A : ℕ} (odd : A % 2 = 1) (c t e : ℕ) : ∃ k m, c + A * k = t + 2 ^ e * m := by
  obtain ⟨a, rfl⟩ : ∃ a, A = 2 * a + 1 := ⟨A / 2, by omega⟩
  induction e with
  | zero => exact ⟨t, c + 2 * a * t, by ring⟩
  | succ e ih =>
    obtain ⟨k, m, meet⟩ := ih
    rcases Nat.even_or_odd' m with ⟨w, rfl | rfl⟩
    · exact ⟨k, w, by rw [meet, pow_succ]; ring⟩
    · refine ⟨k + 2 ^ e, w + a + 1, ?_⟩
      calc c + (2 * a + 1) * (k + 2 ^ e) = c + (2 * a + 1) * k + (2 * a + 1) * 2 ^ e := by ring
        _ = t + 2 ^ e * (2 * w + 1) + (2 * a + 1) * 2 ^ e := by rw [meet]
        _ = t + 2 ^ (e + 1) * (w + a + 1) := by rw [pow_succ]; ring

/-- One more return block at an explicit meeting of the head with the class of the block.  No
parity condition on the multiplier is needed here. -/
theorem extend_at {lo hi : ℕ → ℕ} {N c A k0 m : ℕ} (chain : Chain lo hi N c A) {b : Block}
    (hb : Returns b) (meet : c + A * k0 = b.t + 2 ^ b.e * m) :
    Chain (fun j => lo (k0 + 2 ^ b.e * j)) (fun j => hi (k0 + 2 ^ b.e * j)) (b.e + N)
      (b.c + b.a * m) (b.a * A) := by
  intro j
  obtain ⟨low, high⟩ := chain (k0 + 2 ^ b.e * j)
  have place : c + A * (k0 + 2 ^ b.e * j) = b.t + 2 ^ b.e * (m + A * j) := by
    calc c + A * (k0 + 2 ^ b.e * j) = c + A * k0 + 2 ^ b.e * (A * j) := by ring
      _ = b.t + 2 ^ b.e * (m + A * j) := by rw [meet]; ring
  obtain ⟨low2, high2⟩ := return_steps hb (m + A * j)
  have head : b.c + b.a * (m + A * j) = b.c + b.a * m + b.a * A * j := by ring
  beta_reduce
  have split : ∀ y, shortcutStep^[b.e + N] y = shortcutStep^[b.e] (shortcutStep^[N] y) :=
    fun y => Function.iterate_add_apply _ _ _ y
  rw [split, split, low, high, place, low2, high2, head]
  exact ⟨rfl, rfl⟩

theorem extend {lo hi : ℕ → ℕ} {N c A : ℕ} (odd : A % 2 = 1) (chain : Chain lo hi N c A)
    {b : Block} (hb : Returns b) :
    ∃ k0 c', Chain (fun j => lo (k0 + 2 ^ b.e * j)) (fun j => hi (k0 + 2 ^ b.e * j)) (b.e + N)
      c' (b.a * A) := by
  obtain ⟨k0, m, meet⟩ := solve odd c b.t b.e
  exact ⟨k0, _, extend_at chain hb meet⟩

/-- Total number of steps of a list of blocks. -/
def span : List Block → ℕ
  | [] => 0
  | b :: L => b.e + span L

/-- Product of the multipliers of a list of blocks. -/
def gain : List Block → ℕ
  | [] => 1
  | b :: L => gain L * b.a

/-- Every finite list of return blocks, in the given order, is realised on one full progression
with stride `2 ^ span L`. -/
theorem word : ∀ (L : List Block), (∀ b ∈ L, Returns b) → ∀ (lo hi : ℕ → ℕ) (N c A : ℕ),
    A % 2 = 1 → Chain lo hi N c A →
    ∃ k0 c', Chain (fun j => lo (k0 + 2 ^ span L * j)) (fun j => hi (k0 + 2 ^ span L * j))
      (span L + N) c' (gain L * A) := by
  intro L
  induction L with
  | nil =>
    intro _ lo hi N c A _ chain
    refine ⟨0, c, fun j => ?_⟩
    have same := chain j
    simpa [span, gain] using same
  | cons b L ih =>
    intro valid lo hi N c A odd chain
    obtain ⟨k0, c1, chain1⟩ := extend odd chain (valid b List.mem_cons_self)
    have odd1 : b.a * A % 2 = 1 := by
      rw [Nat.mul_mod, (valid b List.mem_cons_self).1, odd]
    obtain ⟨k1, c2, chain2⟩ :=
      ih (fun x hx => valid x (List.mem_cons_of_mem _ hx)) _ _ _ _ _ odd1 chain1
    refine ⟨k0 + 2 ^ b.e * k1, c2, fun j => ?_⟩
    have same := chain2 j
    have argument : k0 + 2 ^ b.e * (k1 + 2 ^ span L * j) =
        k0 + 2 ^ b.e * k1 + 2 ^ span (b :: L) * j := by
      simp only [span]; rw [pow_add]; ring
    have clock : span L + (b.e + N) = span (b :: L) + N := by simp only [span]; omega
    have multiplier : gain L * (b.a * A) = gain (b :: L) * A := by simp only [gain]; ring
    beta_reduce at same ⊢
    rw [argument, clock, multiplier] at same
    exact same

/-- A list of return blocks followed by one merge block: the two points meet. -/
theorem word_merge {L : List Block} (valid : ∀ b ∈ L, Returns b) {q : Block} (hq : Merges q)
    {lo hi : ℕ → ℕ} {N c A : ℕ} (odd : A % 2 = 1) (chain : Chain lo hi N c A) :
    ∃ k0, ∀ j, shortcutStep^[q.e + (span L + N)] (lo (k0 + 2 ^ (span L + q.e) * j)) =
      shortcutStep^[q.e + (span L + N)] (hi (k0 + 2 ^ (span L + q.e) * j)) := by
  obtain ⟨k0, c1, chain1⟩ := word L valid lo hi N c A odd chain
  have odd1 : gain L * A % 2 = 1 := by
    have each : ∀ (M : List Block), (∀ b ∈ M, Returns b) → gain M % 2 = 1 := by
      intro M
      induction M with
      | nil => intro _; rfl
      | cons b M ih =>
        intro all
        simp only [gain]
        rw [Nat.mul_mod, ih (fun x hx => all x (List.mem_cons_of_mem _ hx)),
          (all b List.mem_cons_self).1]
    rw [Nat.mul_mod, each L valid, odd]
  obtain ⟨k1, m, meet⟩ := solve odd1 c1 q.t q.e
  refine ⟨k0 + 2 ^ span L * k1, fun j => ?_⟩
  obtain ⟨low, high⟩ := chain1 (k1 + 2 ^ q.e * j)
  have argument : k0 + 2 ^ span L * (k1 + 2 ^ q.e * j) =
      k0 + 2 ^ span L * k1 + 2 ^ (span L + q.e) * j := by
    rw [pow_add]; ring
  have place : c1 + gain L * A * (k1 + 2 ^ q.e * j) = q.t + 2 ^ q.e * (m + gain L * A * j) := by
    calc c1 + gain L * A * (k1 + 2 ^ q.e * j)
        = c1 + gain L * A * k1 + 2 ^ q.e * (gain L * A * j) := by ring
      _ = q.t + 2 ^ q.e * (m + gain L * A * j) := by rw [meet]; ring
  obtain ⟨low2, high2⟩ := merge_steps hq (m + gain L * A * j)
  beta_reduce at low high
  rw [argument] at low high
  have split : ∀ y, shortcutStep^[q.e + (span L + N)] y =
      shortcutStep^[q.e] (shortcutStep^[span L + N] y) :=
    fun y => Function.iterate_add_apply _ _ _ y
  rw [split, split, low, high, place, low2, high2]

/-- An invariant predicate does not change along original steps. -/
theorem invariant_iterate {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (n x : ℕ) :
    P x ↔ P (shortcutStep^[n] x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact (inv x).trans (ih _)

/-- The Three Rows grid after its first block: `u = 5 + 64 * j`, twelve steps. -/
theorem three_base : Chain (fun j => 82 + 576 * (5 + 64 * j))
    (fun j => 9 * (82 + 576 * (5 + 64 * j)) - 1) 12 176 2187 := by
  intro j
  have low := sound 12 2962 36864 176 2187 (by decide +kernel) j
  have high := sound 12 26657 331776 4745 59049 (by decide +kernel) j
  have a : 82 + 576 * (5 + 64 * j) = 2962 + 36864 * j := by omega
  have b : 9 * (82 + 576 * (5 + 64 * j)) - 1 = 26657 + 331776 * j := by omega
  have d : 27 * (176 + 2187 * j) - 7 = 4745 + 59049 * j := by omega
  beta_reduce
  rw [b, a, d]
  exact ⟨low, high⟩

/-- The Sparse grid after its first block: `v = 247 + 256 * j`, twelve steps. -/
theorem sparse_base : Chain (fun j => 10 + 144 * (247 + 256 * j))
    (fun j => 9 * (10 + 144 * (247 + 256 * j)) - 1) 12 2111 2187 := by
  intro j
  have low := sound 12 35578 36864 2111 2187 (by decide +kernel) j
  have high := sound 12 320201 331776 56990 59049 (by decide +kernel) j
  have a : 10 + 144 * (247 + 256 * j) = 35578 + 36864 * j := by omega
  have b : 9 * (10 + 144 * (247 + 256 * j)) - 1 = 320201 + 331776 * j := by omega
  have d : 27 * (2111 + 2187 * j) - 7 = 56990 + 59049 * j := by omega
  beta_reduce
  rw [b, a, d]
  exact ⟨low, high⟩

/-- The buyer `82 + 576 * u`. -/
abbrev threeBuyer (u : ℕ) : ℕ := 82 + 576 * u

/-- The buyer `10 + 144 * v`. -/
abbrev sparseBuyer (v : ℕ) : ℕ := 10 + 144 * v

/-- Original comparison on the Three Rows grid after the first block and any further list of
return blocks: on `u = 5 + 64 * (k0 + 2 ^ span L * j)` the original statement at the buyer is
equivalent to the shape statement at the head `c + gain L * 2187 * j`. -/
theorem three_comparison (L : List Block) (inside : ∀ b ∈ L, b ∈ returns) :
    ∃ k0 c, ∀ (j : ℕ) {P : ℕ → Prop}, (∀ x, P x ↔ P (shortcutStep x)) →
      ((P (threeBuyer (5 + 64 * (k0 + 2 ^ span L * j))) ↔
          P (9 * threeBuyer (5 + 64 * (k0 + 2 ^ span L * j)) - 1)) ↔
        (P (c + gain L * 2187 * j) ↔ P (27 * (c + gain L * 2187 * j) - 7))) := by
  obtain ⟨k0, c, chain⟩ := word L (fun b hb => returns_checked b (inside b hb)) _ _ _ _ _
    (by decide) three_base
  refine ⟨k0, c, fun j P inv => ?_⟩
  obtain ⟨low, high⟩ := chain j
  beta_reduce at low high
  have l := invariant_iterate inv (span L + 12) (threeBuyer (5 + 64 * (k0 + 2 ^ span L * j)))
  have h := invariant_iterate inv (span L + 12)
    (9 * threeBuyer (5 + 64 * (k0 + 2 ^ span L * j)) - 1)
  rw [low] at l
  rw [high] at h
  exact ⟨fun q => l.symm.trans (q.trans h), fun q => l.trans (q.trans h.symm)⟩

/-- The original statement on the Three Rows grid, for every list of return blocks closed by a
merge block, on a full progression of `u`. -/
theorem three_merge (L : List Block) (inside : ∀ b ∈ L, b ∈ returns) (q : Block)
    (hq : q ∈ merges) :
    ∃ k0, ∀ (j : ℕ) {P : ℕ → Prop}, (∀ x, P x ↔ P (shortcutStep x)) →
      (P (threeBuyer (5 + 64 * (k0 + 2 ^ (span L + q.e) * j))) ↔
        P (9 * threeBuyer (5 + 64 * (k0 + 2 ^ (span L + q.e) * j)) - 1)) := by
  obtain ⟨k0, meet⟩ := word_merge (fun b hb => returns_checked b (inside b hb))
    (merges_checked q hq) (by decide) three_base
  refine ⟨k0, fun j P inv => ?_⟩
  have same := meet j
  beta_reduce at same
  have l := invariant_iterate inv (q.e + (span L + 12))
    (threeBuyer (5 + 64 * (k0 + 2 ^ (span L + q.e) * j)))
  have h := invariant_iterate inv (q.e + (span L + 12))
    (9 * threeBuyer (5 + 64 * (k0 + 2 ^ (span L + q.e) * j)) - 1)
  rw [same] at l
  exact l.trans h.symm

/-- Original comparison on the Sparse grid, as `three_comparison`. -/
theorem sparse_comparison (L : List Block) (inside : ∀ b ∈ L, b ∈ returns) :
    ∃ k0 c, ∀ (j : ℕ) {P : ℕ → Prop}, (∀ x, P x ↔ P (shortcutStep x)) →
      ((P (sparseBuyer (247 + 256 * (k0 + 2 ^ span L * j))) ↔
          P (9 * sparseBuyer (247 + 256 * (k0 + 2 ^ span L * j)) - 1)) ↔
        (P (c + gain L * 2187 * j) ↔ P (27 * (c + gain L * 2187 * j) - 7))) := by
  obtain ⟨k0, c, chain⟩ := word L (fun b hb => returns_checked b (inside b hb)) _ _ _ _ _
    (by decide) sparse_base
  refine ⟨k0, c, fun j P inv => ?_⟩
  obtain ⟨low, high⟩ := chain j
  beta_reduce at low high
  have l := invariant_iterate inv (span L + 12) (sparseBuyer (247 + 256 * (k0 + 2 ^ span L * j)))
  have h := invariant_iterate inv (span L + 12)
    (9 * sparseBuyer (247 + 256 * (k0 + 2 ^ span L * j)) - 1)
  rw [low] at l
  rw [high] at h
  exact ⟨fun q => l.symm.trans (q.trans h), fun q => l.trans (q.trans h.symm)⟩

/-- The original statement on the Sparse grid, as `three_merge`. -/
theorem sparse_merge (L : List Block) (inside : ∀ b ∈ L, b ∈ returns) (q : Block)
    (hq : q ∈ merges) :
    ∃ k0, ∀ (j : ℕ) {P : ℕ → Prop}, (∀ x, P x ↔ P (shortcutStep x)) →
      (P (sparseBuyer (247 + 256 * (k0 + 2 ^ (span L + q.e) * j))) ↔
        P (9 * sparseBuyer (247 + 256 * (k0 + 2 ^ (span L + q.e) * j)) - 1)) := by
  obtain ⟨k0, meet⟩ := word_merge (fun b hb => returns_checked b (inside b hb))
    (merges_checked q hq) (by decide) sparse_base
  refine ⟨k0, fun j P inv => ?_⟩
  have same := meet j
  beta_reduce at same
  have l := invariant_iterate inv (q.e + (span L + 12))
    (sparseBuyer (247 + 256 * (k0 + 2 ^ (span L + q.e) * j)))
  have h := invariant_iterate inv (q.e + (span L + 12))
    (9 * sparseBuyer (247 + 256 * (k0 + 2 ^ (span L + q.e) * j)) - 1)
  rw [same] at l
  exact l.trans h.symm

/-- Every number `n` of further returns occurs: `n` copies of the five-step block. -/
theorem every_number (n : ℕ) :
    ∃ L : List Block, L.length = n ∧ (∀ b ∈ L, b ∈ returns) ∧ span L = 5 * n ∧ gain L = 9 ^ n := by
  refine ⟨List.replicate n ⟨5, 17, 5, 9⟩, List.length_replicate, ?_, ?_, ?_⟩
  · intro b hb
    rw [List.eq_of_mem_replicate hb]
    decide
  · induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ]; simp only [span]; rw [ih]; omega
  · induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ]; simp only [gain]; rw [ih, pow_succ]

/-- Independently computed residue on the three grid: first block, two five-step returns, then the
ten-step merge.  Parameter `41316549 + 2 ^ 26 * j`, 32 steps. -/
theorem control_three (j : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    P (82 + 576 * (41316549 + 67108864 * j)) ↔ P (9 * (82 + 576 * (41316549 + 67108864 * j)) - 1) := by
  have low := sound 32 23798332306 38654705664 8834114 14348907 (by decide +kernel) j
  have high := sound 32 214184990753 347892350976 8834114 14348907 (by decide +kernel) j
  have a : 82 + 576 * (41316549 + 67108864 * j) = 23798332306 + 38654705664 * j := by omega
  have b : 9 * (82 + 576 * (41316549 + 67108864 * j)) - 1 = 214184990753 + 347892350976 * j := by omega
  rw [b, a]
  have l := invariant_iterate inv 32 (23798332306 + 38654705664 * j)
  have h := invariant_iterate inv 32 (214184990753 + 347892350976 * j)
  rw [low] at l
  rw [high] at h
  exact l.trans h.symm

/-- Independently computed residue on the sparse grid: first block, two five-step returns, then the
ten-step merge.  Parameter `8402679 + 2 ^ 28 * j`, 32 steps. -/
theorem control_sparse (j : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    P (10 + 144 * (8402679 + 268435456 * j)) ↔ P (9 * (10 + 144 * (8402679 + 268435456 * j)) - 1) := by
  have low := sound 32 1209985786 38654705664 449156 14348907 (by decide +kernel) j
  have high := sound 32 10889872073 347892350976 449156 14348907 (by decide +kernel) j
  have a : 10 + 144 * (8402679 + 268435456 * j) = 1209985786 + 38654705664 * j := by omega
  have b : 9 * (10 + 144 * (8402679 + 268435456 * j)) - 1 = 10889872073 + 347892350976 * j := by omega
  rw [b, a]
  have l := invariant_iterate inv 32 (1209985786 + 38654705664 * j)
  have h := invariant_iterate inv 32 (10889872073 + 347892350976 * j)
  rw [low] at l
  rw [high] at h
  exact l.trans h.symm

/-- Failing control: the five-step block with its head changed from `5 + 9 * k` to `6 + 9 * k`
is rejected by the check. -/
theorem control_changed_fails : ¬Returns ⟨5, 17, 6, 9⟩ := by decide +kernel

#print axioms three_comparison
#print axioms three_merge
#print axioms sparse_comparison
#print axioms sparse_merge
#print axioms every_number
#print axioms word
#print axioms word_merge
#print axioms extend_at
#print axioms solve
#print axioms returns_checked
#print axioms merges_checked
#print axioms control_three
#print axioms control_sparse
#print axioms control_changed_fails

end CollatzConjecture.HeightOneJointReturn
