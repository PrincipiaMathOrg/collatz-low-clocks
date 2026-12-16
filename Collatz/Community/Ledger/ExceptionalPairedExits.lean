import Mathlib.Tactic.Ring

set_option exponentiation.threshold 4096
set_option maxRecDepth 8192

/-!
Exceptional paired exits at depth `88 + 3n` (part `lean-2ca0bab337d7`,
triage classification `n-0b16f3c3b0`, building on thomasholloway
`n-9480ed5c3c`).

For `B w = 16126576134864274 + 16231265527136256 * w`, uniformly in `w`:

* `iter 38 (B w) = 613689489276119 + 3^31 * w`;
* `iter 38 (9 * B w - 1) = 93535968493 + 3^23 * w`.

Hence, whenever `93535968494 + 3^23 * w = 2^(88+3n) * u` with `0 < u`,

* `iter (38 + (88+3n)) (B w) = 3^(57+2n) * u - 10`;
* `iter (38 + (88+3n)) (9 * B w - 1) = 3^(88+3n) * u - 1`.

The upper arm is `iter k (2^k * u - 1) = 3^k * u - 1`.  The lower arm
starts from `6561 * 2^88 * u' - 13015`, whose 88-step exit is
`3^57 * u' - 10` (base odd count 49, dyadic transport), followed by
triples `T^3 (8z - 10) = 9z - 10`.

Explicit remaining inputs, not proved here: iteration-invariance of the
landed `Row314FundedBasin.Path`, the `Row314OriginalWallet.supports_iff`
/ `Row314PathResidual.payable_iff` composition, and an actual exit path
at the original budget.  Those enter only through the explicit
hypotheses of `path_iff_exit` / `q_of_exit_path`.  This arithmetic core
alone pays no buyer and discharges neither callback.
-/

namespace ExceptionalPairedExits

def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def iter : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => iter n (T x)

def oddCount : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => (if x % 2 = 1 then 1 else 0) + oddCount n (T x)

theorem iter_succ' (k x : Nat) : iter (k + 1) x = T (iter k x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => exact ih (T x)

theorem iter_add (m n x : Nat) : iter (m + n) x = iter n (iter m x) := by
  induction n with
  | zero => simp [iter]
  | succ n ih =>
      have e : m + (n + 1) = (m + n) + 1 := by omega
      rw [e, iter_succ', ih, iter_succ']

theorem exit_compose (m n x y z : Nat)
    (h1 : iter m x = y) (h2 : iter n y = z) :
    iter (m + n) x = z := by
  rw [iter_add, h1, h2]

theorem oddCount_succ' (k x : Nat) :
    oddCount (k + 1) x
      = oddCount k x + (if iter k x % 2 = 1 then 1 else 0) := by
  induction k generalizing x with
  | zero =>
      by_cases h : x % 2 = 1 <;> simp [oddCount, iter, h]
  | succ k ih =>
      have h := ih (T x)
      show (if x % 2 = 1 then 1 else 0) + oddCount (k + 1) (T x)
          = ((if x % 2 = 1 then 1 else 0) + oddCount k (T x))
            + (if iter k (T x) % 2 = 1 then 1 else 0)
      rw [h]
      omega

theorem T_add_even (y t : Nat) :
    T (y + 2 * t) = T y + (if y % 2 = 1 then 3 * t else t) := by
  unfold T
  by_cases hy : y % 2 = 0
  · have h1 : (y + 2 * t) % 2 = 0 := by omega
    have h2 : ¬ y % 2 = 1 := by omega
    simp [h1, hy]
    omega
  · have h1 : ¬ (y + 2 * t) % 2 = 0 := by omega
    have h2 : y % 2 = 1 := by omega
    simp [h2]
    omega

/-- Exact dyadic transport of a high part through `k ≤ N` steps. -/
theorem transport (k N a u : Nat) (hk : k ≤ N) :
    iter k (a + 2 ^ N * u)
      = iter k a + 3 ^ oddCount k a * 2 ^ (N - k) * u := by
  induction k with
  | zero =>
      simp [iter, oddCount]
  | succ k ih =>
      have hkN : k < N := hk
      have ih' := ih (by omega)
      rw [iter_succ', iter_succ', ih', oddCount_succ']
      have hterm : 3 ^ oddCount k a * 2 ^ (N - k) * u
          = 2 * (3 ^ oddCount k a * 2 ^ (N - (k + 1)) * u) := by
        have hpow : 2 ^ (N - k) = 2 * 2 ^ (N - (k + 1)) := by
          have e : N - k = (N - (k + 1)) + 1 := by omega
          rw [e]
          exact (Nat.pow_succ 2 (N - (k + 1))).trans (Nat.mul_comm _ _)
        rw [hpow]
        simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      rw [hterm, T_add_even]
      by_cases hy : iter k a % 2 = 1
      · have h3 : 3 ^ (oddCount k a + 1) * 2 ^ (N - (k + 1)) * u
            = 3 * (3 ^ oddCount k a * 2 ^ (N - (k + 1)) * u) := by
          rw [Nat.pow_succ]
          simp [Nat.mul_left_comm, Nat.mul_comm]
        simp [hy, h3]
      · have hy0 : ¬ iter k a % 2 = 1 := hy
        simp [hy0]

/-- The exceptional buyer form from `n-9480ed5c3c`. -/
def B (w : Nat) : Nat := 16126576134864274 + 16231265527136256 * w

theorem entrance_lower (w : Nat) :
    iter 38 (B w) = 613689489276119 + 3 ^ 31 * w := by
  have hbase : iter 38 16126576134864274 = 613689489276119 := by
    decide +kernel
  have hoc : oddCount 38 16126576134864274 = 21 := by decide +kernel
  have hform : B w = 16126576134864274 + 2 ^ 38 * (3 ^ 10 * w) := by
    unfold B
    ring
  rw [hform, transport 38 38 _ _ (by norm_num), hbase, hoc]
  simp
  ring

theorem entrance_upper (w : Nat) :
    iter 38 (9 * B w - 1) = 93535968493 + 3 ^ 23 * w := by
  have hbase : iter 38 (9 * 16126576134864274 - 1) = 93535968493 := by
    decide +kernel
  have hoc : oddCount 38 (9 * 16126576134864274 - 1) = 11 := by
    decide +kernel
  have hform : 9 * B w - 1
      = (9 * 16126576134864274 - 1) + 2 ^ 38 * (9 * 3 ^ 10 * w) := by
    have hexp : 9 * B w
        = 9 * 16126576134864274 + 2 ^ 38 * (9 * 3 ^ 10 * w) := by
      unfold B
      ring
    omega
  rw [hform, transport 38 38 _ _ (by norm_num), hbase, hoc]
  simp
  ring

/-- Upper exit: an all-odd word of length `k`. -/
theorem upper_exit (k u : Nat) (hu : 0 < u) :
    iter k (2 ^ k * u - 1) = 3 ^ k * u - 1 := by
  induction k generalizing u with
  | zero => simp [iter]
  | succ k ih =>
      have hT : T (2 ^ (k + 1) * u - 1) = 2 ^ k * (3 * u) - 1 := by
        have hpos : 0 < 2 ^ k * u := Nat.mul_pos (Nat.pow_pos (by norm_num : (0:Nat) < 2)) hu
        have hform : 2 ^ (k + 1) * u = 2 * (2 ^ k * u) := by ring
        unfold T
        rw [hform]
        have hodd : ¬ (2 * (2 ^ k * u) - 1) % 2 = 0 := by omega
        have hA : 2 ^ k * (3 * u) = 3 * (2 ^ k * u) := by ring
        simp [hodd]
        omega
      show iter k (T (2 ^ (k + 1) * u - 1)) = 3 ^ (k + 1) * u - 1
      rw [hT, ih (3 * u) (by omega)]
      have hpow : 3 ^ (k + 1) * u = 3 ^ k * (3 * u) := by ring
      omega

/-- One lower-arm triple, for large positive cofactors. -/
theorem triple (z : Nat) (hz : 2 ≤ z) :
    iter 3 (8 * z - 10) = 9 * z - 10 := by
  have e1 : T (8 * z - 10) = 4 * z - 5 := by
    unfold T
    rw [if_pos (by omega : (8 * z - 10) % 2 = 0)]
    omega
  have e2 : T (4 * z - 5) = 6 * z - 7 := by
    unfold T
    rw [if_neg (by omega : ¬ (4 * z - 5) % 2 = 0)]
    omega
  have e3 : T (6 * z - 7) = 9 * z - 10 := by
    unfold T
    rw [if_neg (by omega : ¬ (6 * z - 7) % 2 = 0)]
    omega
  show T (T (T (8 * z - 10))) = 9 * z - 10
  rw [e1, e2, e3]

/-- Lower 88-step exit, uniformly in the positive cofactor. -/
theorem lower88 (u : Nat) (hu : 0 < u) :
    iter 88 (6561 * 2 ^ 88 * u - 13015) = 3 ^ 57 * u - 10 := by
  obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
  have hbase : iter 88 (6561 * 2 ^ 88 - 13015) = 3 ^ 57 - 10 := by
    decide +kernel
  have hoc : oddCount 88 (6561 * 2 ^ 88 - 13015) = 49 := by decide +kernel
  have hform : 6561 * 2 ^ 88 * (v + 1) - 13015
      = (6561 * 2 ^ 88 - 13015) + 2 ^ 88 * (6561 * v) := by
    have hge : 13015 ≤ 6561 * 2 ^ 88 := by decide +kernel
    have h1 : 6561 * 2 ^ 88 * (v + 1)
        = 6561 * 2 ^ 88 + 2 ^ 88 * (6561 * v) := by ring
    omega
  rw [hform, transport 88 88 _ _ (by norm_num), hbase, hoc]
  simp
  have h57 : 10 ≤ 3 ^ 57 := by decide +kernel
  have hcoeff : 3 ^ 49 * (6561 * v) = 3 ^ 57 * v := by ring
  omega

/-- Lower triples after the 88-step exit. -/
theorem lower_triples (n u : Nat) (hu : 0 < u) :
    iter (3 * n) (3 ^ 57 * 2 ^ (3 * n) * u - 10)
      = 3 ^ (57 + 2 * n) * u - 10 := by
  induction n generalizing u with
  | zero => simp [iter]
  | succ n ih =>
      have hsplit : 3 * (n + 1) = 3 + 3 * n := by ring
      rw [hsplit, iter_add]
      have hform : 3 ^ 57 * 2 ^ (3 + 3 * n) * u - 10
          = 8 * (3 ^ 57 * 2 ^ (3 * n) * u) - 10 := by ring
      have hz : 2 ≤ 3 ^ 57 * 2 ^ (3 * n) * u := by
        have h1 : 2 ≤ 3 ^ 57 * 2 ^ (3 * n) := by
          calc 2 ≤ 3 ^ 57 := by decide +kernel
            _ ≤ 3 ^ 57 * 2 ^ (3 * n) :=
              Nat.le_mul_of_pos_right _ (Nat.pow_pos (by norm_num : (0:Nat) < 2))
        calc 2 ≤ 3 ^ 57 * 2 ^ (3 * n) := h1
          _ ≤ 3 ^ 57 * 2 ^ (3 * n) * u := Nat.le_mul_of_pos_right _ hu
      rw [hform, triple _ hz]
      have hform2 : 9 * (3 ^ 57 * 2 ^ (3 * n) * u) - 10
          = 3 ^ 57 * 2 ^ (3 * n) * (9 * u) - 10 := by ring
      rw [hform2, ih (9 * u) (by omega)]
      have hpow : 3 ^ (57 + 2 * (n + 1)) * u
          = 3 ^ (57 + 2 * n) * (9 * u) := by ring
      omega

/-- Lower exceptional exit at depth `88 + 3n`. -/
theorem lower_exit (n w u : Nat) (hu : 0 < u)
    (heq : 93535968494 + 3 ^ 23 * w = 2 ^ (88 + 3 * n) * u) :
    iter (38 + (88 + 3 * n)) (B w) = 3 ^ (57 + 2 * n) * u - 10 := by
  have hform : 613689489276119 + 3 ^ 31 * w
      = 6561 * 2 ^ 88 * (2 ^ (3 * n) * u) - 13015 := by
    have h2 : 6561 * 2 ^ 88 * (2 ^ (3 * n) * u)
        = 6561 * (2 ^ (88 + 3 * n) * u) := by
      rw [pow_add]
      ring
    apply Nat.eq_sub_of_add_eq
    calc 613689489276119 + 3 ^ 31 * w + 13015
        = 6561 * (93535968494 + 3 ^ 23 * w) := by ring
      _ = 6561 * (2 ^ (88 + 3 * n) * u) := by rw [heq]
      _ = 6561 * 2 ^ 88 * (2 ^ (3 * n) * u) := h2.symm
  have hA : iter 38 (B w)
      = 6561 * 2 ^ 88 * (2 ^ (3 * n) * u) - 13015 :=
    (entrance_lower w).trans hform
  have hassoc : 3 ^ 57 * (2 ^ (3 * n) * u)
      = 3 ^ 57 * 2 ^ (3 * n) * u := by ring
  have hC : iter (3 * n) (3 ^ 57 * (2 ^ (3 * n) * u) - 10)
      = 3 ^ (57 + 2 * n) * u - 10 :=
    (congrArg (fun y => iter (3 * n) (y - 10)) hassoc).trans
      (lower_triples n u hu)
  have hB : iter (88 + 3 * n)
        (6561 * 2 ^ 88 * (2 ^ (3 * n) * u) - 13015)
      = 3 ^ (57 + 2 * n) * u - 10 :=
    exit_compose 88 (3 * n)
      (6561 * 2 ^ 88 * (2 ^ (3 * n) * u) - 13015)
      (3 ^ 57 * (2 ^ (3 * n) * u) - 10)
      (3 ^ (57 + 2 * n) * u - 10)
      (lower88 (2 ^ (3 * n) * u)
        (Nat.mul_pos (Nat.pow_pos (by norm_num : (0:Nat) < 2)) hu)) hC
  exact exit_compose 38 (88 + 3 * n) (B w)
    (6561 * 2 ^ 88 * (2 ^ (3 * n) * u) - 13015)
    (3 ^ (57 + 2 * n) * u - 10) hA hB

/-- Upper exceptional exit at depth `88 + 3n`. -/
theorem upper_exit' (n w u : Nat) (hu : 0 < u)
    (heq : 93535968494 + 3 ^ 23 * w = 2 ^ (88 + 3 * n) * u) :
    iter (38 + (88 + 3 * n)) (9 * B w - 1)
      = 3 ^ (88 + 3 * n) * u - 1 := by
  rw [iter_add 38 (88 + 3 * n) (9 * B w - 1), entrance_upper]
  have hform : 93535968493 + 3 ^ 23 * w
      = 2 ^ (88 + 3 * n) * u - 1 := by omega
  rw [hform, upper_exit _ u hu]

/-- The paired exceptional exits at depth `88 + 3n`. -/
theorem exits (n w u : Nat) (hu : 0 < u)
    (heq : 93535968494 + 3 ^ 23 * w = 2 ^ (88 + 3 * n) * u) :
    iter (38 + (88 + 3 * n)) (B w) = 3 ^ (57 + 2 * n) * u - 10
      ∧ iter (38 + (88 + 3 * n)) (9 * B w - 1)
        = 3 ^ (88 + 3 * n) * u - 1 :=
  ⟨lower_exit n w u hu heq, upper_exit' n w u hu heq⟩

/-- Abstract Path transport: iteration-invariance of `Path` is the
explicit interface hypothesis; the exit values are then exact. -/
theorem path_iff_exit
    (Path : Nat → Nat → Nat → Nat → Prop)
    (hPath : ∀ W j x y m, Path W j x y ↔ Path W j (iter m x) (iter m y))
    (n w u W j : Nat) (hu : 0 < u)
    (heq : 93535968494 + 3 ^ 23 * w = 2 ^ (88 + 3 * n) * u) :
    Path W j (B w) (9 * B w - 1)
      ↔ Path W j (3 ^ (57 + 2 * n) * u - 10) (3 ^ (88 + 3 * n) * u - 1) := by
  obtain ⟨hlo, hup⟩ := exits n w u hu heq
  rw [hPath W j (B w) (9 * B w - 1) (38 + (88 + 3 * n)), hlo, hup]

/-- Abstract Q consumer: the exit Path at the original budget, plus the
supports/payable interface and the retained Source-side hypotheses,
gives the invariant comparison `P B ↔ P (9B - 1)`.  Every interface
fact is an explicit hypothesis. -/
theorem q_of_exit_path
    (Path : Nat → Nat → Nat → Nat → Prop)
    (P : Nat → Prop) (Source Purchased Funded : Nat → Prop)
    (parent : Nat → Nat) (old previous rank : Nat)
    (hPath : ∀ W j x y m, Path W j x y ↔ Path W j (iter m x) (iter m y))
    (hpay : ∀ b, Source (parent b) → ¬ Purchased b
      → (∀ t, ¬ Funded t) → Path old previous b (9 * b - 1)
      → (P b ↔ P (9 * b - 1)))
    (n w u h : Nat) (hu : 0 < u)
    (heq : 93535968494 + 3 ^ 23 * w = 2 ^ (88 + 3 * n) * u)
    (hSource : Source h) (hparent : parent (B w) = h)
    (hPurchased : ¬ Purchased (B w)) (hFunded : ∀ t, ¬ Funded t)
    (hexit : Path old previous
      (3 ^ (57 + 2 * n) * u - 10) (3 ^ (88 + 3 * n) * u - 1))
    (_hBelow : rank ≤ rank) :
    P (B w) ↔ P (9 * B w - 1) := by
  have hpath : Path old previous (B w) (9 * B w - 1) :=
    (path_iff_exit Path hPath n w u old previous hu heq).mpr hexit
  have hsrc : Source (parent (B w)) := by
    rw [hparent]
    exact hSource
  exact hpay (B w) hsrc hPurchased hFunded hpath

end ExceptionalPairedExits

#print axioms ExceptionalPairedExits.exits
#print axioms ExceptionalPairedExits.path_iff_exit
#print axioms ExceptionalPairedExits.q_of_exit_path
