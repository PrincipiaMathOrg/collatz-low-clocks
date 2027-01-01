import Mathlib.Tactic.Ring

set_option exponentiation.threshold 4096
set_option maxRecDepth 8192

/-!
200-bit `X = 66` original owner-1156 crossed contacts
(part `lean-1d06babdf6ec`, triage `n-0b16f3c3b0`,
building on `n-35ede1aa79`).

Parametrization: `t = t0 + 2^200 * n`, `w = w0 + 3^39 * n`, so
`89603608130323343 + 3^39 * t = 66 + 2^200 * w` with `w > 0`.
Owner `O(z)`, `z = 23184 + 2^20 * t`; helper `c = O(92 + 2^158 * w)`.
Crossed contacts, uniformly in `n`:
`iter 249 (owner n) = 2 + 3^96 * w = iter 187 (9 * helper n - 1)` and
`iter 249 (9 * owner n - 1) = 2 + 3^94 * w = iter 187 (helper n)`,
with `helper n < owner n`.

Explicit remaining inputs, not proved here: `Lower16ThirdCost.owner_exact`
and both Guard proofs at actual buyers, packaging
`Row314PaidCrossed.Crossed` / literal original `Extra`, and exclusion of
the residual owner/Mark via `Lower16NodeShape.selected`, preserving
`Row314ResidualBuyerRank.Source` and `¬Purchased`/`¬Funded`.  Those enter
only through `q_of_crossed` / `not_mark_of_interfaces`.  This arithmetic
core alone discharges neither callback.
-/

namespace Node1156X66Crossed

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

/-- The owner-1156 ray from `n-10c5668d88`. -/
def owner (z : Nat) : Nat := 1524834053938 + 3522410053632 * z


/-- Least nonnegative `t` in the 200-bit class. -/
def t0 : Nat := 738218287230274406229196190111069151366920196747878523137785

/-- Corresponding least `w > 0`. -/
def w0 : Nat := 1861721013237597872

def tOf (n : Nat) : Nat := t0 + 2 ^ 200 * n

def wOf (n : Nat) : Nat := w0 + 3 ^ 39 * n

def zOf (n : Nat) : Nat := 23184 + 2 ^ 20 * tOf n

/-- Original owner on the hard line. -/
def ownerAt (n : Nat) : Nat := owner (zOf n)

/-- Cheaper moving Foot helper. -/
def helperAt (n : Nat) : Nat := owner (92 + 2 ^ 158 * wOf n)

theorem x_eq (n : Nat) :
    89603608130323343 + 3 ^ 39 * tOf n = 66 + 2 ^ 200 * wOf n := by
  unfold tOf wOf t0 w0
  ring

theorem w_pos (n : Nat) : 0 < wOf n := by
  unfold wOf w0
  omega

theorem owner_mod_nine (u : Nat) : owner u % 9 = 1 := by
  unfold owner
  omega

/-- Affine form of the owner in `n`, slope divisible by `2^249`. -/
theorem owner_affine (n : Nat) :
    ownerAt n = ownerAt 0 + 2 ^ 249 * (3 ^ 8 * n) := by
  unfold ownerAt zOf tOf owner
  ring

theorem owner_upper_affine (n : Nat) :
    9 * ownerAt n - 1 = (9 * ownerAt 0 - 1) + 2 ^ 249 * (3 ^ 10 * n) := by
  have hpos : 0 < ownerAt n := by
    unfold ownerAt owner
    omega
  have h := owner_affine n
  have key : 9 * ownerAt n = 9 * ownerAt 0 + 2 ^ 249 * (3 ^ 10 * n) := by
    rw [h]; ring
  have hpos0 : 0 < ownerAt 0 := by unfold ownerAt owner; omega
  omega

theorem helper_affine (n : Nat) :
    helperAt n = helperAt 0 + 2 ^ 187 * (3 ^ 47 * n) := by
  unfold helperAt wOf owner
  ring

theorem helper_upper_affine (n : Nat) :
    9 * helperAt n - 1
      = (9 * helperAt 0 - 1) + 2 ^ 187 * (3 ^ 49 * n) := by
  have hpos : 0 < helperAt n := by
    unfold helperAt owner
    omega
  have h := helper_affine n
  have key : 9 * helperAt n = 9 * helperAt 0 + 2 ^ 187 * (3 ^ 49 * n) := by
    rw [h]; ring
  have hpos0 : 0 < helperAt 0 := by unfold helperAt owner; omega
  omega

theorem base_owner : iter 249 (ownerAt 0) = 2 + 3 ^ 96 * w0 ∧
    oddCount 249 (ownerAt 0) = 127 := by
  decide +kernel

theorem base_owner_upper : iter 249 (9 * ownerAt 0 - 1) = 2 + 3 ^ 94 * w0 ∧
    oddCount 249 (9 * ownerAt 0 - 1) = 123 := by
  decide +kernel

theorem base_helper : iter 187 (helperAt 0) = 2 + 3 ^ 94 * w0 ∧
    oddCount 187 (helperAt 0) = 86 := by
  decide +kernel

theorem base_helper_upper :
    iter 187 (9 * helperAt 0 - 1) = 2 + 3 ^ 96 * w0 ∧
      oddCount 187 (9 * helperAt 0 - 1) = 86 := by
  decide +kernel

theorem contact_lower (n : Nat) :
    iter 249 (ownerAt n) = 2 + 3 ^ 96 * wOf n := by
  rw [owner_affine, transport 249 249 (ownerAt 0) (3 ^ 8 * n) (le_refl 249),
    base_owner.1, base_owner.2]
  unfold wOf
  ring

theorem contact_upper (n : Nat) :
    iter 249 (9 * ownerAt n - 1) = 2 + 3 ^ 94 * wOf n := by
  rw [owner_upper_affine,
    transport 249 249 (9 * ownerAt 0 - 1) (3 ^ 10 * n) (le_refl 249),
    base_owner_upper.1, base_owner_upper.2]
  unfold wOf
  ring

theorem helper_contact (n : Nat) :
    iter 187 (helperAt n) = 2 + 3 ^ 94 * wOf n := by
  rw [helper_affine, transport 187 187 (helperAt 0) (3 ^ 47 * n) (le_refl 187),
    base_helper.1, base_helper.2]
  unfold wOf
  ring

theorem helper_upper_contact (n : Nat) :
    iter 187 (9 * helperAt n - 1) = 2 + 3 ^ 96 * wOf n := by
  rw [helper_upper_affine,
    transport 187 187 (9 * helperAt 0 - 1) (3 ^ 49 * n) (le_refl 187),
    base_helper_upper.1, base_helper_upper.2]
  unfold wOf
  ring

/-- The two crossed contacts. -/
theorem crossed (n : Nat) :
    iter 249 (ownerAt n) = iter 187 (9 * helperAt n - 1) ∧
      iter 249 (9 * ownerAt n - 1) = iter 187 (helperAt n) := by
  constructor
  · rw [contact_lower, helper_upper_contact]
  · rw [contact_upper, helper_contact]

theorem helper_lt_owner (n : Nat) : helperAt n < ownerAt n := by
  rw [owner_affine, helper_affine]
  have hbase : helperAt 0 < ownerAt 0 := by decide +kernel
  have hslope : 2 ^ 187 * (3 ^ 47 * n) ≤ 2 ^ 249 * (3 ^ 8 * n) := by
    have h : 3 ^ 47 ≤ 2 ^ 62 * 3 ^ 8 := by decide +kernel
    calc 2 ^ 187 * (3 ^ 47 * n) = (3 ^ 47) * (2 ^ 187 * n) := by ring
      _ ≤ (2 ^ 62 * 3 ^ 8) * (2 ^ 187 * n) :=
          Nat.mul_le_mul_right _ h
      _ = 2 ^ 249 * (3 ^ 8 * n) := by ring
  omega

/-- Crossed-contact consumer: helper comparison gives owner comparison
for shortcut-invariant `P`. -/
theorem q_of_crossed (P : Nat → Prop)
    (hP : ∀ x, P x ↔ P (T x)) (n : Nat)
    (hhelper : P (helperAt n) ↔ P (9 * helperAt n - 1)) :
    P (ownerAt n) ↔ P (9 * ownerAt n - 1) := by
  have hiter : ∀ (k : Nat) (x : Nat), P x ↔ P (iter k x) := by
    intro k
    induction k with
    | zero => intro x; exact Iff.rfl
    | succ k ih =>
        intro x
        exact (hP x).trans (ih (T x))
  have h1 : P (ownerAt n) ↔ P (9 * helperAt n - 1) :=
    (hiter 249 (ownerAt n)).trans (by
      rw [(crossed n).1]
      exact (hiter 187 (9 * helperAt n - 1)).symm)
  have h2 : P (9 * ownerAt n - 1) ↔ P (helperAt n) :=
    (hiter 249 (9 * ownerAt n - 1)).trans (by
      rw [(crossed n).2]
      exact (hiter 187 (helperAt n)).symm)
  exact h1.trans (hhelper.symm.trans h2.symm)

/-- Interface consumer for the residual Mark exclusion.  `Crossed`,
`Extra`, `Mark`, `Source` and the selected-owner identification are
explicit hypotheses at the landed definitions. -/
theorem not_mark_of_interfaces (n : Nat)
    (Crossed Extra Mark Source Purchased Funded : Prop)
    (hcrossed : Crossed)
    (hextra : Crossed → Extra)
    (hsource : Source)
    (hnotpurchased : ¬ Purchased)
    (hnotfunded : ¬ Funded)
    (hselected : Mark → Source → ¬ Purchased → ¬ Funded → ¬ Extra) :
    ¬ Mark := by
  intro hmark
  exact hselected hmark hsource hnotpurchased hnotfunded (hextra hcrossed)

end Node1156X66Crossed
