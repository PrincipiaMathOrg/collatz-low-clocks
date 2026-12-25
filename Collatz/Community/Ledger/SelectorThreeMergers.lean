import Collatz.Community.Ledger.FirstGateClassificationCore

/- Selector-three branch mergers (lean-514e535195a4), staged arithmetic core.
   Pair (1 + 243u, 2 + 729u) under the shortcut map. NOT established here:
   depth-20 coverage (30.54% / 10125 primitive classes), composition via
   Row314Ray40SmallOdd.support_iff, tariff/fee bounds, or the NewPurchase
   source exclusion. Collatz is not proved. -/

set_option maxHeartbeats 0

namespace CollatzConjecture.SelectorThreeMergers

/-- Shortcut map on naturals. -/
def T (n : ℕ) : ℕ := if n % 2 = 1 then (3 * n + 1) / 2 else n / 2

theorem T_apply (n : ℕ) : T n = if n % 2 = 1 then (3 * n + 1) / 2 else n / 2 := rfl

private theorem step {a b : ℕ} (h : T a = b) : T a = b := h

theorem merger_u6 (s : ℕ) :
    T^[4] (1 + 243 * (6 + 16 * s)) = 821 + 2187 * s ∧
    T^[4] (2 + 729 * (6 + 16 * s)) = 821 + 2187 * s := by
  constructor <;>
    simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq] <;>
    unfold T <;> split_ifs <;> omega

theorem merger_u18 (s : ℕ) :
    T^[5] (1 + 243 * (18 + 32 * s)) = 3692 + 6561 * s ∧
    T^[5] (2 + 729 * (18 + 32 * s)) = 3692 + 6561 * s := by
  constructor <;>
    simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq] <;>
    unfold T <;> split_ifs <;> omega

theorem merger_u8 (s : ℕ) :
    T^[6] (1 + 243 * (8 + 64 * s)) = 821 + 6561 * s ∧
    T^[6] (2 + 729 * (8 + 64 * s)) = 821 + 6561 * s := by
  constructor <;>
    simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq] <;>
    unfold T <;> split_ifs <;> omega

theorem merger_u58 (s : ℕ) :
    T^[6] (1 + 243 * (58 + 64 * s)) = 17840 + 19683 * s ∧
    T^[6] (2 + 729 * (58 + 64 * s)) = 17840 + 19683 * s := by
  constructor <;>
    simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id_eq] <;>
    unfold T <;> split_ifs <;> omega

/-- The four classes above, as equalities of the two arms. -/
theorem arms_meet_u6 (s : ℕ) :
    T^[4] (1 + 243 * (6 + 16 * s)) = T^[4] (2 + 729 * (6 + 16 * s)) := by
  rw [(merger_u6 s).1, (merger_u6 s).2]

theorem arms_meet_u18 (s : ℕ) :
    T^[5] (1 + 243 * (18 + 32 * s)) = T^[5] (2 + 729 * (18 + 32 * s)) := by
  rw [(merger_u18 s).1, (merger_u18 s).2]

theorem arms_meet_u8 (s : ℕ) :
    T^[6] (1 + 243 * (8 + 64 * s)) = T^[6] (2 + 729 * (8 + 64 * s)) := by
  rw [(merger_u8 s).1, (merger_u8 s).2]

theorem arms_meet_u58 (s : ℕ) :
    T^[6] (1 + 243 * (58 + 64 * s)) = T^[6] (2 + 729 * (58 + 64 * s)) := by
  rw [(merger_u58 s).1, (merger_u58 s).2]

/-- A merger persists at every later common clock. -/
theorem merger_persists {a b k m : ℕ} (h : T^[k] a = T^[k] b) :
    T^[k + m] a = T^[k + m] b := by
  have h2 := congrArg (fun x => T^[m] x) h
  simpa [Function.iterate_add_apply, Nat.add_comm k m] using h2

/-- Unequal slopes 2 and 3 cannot agree on a whole subprogression:
    agreement at two distinct parameters is impossible. This is the
    abstract reason unequal-clock whole-subprogression mergers fail. -/
theorem unequal_slope_no_two_agreements {A B s t : ℤ} (hst : s ≠ t)
    (h1 : A + 2 * s = B + 3 * s) (h2 : A + 2 * t = B + 3 * t) : False := by
  have : s = t := by linarith
  exact hst this

/-- Stopping condition arithmetic: q1 = 243u avoids 1 mod 2048 exactly
    when u avoids 59 mod 2048, since 243 * 59 = 14337 = 1 + 7 * 2048 and
    243 is invertible mod 2048. -/
theorem stopping_iff (u : ℕ) :
    (243 * u) % 2048 = 1 ↔ u % 2048 = 59 := by
  constructor <;> intro h <;> omega

end CollatzConjecture.SelectorThreeMergers
