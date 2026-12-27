import Collatz.Community.Ledger.UnequalClockGridCore

/- Unequal-clock grid exclusion, second
   slice (lean-aca38d59d447, section 3 of
   n-4ee0ace044): the word identity. For the
   shortcut map T on integers, every iterate
   satisfies 2^i * T^[i] x = 3^o * x + J for
   some o <= i and 0 <= J <= 3^i - 2^i, by
   induction on i. Combined with the landed
   residual bound, the cleared constant
   3^o c + d J for a grid start x = (A w + c)/d
   is at most d (2 * 3^i - 2^i) in absolute
   value. NOT proved: upper-arm vertex list,
   formal trace F >= -1 analysis, and the
   classification a + b in {E - 1, E};
   explicit remaining inputs. -/

namespace UnequalClockWordCore

/-- Shortcut Collatz map on integers. -/
def T (x : Int) : Int :=
  if Even x then x / 2 else (3 * x + 1) / 2

theorem T_even (k : Int) : T (2 * k) = k := by
  unfold T
  rw [if_pos ⟨k, by ring⟩]
  omega

theorem T_odd (k : Int) :
    T (2 * k + 1) = 3 * k + 2 := by
  unfold T
  rw [if_neg (Int.not_even_iff_odd.mpr ⟨k, rfl⟩)]
  omega

/-- Word identity: `2^i * T^[i] x = 3^o * x + J`
    with `o <= i` and `0 <= J <= 3^i - 2^i`. -/
theorem word_identity (x : Int) (i : Nat) :
    ∃ o J : Nat, o <= i ∧
      (J : Int) <= 3 ^ i - 2 ^ i ∧
      2 ^ i * T^[i] x = 3 ^ o * x + J := by
  induction i with
  | zero =>
      exact ⟨0, 0, le_refl 0, by norm_num, by simp⟩
  | succ i ih =>
      obtain ⟨o, J, ho, hJ, hid⟩ := ih
      rw [Function.iterate_succ_apply']
      rcases Int.even_or_odd (T^[i] x) with he | ho2
      · obtain ⟨k, hk⟩ := he
        refine ⟨o, J, by omega, ?_, ?_⟩
        · have h1 : (3 : Int) ^ i - 2 ^ i
              <= 3 ^ (i + 1) - 2 ^ (i + 1) := by
            have h3 : (3 : Int) ^ i <= 3 ^ (i + 1) :=
              pow_le_pow_right₀ (by norm_num)
                (Nat.le_succ i)
            have h2 : (2 : Int) ^ (i + 1)
                = 2 * 2 ^ i := by rw [pow_succ]; ring
            have h3' : (3 : Int) ^ (i + 1)
                = 3 * 3 ^ i := by rw [pow_succ]; ring
            have hp : (0 : Int) < 2 ^ i := by positivity
            have hq : (0 : Int) < 3 ^ i := by positivity
            have hle : (2 : Int) ^ i <= 3 ^ i :=
              pow_le_pow_left₀ (by norm_num)
                (by norm_num) i
            omega
          exact le_trans hJ h1
        · have hT : T (T^[i] x) = k := by
            rw [hk, show k + k = 2 * k by ring]
            exact T_even k
          rw [hT]
          have h2 : (2 : Int) ^ (i + 1) * k
              = 2 ^ i * (k + k) := by
            rw [pow_succ]; ring
          rw [h2, ← hk]
          exact hid
      · obtain ⟨k, hk⟩ := ho2
        refine ⟨o + 1, 3 * J + 2 ^ i, by omega,
          ?_, ?_⟩
        · have hJ' : (J : Int) <= 3 ^ i - 2 ^ i := hJ
          have hcast : ((3 * J + 2 ^ i : Nat) : Int)
              = 3 * J + 2 ^ i := by push_cast; ring
          rw [hcast]
          have h3' : (3 : Int) ^ (i + 1)
              = 3 * 3 ^ i := by rw [pow_succ]; ring
          have h2' : (2 : Int) ^ (i + 1)
              = 2 * 2 ^ i := by rw [pow_succ]; ring
          omega
        · have hT : T (T^[i] x) = 3 * k + 2 := by
            rw [hk]; exact T_odd k
          rw [hT]
          have hcast : ((3 * J + 2 ^ i : Nat) : Int)
              = 3 * J + 2 ^ i := by push_cast; ring
          rw [hcast]
          have hstep : (2 : Int) ^ (i + 1)
                * (3 * k + 2)
              = 3 * (2 ^ i * (2 * k + 1)) + 2 ^ i := by
            rw [pow_succ]; ring
          rw [hstep, ← hk, hid]
          rw [pow_succ]
          ring

/-- Cleared-constant bound for a grid start:
    with `|c| <= d`, the word identity gives
    `|3^o c + d J| <= d (2 * 3^i - 2^i)`. -/
theorem cleared_residual_bound (x c d : Int)
    (i : Nat) (hd : 0 < d) (hc : |c| <= d) :
    ∃ o J : Nat, o <= i ∧
      2 ^ i * T^[i] x = 3 ^ o * x + J ∧
      |3 ^ o * c + d * J|
        <= d * (2 * 3 ^ i - 2 ^ i) := by
  obtain ⟨o, J, ho, hJ, hid⟩ := word_identity x i
  refine ⟨o, J, ho, hid, ?_⟩
  exact UnequalClockGridCore.residual_bound
    c d J o i hd hc ho (by positivity) hJ

end UnequalClockWordCore
