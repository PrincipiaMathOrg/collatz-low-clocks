import Collatz.Community.Ledger.MersenneCrossed52Core

/- Crossed 52 percent Mersenne table, cofactor row
   arithmetic (lean-e357e8803121). The family
   w = 4096 + 32769 * r * 2731^j + 36864 * q satisfies
   w % 9 = 1, and N = 2^(770+54s) * w lies on the
   height-three row N % 576 = 256. NOT established:
   certificates, Q(c(9s)) filtering, cofactor paths.
   Collatz is not proved; remainder released open. -/

namespace MersenneCrossed52Core

theorem w_mod_nine (r j q : ℕ) :
    (4096 + 32769 * r * 2731 ^ j + 36864 * q) % 9 = 1 := by
  have h : 4096 + 32769 * r * 2731 ^ j + 36864 * q =
      1 + 9 * (455 + 3641 * r * 2731 ^ j + 4096 * q) := by ring
  omega

theorem two_pow_mod_576_aux (s : ℕ) : 2 ^ (14 + 54 * s) % 576 = 256 := by
  induction s with
  | zero => norm_num
  | succ s ih =>
    have hstep : 2 ^ (14 + 54 * (s + 1)) = 2 ^ (14 + 54 * s) * 2 ^ 54 := by
      have hexp : 14 + 54 * (s + 1) = (14 + 54 * s) + 54 := by omega
      rw [hexp, pow_add]
    obtain ⟨m, hm⟩ : ∃ m, 2 ^ (14 + 54 * s) = 256 + 576 * m :=
      ⟨2 ^ (14 + 54 * s) / 576, by omega⟩
    rw [hstep, hm]
    have h : (256 + 576 * m) * 2 ^ 54 =
        256 + 576 * (8006399337547548 + m * 2 ^ 54) := by ring
    omega

theorem two_pow_mod_576 (s : ℕ) : 2 ^ (770 + 54 * s) % 576 = 256 := by
  have h : 770 + 54 * s = 14 + 54 * (s + 14) := by omega
  rw [h]
  exact two_pow_mod_576_aux (s + 14)

theorem N_mod_576 (s r j q : ℕ) :
    (2 ^ (770 + 54 * s) * (4096 + 32769 * r * 2731 ^ j + 36864 * q)) % 576 =
      256 := by
  have hw := w_mod_nine r j q
  have ha := two_pow_mod_576 s
  obtain ⟨k, hk⟩ : ∃ k, 4096 + 32769 * r * 2731 ^ j + 36864 * q = 1 + 9 * k :=
    ⟨(4096 + 32769 * r * 2731 ^ j + 36864 * q) / 9, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ (770 + 54 * s) = 256 + 576 * m :=
    ⟨2 ^ (770 + 54 * s) / 576, by omega⟩
  rw [hk, hm]
  have h : (256 + 576 * m) * (1 + 9 * k) =
      256 + 576 * (4 * k + m * (1 + 9 * k)) := by ring
  omega

end MersenneCrossed52Core
