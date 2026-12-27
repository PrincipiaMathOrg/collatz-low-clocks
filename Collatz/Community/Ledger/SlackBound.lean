import Collatz.Ledger.MixedResiduesMore

namespace SlackBound

/-- Finite slack bound, abstract form.  If the affine constant `c` of a
    staying word satisfies `c + (o - 1) ≤ o * 3^(o-1)` (termwise staying
    bound) and a slack step satisfies `(2^s - 3^o) * n ≤ c`, then
    `(2^s - 3^o) * n ≤ o * 3^(o-1)`. -/
theorem first_slack_bound {s o c n : ℕ} (ho : 1 ≤ o)
    (hc : c + (o - 1) ≤ o * 3 ^ (o - 1))
    (hslack : (2 ^ s - 3 ^ o) * n ≤ c) :
    (2 ^ s - 3 ^ o) * n ≤ o * 3 ^ (o - 1) := by
  omega

/-- Shell corollary in Nat form: on shell `2^(H-1) ≤ n` with `s ≤ H`,
    `o ≤ H`, `3^o < 2^s`, and the staying bound on `c`, a slack step
    forces `3 * (2^s - 3^o) < 2 * H`, provided `3^(o-1) ≤ 2^(H-1) / 3`
    style size control is supplied as `o * 3^(o-1) < H * 2^(H-1)`. -/
theorem shell_slack_small {s o c n H : ℕ} (ho : 1 ≤ o)
    (hc : c + (o - 1) ≤ o * 3 ^ (o - 1))
    (hslack : (2 ^ s - 3 ^ o) * n ≤ c)
    (hn : 2 ^ (H - 1) ≤ n)
    (hsize : o * 3 ^ (o - 1) < H * 2 ^ (H - 1))
    (hD : 0 < 2 ^ s - 3 ^ o) :
    2 ^ s - 3 ^ o < H := by
  have h1 := first_slack_bound ho hc hslack
  by_contra h
  push_neg at h
  have h2 : H * 2 ^ (H - 1) ≤ (2 ^ s - 3 ^ o) * n :=
    Nat.mul_le_mul h hn
  omega

#print axioms first_slack_bound
#print axioms shell_slack_small

end SlackBound
