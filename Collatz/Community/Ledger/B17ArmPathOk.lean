import Mathlib
import Collatz.Community.Ledger.B17ArmSlopeBound
import Collatz.Community.Ledger.B17ArmInvariance

/-! B17 arm matching step 12 (delegate lean-514db225444d,
lean-h). `PathOk` instantiation from `identPath`: if the
`t = 0` backward path from `u0` passes `identPath B0 j o`
at depth `k`, accumulated `Fk`, then for every `n, S` the
affine-transported path from
`u0 + 2^(27-j+Fk) * 3^(7+o-k) * n` with second arm
`2^(11+S-j+Fk) * 3^(7+o-k)` is `PathOk` for bounds
`B0 + (9663676416*65536) * n` and `9663676416 * 2^S`,
provided `j <= 27`, `j <= 11 + S`, every `f <= 20`, and
`k + word.length <= 5 + o`.

Per step: mod-3/parity transport by `mod3_affine` (slope
divisible by 3), exactness by `exact_child_affine` and
`yChild_form`, first-arm visit bound by intercept
(identPath) + slope (`slope_bound_child`), second-arm
visit bound by `second_arm_bound` from the normalized
identPath inequality.

Guards: applying this at the 58-row root (`k = 0, Fk = 0`)
and identifying the endpoint candidate is the next step;
c1 <= 3 is not established until then. -/

namespace B17ArmMatching

open B17StrataTable

theorem pathOk_of_identPath {B0 j o S n : Nat}
    (hj : j ≤ 27) (hjS : j ≤ 11 + S) :
    ∀ (word : List Nat) {u0 k Fk : Nat},
      identPath B0 j o u0 k Fk word = true →
      (∀ f ∈ word, f ≤ 20) →
      k + word.length ≤ 5 + o →
      PathOk (B0 + 9663676416 * 65536 * n)
        (9663676416 * 2 ^ S)
        (u0 + 2 ^ (27 - j + Fk) * 3 ^ (7 + o - k) * n)
        (2 ^ (11 + S - j + Fk) * 3 ^ (7 + o - k)) word := by
  intro word
  induction word with
  | nil =>
      intro u0 k Fk _ _ _
      trivial
  | cons f rest ih =>
      intro u0 k Fk hident hf20 hlen
      simp only [List.length_cons] at hlen
      obtain ⟨hmod, hpar, hexact, hbound0, hFk', hnorm, hrest⟩ :=
        identPath_cons hident
      have hk6 : 7 + o - k = (6 + o - k) + 1 := by omega
      have hu_form :
          u0 + 2 ^ (27 - j + Fk) * 3 ^ (7 + o - k) * n
            = u0 + 3 * (2 ^ (27 - j + Fk) * 3 ^ (6 + o - k)) * n := by
        rw [hk6, pow_succ']
        ring
      have hmod' :
          (u0 + 2 ^ (27 - j + Fk) * 3 ^ (7 + o - k) * n) % 3 ≠ 0 := by
        rw [hu_form, mod3_affine]
        exact hmod
      have hpar' : f % 2 = 0 ↔
          (u0 + 2 ^ (27 - j + Fk) * 3 ^ (7 + o - k) * n) % 3 = 2 := by
        rw [hu_form, mod3_affine]
        exact hpar
      obtain ⟨hexact', hchildform⟩ := exact_child_affine
        (u0 := u0) (s := 2 ^ (27 - j + Fk) * 3 ^ (6 + o - k))
        (t := n) (f := f) hexact
      have hchild_eq :
          xChild (u0 + 2 ^ (27 - j + Fk) * 3 ^ (7 + o - k) * n) f
            = (u0 * 2 ^ (f + 1) - 1) / 3
              + 2 ^ (27 - j + (Fk + (f + 1)))
                * 3 ^ (7 + o - (k + 1)) * n := by
        rw [xChild_eq, hu_form, hchildform,
          show 7 + o - (k + 1) = 6 + o - k by omega,
          show 27 - j + (Fk + (f + 1))
            = (27 - j + Fk) + (f + 1) by omega, pow_add]
        ring
      have hy_eq :
          yChild (2 ^ (11 + S - j + Fk) * 3 ^ (7 + o - k)) f
            = 2 ^ (11 + S - j + (Fk + (f + 1)))
              * 3 ^ (7 + o - (k + 1)) := by
        rw [hk6, yChild_form,
          show 7 + o - (k + 1) = 6 + o - k by omega,
          show 11 + S - j + (Fk + (f + 1))
            = 11 + S - j + Fk + f + 1 by omega]
      have hexactX :
          3 * xChild (u0 + 2 ^ (27 - j + Fk) * 3 ^ (7 + o - k) * n) f
              + 1
            = (u0 + 2 ^ (27 - j + Fk) * 3 ^ (7 + o - k) * n)
              * 2 ^ (f + 1) := by
        rw [xChild_eq, hu_form]
        exact hexact'
      have hexactY :
          3 * yChild (2 ^ (11 + S - j + Fk) * 3 ^ (7 + o - k)) f
            = (2 ^ (11 + S - j + Fk) * 3 ^ (7 + o - k))
              * 2 ^ (f + 1) := by
        rw [hy_eq, hk6, pow_succ',
          show 11 + S - j + (Fk + (f + 1))
            = (11 + S - j + Fk) + (f + 1) by omega,
          show 7 + o - (k + 1) = 6 + o - k by omega, pow_add]
        ring
      have hx : 0 < xChild
          (u0 + 2 ^ (27 - j + Fk) * 3 ^ (7 + o - k) * n) f := by
        have hu0 : 1 ≤ u0 := by
          by_contra h
          push_neg at h
          have : u0 = 0 := by omega
          subst this
          simp at hmod
        have hpow : 2 ≤ 2 ^ (f + 1) := by
          calc (2 : Nat) = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (f + 1) :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
        have hu_pos : 1 ≤ u0
            + 2 ^ (27 - j + Fk) * 3 ^ (7 + o - k) * n := by omega
        have hge : (u0 + 2 ^ (27 - j + Fk) * 3 ^ (7 + o - k) * n) * 2
            ≤ (u0 + 2 ^ (27 - j + Fk) * 3 ^ (7 + o - k) * n)
              * 2 ^ (f + 1) :=
          Nat.mul_le_mul_left _ hpow
        omega
      have hbound : visitBound (B0 + 9663676416 * 65536 * n)
          (9663676416 * 2 ^ S)
          (xChild (u0 + 2 ^ (27 - j + Fk) * 3 ^ (7 + o - k) * n) f)
          (yChild (2 ^ (11 + S - j + Fk) * 3 ^ (7 + o - k)) f) := by
        refine ⟨?_, ?_⟩
        · rw [hchild_eq]
          exact le_of_lt (visit_bound_affine_strict
            (u0 := (u0 * 2 ^ (f + 1) - 1) / 3)
            (su := 2 ^ (27 - j + (Fk + (f + 1)))
              * 3 ^ (7 + o - (k + 1)))
            (B0 := B0) (sB := 9663676416 * 65536) (t := n)
            hbound0
            (le_of_lt (slope_bound_child hj hFk' (by omega) hnorm)))
        · rw [hy_eq]
          exact le_of_lt (second_arm_bound hjS hFk' (by omega) hnorm)
      have hrest' := ih hrest
        (fun g hg => hf20 g (List.mem_cons_of_mem f hg))
        (by omega)
      rw [← hchild_eq, ← hy_eq] at hrest'
      simp only [PathOk]
      exact ⟨hmod', hf20 f (List.mem_cons_self),
        parity_form hmod' hpar', hexactX, hexactY, hx, hbound,
        hrest'⟩

end B17ArmMatching
