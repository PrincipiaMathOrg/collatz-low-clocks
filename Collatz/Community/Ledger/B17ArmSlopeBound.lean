import Mathlib
import Collatz.Community.Ledger.B17ArmSecondArm
import Collatz.Community.Ledger.B17StrataSlope

/-! B17 arm matching step 11 (delegate lean-514db225444d,
lean-h). Slope bound for a certificate path node and closed
forms for the second-arm coordinate along a backward word.

The first-arm slope at depth `k`, accumulated `Fk`, is
`2^(27-j+Fk) * 3^(7+o-k)`; `C * slope < 4 * (9663676416*65536)`
(the `B(t)` slope) follows from the normalized identPath
inequality `C * 3^(5+o-k) < 4 * 2^(19+j-Fk)` by the landed
`slope_cross` identity and cancellation. The second-arm
coordinate `2^a * 3^b` steps by `yChild` to
`2^(a+f+1) * 3^(b-1)` exactly (no floor loss while `b >= 1`),
so `backY` along a word has the closed form below.

Guards: assembling these into `PathOk` for the 58 rows is
the next step; c1 <= 3 is not established until then. -/

namespace B17ArmMatching

theorem slope_bound_child {j o k Fk : Nat}
    (hj : j ≤ 27) (hFk : Fk ≤ 19 + j) (hk : k ≤ 5 + o)
    (hnorm : 393218 * 3 ^ (5 + o - k) < 4 * 2 ^ (19 + j - Fk)) :
    C * (2 ^ (27 - j + Fk) * 3 ^ (7 + o - k))
      < 4 * (9663676416 * 65536) := by
  have hcross := B17StrataSlope.slope_cross
    (j := j) (o := o) (d := k) (F := Fk) hj hFk hk
  have hmul :
      (C * (2 ^ (27 - j + Fk) * 3 ^ (7 + o - k)))
          * 2 ^ (19 + j - Fk)
        < (4 * (9663676416 * 65536)) * 2 ^ (19 + j - Fk) := by
    have hL : (C * (2 ^ (27 - j + Fk) * 3 ^ (7 + o - k)))
          * 2 ^ (19 + j - Fk)
        = 393218 * 3 ^ (5 + o - k) * (9663676416 * 65536) := by
      unfold C
      rw [← hcross]
      ring
    rw [hL]
    have h1 : 393218 * 3 ^ (5 + o - k) * (9663676416 * 65536)
        < (4 * 2 ^ (19 + j - Fk)) * (9663676416 * 65536) :=
      Nat.mul_lt_mul_of_pos_right hnorm (by norm_num)
    have h2 : (4 * 2 ^ (19 + j - Fk)) * (9663676416 * 65536)
        = (4 * (9663676416 * 65536)) * 2 ^ (19 + j - Fk) := by
      ring
    omega
  exact (Nat.mul_lt_mul_right (by positivity :
    0 < 2 ^ (19 + j - Fk))).mp hmul

theorem yChild_form (a b f : Nat) :
    yChild (2 ^ a * 3 ^ (b + 1)) f = 2 ^ (a + f + 1) * 3 ^ b := by
  rw [yChild_eq]
  have h : (2 ^ a * 3 ^ (b + 1)) * 2 ^ (f + 1)
      = 3 * (2 ^ (a + f + 1) * 3 ^ b) := by
    rw [show a + f + 1 = a + (f + 1) by omega, pow_add,
      pow_succ']
    ring
  rw [h, Nat.mul_div_cancel_left _ (by norm_num)]

theorem backY_form : ∀ (word : List Nat) {a b : Nat},
    word.length ≤ b →
    backY (2 ^ a * 3 ^ b) word
      = 2 ^ (a + (word.map (fun f => f + 1)).sum)
        * 3 ^ (b - word.length) := by
  intro word
  induction word with
  | nil =>
      intro a b _
      simp [backY]
  | cons f rest ih =>
      intro a b hlen
      simp only [List.length_cons] at hlen
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 :=
        ⟨b - 1, by omega⟩
      have hstep : backY (2 ^ a * 3 ^ (b' + 1)) (f :: rest)
          = backY (yChild (2 ^ a * 3 ^ (b' + 1)) f) rest := rfl
      rw [hstep, yChild_form, ih (by omega)]
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      rw [show a + (f + 1 + (rest.map (fun f => f + 1)).sum)
            = a + f + 1 + (rest.map (fun f => f + 1)).sum by omega,
        show b' + 1 - (rest.length + 1) = b' - rest.length by omega]

end B17ArmMatching
