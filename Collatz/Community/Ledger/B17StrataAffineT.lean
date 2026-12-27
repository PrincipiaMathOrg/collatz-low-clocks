import Mathlib
import Collatz.Community.Ledger.B17StrataAffine
import Collatz.Community.Ledger.B17StrataTable

/-! B17 58-strata affine-in-t + assembly (delegate
lean-0fa526f775e4; n-7ec91daf1c steps (1)-(3)).
PREP (lean-h): submit only after B17StrataAffine.lean and
B17StrataTable.lean land. Contains forward_affine (step 1),
back_affine (step 2, using B17StrataTable.back/backExact),
and row endpoint/ratio assembly (step 3).
Guards: connecting fwd/oddCount/orbit definitions, slope
identity b/d = L, arm_category matching, and c1<=3 remain
explicit hypotheses / assembly; 58-strata claim not proved
by this file alone. -/

namespace B17StrataForward

/-- Forward T-step: `(3x+1)/2` for odd `x`, `x/2` for even. -/
def tStep (x : Nat) : Nat := if x % 2 = 1 then (3 * x + 1) / 2 else x / 2

/-- Odd count among `a 0, ..., a (j-1)`. -/
def oddCount (a : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => oddCount a j + (if a j % 2 = 1 then 1 else 0)

/-- One forward step preserves affinity: slope `2^(k+1)*s`
becomes `2^k * (3*s)` if `x0` is odd, `2^k * s` if even.
Parity is unchanged because the slope is even. -/
theorem tStep_affine {x0 s t k : Nat} :
    tStep (x0 + 2 ^ (k + 1) * s * t)
      = tStep x0 + 2 ^ k * (if x0 % 2 = 1 then 3 * s else s) * t := by
  have hpar : (x0 + 2 ^ (k + 1) * s * t) % 2 = x0 % 2 := by
    rw [show 2 ^ (k + 1) * s * t = 2 * (2 ^ k * s * t) by
      rw [pow_succ]; ring, Nat.add_mul_mod_self_left]
  by_cases hx : x0 % 2 = 1
  · have h1 : (x0 + 2 ^ (k + 1) * s * t) % 2 = 1 := by rw [hpar, hx]
    unfold tStep
    rw [if_pos h1, if_pos hx, if_pos hx]
    have hX : 2 ^ (k + 1) * s * t = 2 * (2 ^ k * s * t) := by
      rw [pow_succ]; ring
    rw [hX, show 2 ^ k * (3 * s) * t = 3 * (2 ^ k * s * t) by ring]
    omega
  · have h1 : ¬ (x0 + 2 ^ (k + 1) * s * t) % 2 = 1 := by rw [hpar]; exact hx
    unfold tStep
    rw [if_neg h1, if_neg hx, if_neg hx]
    have hX : 2 ^ (k + 1) * s * t = 2 * (2 ^ k * s * t) := by
      rw [pow_succ]; ring
    rw [hX]
    omega

/-- Forward affine formula for `j <= 27` (proof step (1) of
n-7ec91daf1c). -/
theorem forward_affine {a a0 : Nat → Nat} {t : Nat}
    (ha : ∀ i, a (i + 1) = tStep (a i))
    (ha0 : ∀ i, a0 (i + 1) = tStep (a0 i))
    (hstart : a 0 = a0 0 + 2 ^ 27 * 3 ^ 7 * t) :
    ∀ j ≤ 27, a j = a0 j + 2 ^ (27 - j) * 3 ^ (7 + oddCount a0 j) * t := by
  intro j
  induction j with
  | zero =>
    intro _
    exact hstart
  | succ j ih =>
    intro hj
    have hj27 : j ≤ 27 := by omega
    have hstep := ih hj27
    have hk : 27 - j = (26 - j) + 1 := by omega
    have hk2 : 27 - (j + 1) = 26 - j := by omega
    rw [ha j, ha0 j, hstep, hk]
    rw [tStep_affine (x0 := a0 j) (s := 3 ^ (7 + oddCount a0 j))
      (t := t) (k := 26 - j)]
    rw [hk2]
    by_cases hx : a0 j % 2 = 1
    · rw [if_pos hx]
      have hoc : oddCount a0 (j + 1) = oddCount a0 j + 1 := by
        simp [oddCount, hx]
      rw [hoc, show 7 + (oddCount a0 j + 1) = (7 + oddCount a0 j) + 1 by ring,
        pow_succ]
      ring
    · rw [if_neg hx]
      have hoc : oddCount a0 (j + 1) = oddCount a0 j := by
        simp [oddCount, hx]
      rw [hoc]

end B17StrataForward

namespace B17StrataBackward

open B17StrataTable

/-- One backward step preserves affinity: starting slope
`3 * s` becomes slope `2^(f+1) * s`. -/
theorem back_step_affine {u0 s t f : Nat}
    (h : 3 * ((u0 * 2 ^ (f + 1) - 1) / 3) + 1 = 2 ^ (f + 1) * u0) :
    ((u0 + 3 * s * t) * 2 ^ (f + 1) - 1) / 3
      = (u0 * 2 ^ (f + 1) - 1) / 3 + 2 ^ (f + 1) * s * t := by
  have hexp : (u0 + 3 * s * t) * 2 ^ (f + 1)
      = u0 * 2 ^ (f + 1) + 3 * (2 ^ (f + 1) * s * t) := by ring
  rw [show 2 ^ (f + 1) * u0 = u0 * 2 ^ (f + 1) by ring] at h
  omega

/-- Backward affine formula along a whole word. -/
theorem back_affine {t : Nat} :
    ∀ (word : List Nat) (u0 s : Nat), backExact u0 word →
      back (u0 + 3 ^ word.length * s * t) word
        = back u0 word + 2 ^ (word.map (fun f => f + 1)).sum * s * t := by
  intro word
  induction word with
  | nil =>
    intro u0 s _
    show u0 + 3 ^ 0 * s * t = u0 + 2 ^ 0 * s * t
    ring
  | cons f rest ih =>
    intro u0 s h
    obtain ⟨hstep, hrest⟩ := h
    have hlen : (f :: rest).length = rest.length + 1 := rfl
    have hstart : u0 + 3 ^ (f :: rest).length * s * t
        = u0 + 3 * (3 ^ rest.length * s) * t := by
      rw [hlen, pow_succ]; ring
    have hchild := back_step_affine (u0 := u0)
      (s := 3 ^ rest.length * s) (t := t) (f := f) hstep
    have hchild' : ((u0 + 3 ^ (f :: rest).length * s * t)
          * 2 ^ (f + 1) - 1) / 3
        = (u0 * 2 ^ (f + 1) - 1) / 3
          + 3 ^ rest.length * (2 ^ (f + 1) * s) * t := by
      rw [hstart, hchild]; congr 1; ring
    have hback : ∀ (u : Nat) (w : List Nat),
        back u (f :: w) = back ((u * 2 ^ (f + 1) - 1) / 3) w := by
      intro u w
      simp [back, List.foldl_cons]
    rw [hback, hback, hchild']
    rw [ih ((u0 * 2 ^ (f + 1) - 1) / 3) (2 ^ (f + 1) * s) hrest]
    simp only [List.map_cons, List.sum_cons]
    rw [pow_add]
    ring

end B17StrataBackward

namespace B17StrataAssembly

open B17StrataTable

/-- Extract the endpoint inequalities from a table row. -/
theorem row_endpoints {r : Nat × Nat × Nat × List Nat × Nat}
    (hr : r ∈ rows) :
    393218 * r.2.2.2.2
        < 4 * (3111415570 + 9663676416 * (230 + 256 * r.1)) ∧
      393218 * 3 ^ (5 + r.2.2.1 - r.2.2.2.1.length)
        < 4 * 2 ^ (19 + r.2.1
            - (r.2.2.2.1.map (fun f => f + 1)).sum) := by
  have h := List.all_eq_true.mp all_rows_ok r hr
  simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.2, h.2⟩

/-- Slope endpoint in rational form: `L < 4` where
`L = C * 3^(5+o-d) / 2^(19+j-F)`. -/
theorem row_limit_lt_four {r : Nat × Nat × Nat × List Nat × Nat}
    (hr : r ∈ rows) :
    (393218 : ℚ) * 3 ^ (5 + r.2.2.1 - r.2.2.2.1.length)
        / 2 ^ (19 + r.2.1 - (r.2.2.2.1.map (fun f => f + 1)).sum)
      < 4 := by
  have h := (row_endpoints hr).2
  rw [div_lt_iff₀ (by positivity : (0 : ℚ)
    < 2 ^ (19 + r.2.1 - (r.2.2.2.1.map (fun f => f + 1)).sum))]
  have h' : (393218 : ℚ) * 3 ^ (5 + r.2.2.1 - r.2.2.2.1.length)
      < 4 * 2 ^ (19 + r.2.1
          - (r.2.2.2.1.map (fun f => f + 1)).sum) := by
    exact_mod_cast h
  linarith [h']

/-- Uniform-in-`t` candidate ratio bound for a table row,
given the affine forms (hypotheses) and slope ratio `< 4`. -/
theorem row_ratio_lt_four {r : Nat × Nat × Nat × List Nat × Nat}
    (hr : r ∈ rows) {b d t : ℝ}
    (hd : 0 < d) (ht : 0 ≤ t) (hL : b / d < 4) :
    (393218 * (r.2.2.2.2 : ℝ) + b * t)
        / ((3111415570 + 9663676416 * (230 + 256 * r.1) : Nat) + d * t)
      < 4 := by
  have h := (row_endpoints hr).1
  have hB0 : (0 : ℝ)
      < (3111415570 + 9663676416 * (230 + 256 * r.1) : Nat) := by
    positivity
  have h0 : 393218 * (r.2.2.2.2 : ℝ)
      / (3111415570 + 9663676416 * (230 + 256 * r.1) : Nat) < 4 := by
    rw [div_lt_iff₀ hB0]
    have h' : (393218 : ℝ) * (r.2.2.2.2 : ℝ)
        < 4 * (3111415570 + 9663676416 * (230 + 256 * r.1) : Nat) := by
      exact_mod_cast h
    linarith [h']
  exact B17StrataAffine.affine_ratio_lt_four hB0 hd ht h0 hL

end B17StrataAssembly
