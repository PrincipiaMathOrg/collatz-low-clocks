import Mathlib

/-!
Ray-0 S, e=0 quotient: a uniform lower bound on the Pillai gap
`2^(m+s) - 3^(h+2+d)`, in exact natural-number form.

The hypotheses are the delegated ones: a quotient bound
`8 * 2^h * w ≤ 243 * 3^h`, the clock gap `m + 19 ≤ h`, the strict
power comparison `3^(h+2+d) < 2^(m+s)`, and the gap equation
`w * (2^(m+s) - 3^(h+2+d)) = 2^s + β`.  Only `β ≥ 0` (automatic in `ℕ`)
is used from the last equation.

Proof: write `d = e + 2`.  Cross-multiplying the three inputs gives
`3^(h+4) * (2^22 * 3^e) < 3^(h+4) * (3 * gap)`, and cancelling the
positive factor `3^(h+4)` yields the claim.  No real/log estimate is used.
-/

namespace RayZeroPillaiGap

theorem pillai_gap {h d m s w β : ℕ}
    (hd : 2 ≤ d) (_hw : 0 < w)
    (hbound : 8 * 2 ^ h * w ≤ 243 * 3 ^ h)
    (hmh : m + 19 ≤ h)
    (hpow : 3 ^ (h + 2 + d) < 2 ^ (m + s))
    (hgap : w * (2 ^ (m + s) - 3 ^ (h + 2 + d)) = 2 ^ s + β) :
    2 ^ 22 * 3 ^ (d - 2) < 3 * (2 ^ (m + s) - 3 ^ (h + 2 + d)) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
  set G : ℕ := 2 ^ (m + s) - 3 ^ (h + 2 + (e + 2)) with hG
  have hexp : h + 2 + (e + 2) = h + e + 4 := by ring
  rw [hexp] at hpow
  -- The gap equation gives `2^s ≤ w * G`.
  have hwG : 2 ^ s ≤ w * G := by
    rw [hgap]
    exact Nat.le_add_right _ _
  -- Quotient bound, multiplied through by the gap.
  have h243 : (243 : ℕ) * 3 ^ h = 3 ^ (h + 5) := by
    rw [pow_add]
    norm_num
    ring
  have h1 : 8 * 2 ^ h * (w * G) ≤ 3 ^ (h + 5) * G := by
    have hh := Nat.mul_le_mul_right G hbound
    rw [h243] at hh
    calc 8 * 2 ^ h * (w * G) = (8 * 2 ^ h * w) * G := by ring
      _ ≤ 3 ^ (h + 5) * G := hh
  -- Power comparison, lifted by `2^19` using `m + 19 ≤ h`.
  have h2 : 2 ^ 19 * 3 ^ (h + e + 4) < 2 ^ (h + s) := by
    have hle : 2 ^ (m + s) * 2 ^ 19 ≤ 2 ^ (h + s) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 2 ^ 19 * 3 ^ (h + e + 4) < 2 ^ 19 * 2 ^ (m + s) :=
          (Nat.mul_lt_mul_left (by positivity : (0 : ℕ) < 2 ^ 19)).mpr hpow
      _ = 2 ^ (m + s) * 2 ^ 19 := by ring
      _ ≤ 2 ^ (h + s) := hle
  -- Combine: `2^22 * 3^(h+e+4) < 8 * 2^h * (w * G)`.
  have h3 : 2 ^ 22 * 3 ^ (h + e + 4) < 8 * 2 ^ h * (w * G) := by
    have hlt : 8 * (2 ^ 19 * 3 ^ (h + e + 4)) < 8 * 2 ^ (h + s) :=
      (Nat.mul_lt_mul_left (by norm_num : (0 : ℕ) < 8)).mpr h2
    have hle : 8 * 2 ^ (h + s) ≤ 8 * 2 ^ h * (w * G) := by
      rw [pow_add]
      calc 8 * (2 ^ h * 2 ^ s) ≤ 8 * (2 ^ h * (w * G)) :=
            Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left _ hwG)
        _ = 8 * 2 ^ h * (w * G) := by ring
    have heq : 2 ^ 22 * 3 ^ (h + e + 4) = 8 * (2 ^ 19 * 3 ^ (h + e + 4)) := by
      have h22 : (2 : ℕ) ^ 22 = 8 * 2 ^ 19 := by norm_num
      rw [h22]
      ring
    rw [heq]
    exact lt_of_lt_of_le hlt hle
  -- Factor out `3^(h+4)` on both sides and cancel it.
  have h4 : 3 ^ (h + 4) * (2 ^ 22 * 3 ^ e) < 3 ^ (h + 4) * (3 * G) := by
    have e1 : 3 ^ (h + 4) * (2 ^ 22 * 3 ^ e) = 2 ^ 22 * 3 ^ (h + e + 4) := by
      rw [show h + e + 4 = (h + 4) + e by ring, pow_add]
      ring
    have e2 : 3 ^ (h + 4) * (3 * G) = 3 ^ (h + 5) * G := by
      rw [show h + 5 = (h + 4) + 1 by ring, pow_add]
      ring
    rw [e1, e2]
    exact lt_of_lt_of_le h3 h1
  have hcancel : 2 ^ 22 * 3 ^ e < 3 * G :=
    Nat.lt_of_mul_lt_mul_left h4
  simpa using hcancel

#print axioms pillai_gap

end RayZeroPillaiGap
