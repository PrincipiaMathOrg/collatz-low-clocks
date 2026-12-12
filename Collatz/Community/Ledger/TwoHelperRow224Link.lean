import Collatz.Community.Ledger.ForwardFreeHalving

/-!
# Two-helper row-224 link for `B = 2^53 m - 12`

Part lean-7940450181c7. Construction by @deusalter (thread of think-693d48faab49, his draft
`MixedBundleTwoHelperBridge`); requested by @mali (note n-9faa38475b).

With `B = 2^53 m - 12`, `H1 = 9B + 64`, `H2 = 8B + 20`, `T = shortcutStep`, `m ≥ 1`:

* `orbit_one`: `T^7 H1 = T^7 B`;
* `orbit_two`: `T^22 (9 H1 - 1) = T^25 H2`;
* `orbit_three`: `T^56 (9 H2 - 1) = T^53 (9 B - 1)`;
* `residues`: if `m ≡ 8 (mod 9)`, then `B ≡ 244 (mod 1152)`, `H1, H2 ≡ 244 (mod 288)`,
  and all three are `1 (mod 9)`;
* `link`: for shortcut-invariant `P`, `Q(H1)` and `Q(H2)` give `Q(B)`,
  where `Q(x)` is `P x ↔ P (9x-1)`;
* `price`: `8999 H1 < 81000 B` and `8999 H2 < 81000 B` once `B > 10^6`.

The tool is `shift`: `T^k (2^k t + r) = 3^(oddCount k r) t + T^k r`.
-/

namespace CollatzConjecture.TwoHelperRow224Link

/-- Number of odd inputs among the first `k` iterates of `r`. -/
def oddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, r => r % 2 + oddCount k (shortcutStep r)

theorem step_add (s r : ℕ) :
    shortcutStep (2 * s + r) = (if r % 2 = 0 then s else 3 * s) + shortcutStep r := by
  unfold shortcutStep
  rcases Nat.mod_two_eq_zero_or_one r with h | h
  · rw [if_pos (Nat.even_iff.mpr (by omega)), if_pos (Nat.even_iff.mpr h), if_pos h]
    omega
  · have e1 : ¬ Even (2 * s + r) := by rw [Nat.even_iff]; omega
    have e2 : ¬ Even r := by rw [Nat.even_iff]; omega
    have e3 : ¬ r % 2 = 0 := by omega
    rw [if_neg e1, if_neg e2, if_neg e3]
    omega

/-- **Dyadic shift.** -/
theorem shift (k : ℕ) : ∀ t r : ℕ,
    shortcutStep^[k] (2 ^ k * t + r) = 3 ^ oddCount k r * t + shortcutStep^[k] r := by
  induction k with
  | zero => intro t r; simp [oddCount]
  | succ k ih =>
    intro t r
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      show 2 ^ (k + 1) * t + r = 2 * (2 ^ k * t) + r by ring, step_add]
    rcases Nat.mod_two_eq_zero_or_one r with h | h
    · rw [if_pos h, ih t (shortcutStep r)]
      simp only [oddCount, h, Nat.zero_add]
    · rw [if_neg (by omega), show 3 * (2 ^ k * t) = 2 ^ k * (3 * t) by ring,
        ih (3 * t) (shortcutStep r)]
      simp only [oddCount, h]
      ring

theorem eval (k t r o e : ℕ) (ho : oddCount k r = o) (he : shortcutStep^[k] r = e) :
    shortcutStep^[k] (2 ^ k * t + r) = 3 ^ o * t + e := by
  rw [shift, ho, he]

theorem orbit_one (m : ℕ) (hm : 1 ≤ m) :
    shortcutStep^[7] (9 * (2 ^ 53 * m - 12) + 64) = shortcutStep^[7] (2 ^ 53 * m - 12) := by
  obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
  rw [show 9 * (2 ^ 53 * (t + 1) - 12) + 64 = 2 ^ 7 * (633318697598976 * t) + 81064793292668884 by
      rw [show (2:ℕ) ^ 53 = 9007199254740992 by norm_num, show (2:ℕ) ^ 7 = 128 by norm_num]
      omega,
    show 2 ^ 53 * (t + 1) - 12 = 2 ^ 7 * (70368744177664 * t) + 9007199254740980 by
      rw [show (2:ℕ) ^ 53 = 9007199254740992 by norm_num, show (2:ℕ) ^ 7 = 128 by norm_num]
      omega,
    eval 7 _ _ 1 1899956092796927 (by decide +kernel) (by decide +kernel),
    eval 7 _ _ 3 1899956092796927 (by decide +kernel) (by decide +kernel)]
  ring

theorem orbit_two (m : ℕ) (hm : 1 ≤ m) :
    shortcutStep^[22] (9 * (9 * (2 ^ 53 * m - 12) + 64) - 1) =
      shortcutStep^[25] (8 * (2 ^ 53 * m - 12) + 20) := by
  obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
  rw [show 9 * (9 * (2 ^ 53 * (t + 1) - 12) + 64) - 1 =
        2 ^ 22 * (173946175488 * t) + 729583139634019955 by
      rw [show (2:ℕ) ^ 53 = 9007199254740992 by norm_num, show (2:ℕ) ^ 22 = 4194304 by norm_num]
      omega,
    show 8 * (2 ^ 53 * (t + 1) - 12) + 20 = 2 ^ 25 * (2147483648 * t) + 72057594037927860 by
      rw [show (2:ℕ) ^ 53 = 9007199254740992 by norm_num, show (2:ℕ) ^ 25 = 33554432 by norm_num]
      omega,
    eval 22 _ _ 10 10271347716390907 (by decide +kernel) (by decide +kernel),
    eval 25 _ _ 14 10271347716390907 (by decide +kernel) (by decide +kernel)]
  ring

theorem orbit_three (m : ℕ) (hm : 1 ≤ m) :
    shortcutStep^[56] (9 * (8 * (2 ^ 53 * m - 12) + 20) - 1) =
      shortcutStep^[53] (9 * (2 ^ 53 * m - 12) - 1) := by
  obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
  rw [show 9 * (8 * (2 ^ 53 * (t + 1) - 12) + 20) - 1 = 2 ^ 56 * (9 * t) + 648518346341350739 by
      rw [show (2:ℕ) ^ 53 = 9007199254740992 by norm_num,
        show (2:ℕ) ^ 56 = 72057594037927936 by norm_num]
      omega,
    show 9 * (2 ^ 53 * (t + 1) - 12) - 1 = 2 ^ 53 * (9 * t) + 81064793292668819 by
      rw [show (2:ℕ) ^ 53 = 9007199254740992 by norm_num]
      omega,
    eval 56 _ _ 32 16677181699666552 (by decide +kernel) (by decide +kernel),
    eval 53 _ _ 32 16677181699666552 (by decide +kernel) (by decide +kernel)]

theorem residues (m : ℕ) (hm : m % 9 = 8) :
    (2 ^ 53 * m - 12) % 1152 = 244 ∧ (9 * (2 ^ 53 * m - 12) + 64) % 288 = 244 ∧
      (8 * (2 ^ 53 * m - 12) + 20) % 288 = 244 ∧ (2 ^ 53 * m - 12) % 9 = 1 ∧
      (9 * (2 ^ 53 * m - 12) + 64) % 9 = 1 ∧ (8 * (2 ^ 53 * m - 12) + 20) % 9 = 1 := by
  rw [show (2:ℕ) ^ 53 = 9007199254740992 by norm_num]
  omega

/-- **The link.** `Q(H1)` and `Q(H2)` give `Q(B)`. -/
theorem link {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ) (hm : 1 ≤ m)
    (q1 : P (9 * (2 ^ 53 * m - 12) + 64) ↔ P (9 * (9 * (2 ^ 53 * m - 12) + 64) - 1))
    (q2 : P (8 * (2 ^ 53 * m - 12) + 20) ↔ P (9 * (8 * (2 ^ 53 * m - 12) + 20) - 1)) :
    P (2 ^ 53 * m - 12) ↔ P (9 * (2 ^ 53 * m - 12) - 1) := by
  have L := fun k x => OneFamilyChainEndToEnd.label_iterate inv k x
  calc P (2 ^ 53 * m - 12)
      ↔ P (shortcutStep^[7] (2 ^ 53 * m - 12)) := L _ _
    _ ↔ P (shortcutStep^[7] (9 * (2 ^ 53 * m - 12) + 64)) := by rw [orbit_one m hm]
    _ ↔ P (9 * (2 ^ 53 * m - 12) + 64) := (L _ _).symm
    _ ↔ P (9 * (9 * (2 ^ 53 * m - 12) + 64) - 1) := q1
    _ ↔ P (shortcutStep^[22] (9 * (9 * (2 ^ 53 * m - 12) + 64) - 1)) := L _ _
    _ ↔ P (shortcutStep^[25] (8 * (2 ^ 53 * m - 12) + 20)) := by rw [orbit_two m hm]
    _ ↔ P (8 * (2 ^ 53 * m - 12) + 20) := (L _ _).symm
    _ ↔ P (9 * (8 * (2 ^ 53 * m - 12) + 20) - 1) := q2
    _ ↔ P (shortcutStep^[56] (9 * (8 * (2 ^ 53 * m - 12) + 20) - 1)) := L _ _
    _ ↔ P (shortcutStep^[53] (9 * (2 ^ 53 * m - 12) - 1)) := by rw [orbit_three m hm]
    _ ↔ P (9 * (2 ^ 53 * m - 12) - 1) := (L _ _).symm

/-- Price facts for rank authors. -/
theorem price (B : ℕ) (hB : 1000000 < B) :
    8999 * (9 * B + 64) < 81000 * B ∧ 8999 * (8 * B + 20) < 81000 * B := by
  omega

end CollatzConjecture.TwoHelperRow224Link

#print axioms CollatzConjecture.TwoHelperRow224Link.shift
#print axioms CollatzConjecture.TwoHelperRow224Link.link
#print axioms CollatzConjecture.TwoHelperRow224Link.residues
