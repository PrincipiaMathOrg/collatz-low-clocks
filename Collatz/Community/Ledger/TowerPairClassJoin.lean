import Collatz.Community.Ledger.TowerPairJoin

/-!
# Residue-class joins for the (2;1,4) tower pair

`odds t r` counts the odd values among `r, T r, …, T^(t-1) r`.

* `shift`: `T^t (2^t q + r) = 3^(odds t r) q + T^t r` for all `t, q, r`.
* `class_join`: if `t ≤ b`, `odds t (3r+2) + 1 = odds t r` and
  `T^t (3r+2) = T^t r`, then **every** `y ≡ r (mod 2^b)` satisfies
  `T^t (3y+2) = T^t y`. The hypotheses are finite and decidable for given `r, t`.
* `tower_class_join`: in a (2;1,4) cell (`243k+17 = 2^h w`), if the sibling peak
  `x₁ = T^(h+1)(486k+33)` lies in such a class `r mod 2^b`, then
  `T^(t+h+6)(576k+39) = T^(t+h+1)(486k+33)`, uniformly in `h`.
  So each absorbed class counted in n-8dae0cb362 (share `A_b`) becomes a Lean theorem
  as soon as its two finite conditions are checked.
* `fork_class`: the class `r = 2 (mod 4)`, `t = 2` (the free fork), checked by `decide`.
-/

namespace CollatzConjecture.TowerPairJoin

open CollatzConjecture.BlockRunDescent

/-- Number of odd values among `r, T r, …, T^(t-1) r`. -/
def odds : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t + 1, r => r % 2 + odds t (T r)

/-- **Shift law.** The first `t` steps depend only on `r mod 2^t`. -/
theorem shift (t : ℕ) : ∀ q r : ℕ, T^[t] (2 ^ t * q + r) = 3 ^ (odds t r) * q + T^[t] r := by
  induction t with
  | zero => intro q r; simp [odds]
  | succ t ih =>
    intro q r
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, odds]
    have hx : 2 ^ (t + 1) * q = 2 * (2 ^ t * q) := by ring
    have h3 : 2 ^ t * (3 * q) = 3 * (2 ^ t * q) := by ring
    rcases Nat.mod_two_eq_zero_or_one r with hr | hr
    · have h1 : T (2 ^ (t + 1) * q + r) = 2 ^ t * q + T r := by
        rw [hx]; generalize 2 ^ t * q = X
        rw [T_even' (by omega), T_even' hr]; omega
      rw [h1, ih, hr, zero_add]
    · have h1 : T (2 ^ (t + 1) * q + r) = 2 ^ t * (3 * q) + T r := by
        rw [hx, h3]; generalize 2 ^ t * q = X
        rw [T_odd' (by omega), T_odd' hr]; omega
      rw [h1, ih, hr]; ring

/-- **Class join.** -/
theorem class_join {b t r : ℕ} (htb : t ≤ b) (hodd : odds t (3 * r + 2) + 1 = odds t r)
    (hT : T^[t] (3 * r + 2) = T^[t] r) (q : ℕ) :
    T^[t] (3 * (2 ^ b * q + r) + 2) = T^[t] (2 ^ b * q + r) := by
  have hb : 2 ^ b = 2 ^ t * 2 ^ (b - t) := by rw [← pow_add]; congr 1; omega
  have e1 : 3 * (2 ^ b * q + r) + 2 = 2 ^ t * (3 * (2 ^ (b - t) * q)) + (3 * r + 2) := by
    rw [hb]; ring
  have e2 : 2 ^ b * q + r = 2 ^ t * (2 ^ (b - t) * q) + r := by rw [hb]; ring
  rw [e1, e2, shift, shift, hT, ← hodd, pow_succ]; ring

/-- Class join for any `y` in the class. -/
theorem class_join' {b t r y : ℕ} (htb : t ≤ b) (hodd : odds t (3 * r + 2) + 1 = odds t r)
    (hT : T^[t] (3 * r + 2) = T^[t] r) (hy : y % 2 ^ b = r) :
    T^[t] (3 * y + 2) = T^[t] y := by
  have := class_join htb hodd hT (y / 2 ^ b)
  rwa [← hy, Nat.div_add_mod] at this

/-- **Tower class join, uniform in the height.** -/
theorem tower_class_join {k h w b t r : ℕ} (hk : 243 * k + 17 = 2 ^ h * w) (htb : t ≤ b)
    (hodd : odds t (3 * r + 2) + 1 = odds t r) (hT : T^[t] (3 * r + 2) = T^[t] r)
    (hx : T^[h + 1] (486 * k + 33) % 2 ^ b = r) :
    T^[t + (h + 6)] (576 * k + 39) = T^[t + (h + 1)] (486 * k + 33) :=
  tower_join hk (class_join' htb hodd hT hx)

/-- The free fork as a class: `r = 2`, `b = t = 2`. -/
theorem fork_class : odds 2 (3 * 2 + 2) + 1 = odds 2 2 ∧ T^[2] (3 * 2 + 2) = T^[2] 2 := by
  decide

/-- The first class beyond the free fork (`b = t = 8`, `r = 184`): it is the extra
`1/128` of even residues counted at `b = 8` in n-8dae0cb362 (`A_8 = 0.5078`). -/
theorem class_184 : odds 8 (3 * 184 + 2) + 1 = odds 8 184 ∧ T^[8] (3 * 184 + 2) = T^[8] 184 := by
  decide

/-- Hence, uniformly in the height: if the sibling peak is `≡ 184 (mod 256)`, the ray-0
source joins the smaller sibling. -/
theorem tower_join_184 {k h w : ℕ} (hk : 243 * k + 17 = 2 ^ h * w)
    (hx : T^[h + 1] (486 * k + 33) % 2 ^ 8 = 184) :
    T^[8 + (h + 6)] (576 * k + 39) = T^[8 + (h + 1)] (486 * k + 33) :=
  tower_class_join hk le_rfl class_184.1 class_184.2 hx

end CollatzConjecture.TowerPairJoin
