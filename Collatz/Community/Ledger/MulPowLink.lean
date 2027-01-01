import Collatz.Community.Ledger.CrestMulPow

/-!
# The label-free link relation for `MulPow e`, for every `e`

Part `lean-7979437c6809` (paper proofs: note `n-ff83474539`, sections 2 and 6).

`Link e r n` is the smallest relation containing the shortcut step in both directions and the
"paid" step `u ↦ 3^e * u` on odd `u`, closed under composition. It is exactly what a
shortcut-invariant label `P` with `MulPow e P` can transport: `link_sound`.

* `mulPow_universal_iff_link`: "`MulPow e` suffices for every shortcut-invariant label" is
  equivalent to the label-free statement `∀ n > 0, Link e 1 n`.
* `collatz_iff_mulPow_and_link`: for every `e`,
  `Collatz ↔ MulPow e ReachesOne ∧ ∀ n > 0, Link e 1 n`.
* Direct families valid at every level `e`: `link_mul_pow` (F1), `link_half` (F2),
  `link_dyadic` (F3), `link_eighth` (F4), all through `link_paid_step`.
* Level 1: `link_one_descent` (five direct cases) and `link_one_all : Link 1 1 n` for all `n > 0`.
-/

namespace CollatzConjecture.MulPowLink

open Function TowerJumpIsCollatz CrestMulPow

/-- The link relation at level `e`: shortcut steps in both directions, the paid step
`u ↦ 3^e * u` on odd `u`, and composition. -/
inductive Link (e : ℕ) : ℕ → ℕ → Prop
  | refl (n : ℕ) : Link e n n
  | fwd (n : ℕ) : Link e n (shortcutStep n)
  | bwd (n : ℕ) : Link e (shortcutStep n) n
  | paid (u : ℕ) (hu : u % 2 = 1) : Link e u (3 ^ e * u)
  | trans {a b c : ℕ} : Link e a b → Link e b c → Link e a c

/-- **Soundness.** A shortcut-invariant label with `MulPow e P` is transported along links. -/
theorem link_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (e : ℕ) (hM : MulPow e P)
    {r n : ℕ} (h : Link e r n) : P r → P n := by
  induction h with
  | refl n => exact id
  | fwd n => exact (hp n).mp
  | bwd n => exact (hp n).mpr
  | paid u hu => exact hM u hu
  | trans _ _ ih1 ih2 => exact fun h => ih2 (ih1 h)

/-- A forward shortcut step, with the target given by an equation. -/
theorem link_of_step {e a b : ℕ} (h : shortcutStep a = b) : Link e a b := by
  subst h; exact Link.fwd a

/-- A backward shortcut step, with the source given by an equation. -/
theorem link_of_step_back {e a b : ℕ} (h : shortcutStep b = a) : Link e a b := by
  subst h; exact Link.bwd b

private theorem ss_two_mul (m : ℕ) : shortcutStep (2 * m) = m := by
  rw [ss_even (2 * m) (by omega)]; omega

private theorem odd_pow_three_mul (e : ℕ) {u : ℕ} (hu : u % 2 = 1) : (3 ^ e * u) % 2 = 1 := by
  rw [Nat.mul_mod, Nat.pow_mod]
  simp [hu]

private theorem odd_of_mul_odd {a u : ℕ} (h : (a * u) % 2 = 1) : u % 2 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one u with h0 | h1
  · exfalso
    obtain ⟨k, rfl⟩ : ∃ k, u = 2 * k := ⟨u / 2, by omega⟩
    have h2 : a * (2 * k) = 2 * (a * k) := by ring
    rw [h2] at h
    omega
  · exact h1

private theorem inv_iter {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ k n, P n ↔ P (shortcutStep^[k] n)
  | 0, _ => Iff.rfl
  | k + 1, n => by
    rw [iterate_succ_apply]
    exact (hp n).trans (inv_iter hp k (shortcutStep n))

private theorem reach_inv (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
  rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
  exact (shortcutReachesOne_step_iff x).symm

private theorem reach_one : ReachesOne 1 := (reachesOne_iff_shortcut 1).mpr ⟨0, rfl⟩

/-- Halving `k` times: `2^k * u` links to `u`. -/
theorem link_halve_pow (e k u : ℕ) : Link e (2 ^ k * u) u := by
  induction k with
  | zero => rw [pow_zero, one_mul]; exact Link.refl u
  | succ k ih =>
    have h2 : 2 ^ (k + 1) * u = 2 * (2 ^ k * u) := by rw [pow_succ]; ring
    rw [h2]
    exact (link_of_step (ss_two_mul (2 ^ k * u))).trans ih

/-- **The paid step.** `2 m = 3^(e+1) v + 1` forces `v` odd and `shortcutStep (3^e v) = m`. -/
theorem link_paid_step (e m v : ℕ) (h : 2 * m = 3 ^ (e + 1) * v + 1) : Link e v m := by
  have hv : v % 2 = 1 := by
    refine odd_of_mul_odd (a := 3 ^ (e + 1)) ?_
    omega
  have hw : (3 ^ e * v) % 2 = 1 := odd_pow_three_mul e hv
  have hs : shortcutStep (3 ^ e * v) = m := by
    rw [ss_odd _ hw]
    have h3 : 3 ^ (e + 1) * v = 3 * (3 ^ e * v) := by rw [pow_succ]; ring
    rw [h3] at h
    omega
  exact (Link.paid v hv).trans (link_of_step hs)

/-- **Exact characterisation of "`MulPow e` suffices for every label".** -/
theorem mulPow_universal_iff_link (e : ℕ) :
    (∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) → P 1 → MulPow e P → ∀ n, 0 < n → P n)
      ↔ ∀ n, 0 < n → Link e 1 n := by
  constructor
  · intro H
    refine H (fun n => Link e 1 n) ?_ (Link.refl 1) ?_
    · intro n
      exact ⟨fun h => h.trans (Link.fwd n), fun h => h.trans (Link.bwd n)⟩
    · intro u hu h
      exact h.trans (Link.paid u hu)
  · intro H P hp h1 hM n hn
    exact link_sound hp e hM (H n hn) h1

/-- **For every `e`: Collatz is equivalent to `MulPow e ReachesOne` together with the label-free
link statement.** -/
theorem collatz_iff_mulPow_and_link (e : ℕ) :
    (∀ n, 0 < n → ReachesOne n) ↔ (MulPow e ReachesOne ∧ ∀ n, 0 < n → Link e 1 n) := by
  constructor
  · intro H
    refine ⟨?_, (mulPow_universal_iff_link e).mp ?_⟩
    · intro u hu _
      have h := odd_pow_three_mul e hu
      exact H (3 ^ e * u) (by omega)
    · intro P hp h1 _ n hn
      obtain ⟨k, hk⟩ := (reachesOne_iff_shortcut n).mp (H n hn)
      refine (inv_iter hp k n).mpr ?_
      rw [hk]; exact h1
  · rintro ⟨hM, hL⟩ n hn
    exact link_sound reach_inv e hM (hL n hn) reach_one

/-- **F1.** `n` links to `3^e * n` for every positive `n` (2-adic induction: halve, pay, double). -/
theorem link_mul_pow (e n : ℕ) (hn : 0 < n) : Link e n (3 ^ e * n) := by
  revert hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
      have hk : Link e k (3 ^ e * k) := ih k (by omega) (by omega)
      have e2 : 3 ^ e * (2 * k) = 2 * (3 ^ e * k) := by ring
      rw [e2]
      exact (link_of_step (ss_two_mul k)).trans
        (hk.trans (link_of_step_back (ss_two_mul (3 ^ e * k))))
    · exact Link.paid n h1

/-- **F2.** For `e ≥ 1`, `n ≡ 3 (mod 4)` and `2 n + 1 = 3^(e-1) u`: `3^e u = 3 (2 n + 1)`,
`T (6 n + 3) = 9 n + 5` and `T^2 (9 n + 5) = T^2 n`. -/
theorem link_half (e n u : ℕ) (he : 1 ≤ e) (h4 : n % 4 = 3) (h : 2 * n + 1 = 3 ^ (e - 1) * u) :
    Link e u n := by
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h
  obtain ⟨j, rfl⟩ : ∃ j, n = 4 * j + 3 := ⟨n / 4, by omega⟩
  have hu : u % 2 = 1 := by
    refine odd_of_mul_odd (a := 3 ^ d) ?_
    omega
  have heq : 3 ^ (d + 1) * u = 24 * j + 21 := by
    have h3 : 3 ^ (d + 1) * u = 3 * (3 ^ d * u) := by rw [pow_succ]; ring
    rw [h3, ← h]; omega
  have p0 : Link (d + 1) u (24 * j + 21) := by
    have hp := Link.paid (e := d + 1) u hu
    rw [heq] at hp
    exact hp
  have s1 : shortcutStep (24 * j + 21) = 36 * j + 32 := by
    rw [ss_odd _ (by omega)]; omega
  have s2 : shortcutStep (36 * j + 32) = 18 * j + 16 := by
    rw [ss_even _ (by omega)]; omega
  have s3 : shortcutStep (18 * j + 16) = 9 * j + 8 := by
    rw [ss_even _ (by omega)]; omega
  have r1 : shortcutStep (4 * j + 3) = 6 * j + 5 := by
    rw [ss_odd _ (by omega)]; omega
  have r2 : shortcutStep (6 * j + 5) = 9 * j + 8 := by
    rw [ss_odd _ (by omega)]; omega
  exact p0.trans ((link_of_step s1).trans ((link_of_step s2).trans ((link_of_step s3).trans
    ((link_of_step_back r2).trans (link_of_step_back r1)))))

/-- **F3.** `2^(i+1) n = 3^(e+1) v + 1`: the paid step lands on `m = 2^i n`, then halve. -/
theorem link_dyadic (e i n v : ℕ) (h : 2 ^ (i + 1) * n = 3 ^ (e + 1) * v + 1) : Link e v n := by
  have h2 : 2 * (2 ^ i * n) = 3 ^ (e + 1) * v + 1 := by
    rw [← h, pow_succ]; ring
  exact (link_paid_step e (2 ^ i * n) v h2).trans (link_halve_pow e i n)

/-- **F4.** `n` odd and `8 n + 1 = 3^(e+1) v`: the paid step lands on `m = 4 n + 1`, and
`T^3 (4 n + 1) = T n`. -/
theorem link_eighth (e n v : ℕ) (hn : n % 2 = 1) (h : 8 * n + 1 = 3 ^ (e + 1) * v) :
    Link e v n := by
  have p0 : Link e v (4 * n + 1) := link_paid_step e (4 * n + 1) v (by omega)
  have s1 : shortcutStep (4 * n + 1) = 6 * n + 2 := by
    rw [ss_odd _ (by omega)]; omega
  have s2 : shortcutStep (6 * n + 2) = 3 * n + 1 := by
    rw [ss_even _ (by omega)]; omega
  have s3 : shortcutStep (3 * n + 1) = (3 * n + 1) / 2 := ss_even _ (by omega)
  have r1 : shortcutStep n = (3 * n + 1) / 2 := ss_odd n hn
  exact p0.trans ((link_of_step s1).trans ((link_of_step s2).trans ((link_of_step s3).trans
    (link_of_step_back r1))))

/-- **Level 1, one descent.** Every `n ≡ 3 (mod 4)` is linked at level 1 from a smaller positive
`r`, by five direct cases on `n mod 9`. -/
theorem link_one_descent (n : ℕ) (h4 : n % 4 = 3) : ∃ r, 0 < r ∧ r < n ∧ Link 1 r n := by
  have h2 : (2 : ℕ) ^ (1 + 1) = 4 := by norm_num
  have h3 : (3 : ℕ) ^ (1 + 1) = 9 := by norm_num
  have hc : n % 3 = 2 ∨ n % 3 = 0 ∨ n % 9 = 7 ∨ n % 9 = 1 ∨ n % 9 = 4 := by omega
  rcases hc with c | c | c | c | c
  · -- `n ≡ 2 (mod 3)`: one backward step, `T ((2 n - 1) / 3) = n`
    refine ⟨(2 * n - 1) / 3, by omega, by omega, link_of_step ?_⟩
    rw [ss_odd _ (by omega)]; omega
  · -- `n ≡ 0 (mod 3)`: F1
    refine ⟨n / 3, by omega, by omega, ?_⟩
    have hl := link_mul_pow 1 (n / 3) (by omega)
    have hn3 : 3 ^ 1 * (n / 3) = n := by rw [pow_one]; omega
    rw [hn3] at hl
    exact hl
  · -- `n ≡ 7 (mod 9)`: F3 with `i = 1`
    refine ⟨(4 * n - 1) / 9, by omega, by omega, link_dyadic 1 1 n _ ?_⟩
    rw [h2, h3]; omega
  · -- `n ≡ 1 (mod 9)`: F4
    refine ⟨(8 * n + 1) / 9, by omega, by omega, link_eighth 1 n _ (by omega) ?_⟩
    rw [h3]; omega
  · -- `n ≡ 4 (mod 9)`: three shortcut steps from `(8 n - 5) / 9`
    obtain ⟨k, rfl⟩ : ∃ k, n = 9 * k + 4 := ⟨n / 9, by omega⟩
    refine ⟨8 * k + 3, by omega, by omega, ?_⟩
    have s1 : shortcutStep (8 * k + 3) = 12 * k + 5 := by
      rw [ss_odd _ (by omega)]; omega
    have s2 : shortcutStep (12 * k + 5) = 18 * k + 8 := by
      rw [ss_odd _ (by omega)]; omega
    have s3 : shortcutStep (18 * k + 8) = 9 * k + 4 := by
      rw [ss_even _ (by omega)]; omega
    exact (link_of_step s1).trans ((link_of_step s2).trans (link_of_step s3))

/-- **Level 1 is complete.** `Link 1 1 n` for every positive `n` (strong induction: even `n`,
`n ≡ 1 (mod 4)`, and `link_one_descent`). -/
theorem link_one_all (n : ℕ) (hn : 0 < n) : Link 1 1 n := by
  revert hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.lt_or_ge n 2 with h2 | h2
    · have e1 : n = 1 := by omega
      rw [e1]; exact Link.refl 1
    · rcases Nat.mod_two_eq_zero_or_one n with he | ho
      · have s : shortcutStep n = n / 2 := ss_even n he
        exact (ih (n / 2) (by omega) (by omega)).trans (link_of_step_back s)
      · have hc : n % 4 = 1 ∨ n % 4 = 3 := by omega
        rcases hc with h41 | h43
        · have s1 : shortcutStep n = (3 * n + 1) / 2 := ss_odd n ho
          have s2 : shortcutStep ((3 * n + 1) / 2) = (3 * n + 1) / 4 := by
            rw [ss_even _ (by omega)]; omega
          exact (ih ((3 * n + 1) / 4) (by omega) (by omega)).trans
            ((link_of_step_back s2).trans (link_of_step_back s1))
        · obtain ⟨r, hr0, hrn, hl⟩ := link_one_descent n h43
          exact (ih r hrn hr0).trans hl

end CollatzConjecture.MulPowLink
