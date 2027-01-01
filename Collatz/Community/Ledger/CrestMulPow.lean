import Collatz.Community.Ledger.CrestClassSuffices

/-!
# Crest classes mod `4^(e+1)` in multiplicative form and `Collatz ⇔ R(u) → R(3u)`

Part `lean-64338cf62d8d` (source: note `n-80b95ab8ed`, sections 1 and 2).

For any shortcut-invariant label `P : ℕ → Prop` and every `e ≥ 1`:

* `crestJumpOn_iff_mulPow`: the tower jump on the single crest class
  `c ≡ 2 * 4^e + 1 (mod 4^(e+1))` (one crest in `4^e`) is equivalent to
  `MulPow e P : ∀ u, u % 2 = 1 → P u → P (3^e * u)`.
* `crestJumpOn_iff_affine`: the tower jump on the single crest class
  `c ≡ 1 (mod 4^e)` is equivalent to `∀ s > 0, P s → P (3^(e+1) * s + 2)`.
* `label_of_mulPow_one`: a shortcut-invariant label with `P 1` and `MulPow 1 P` holds on all
  positive integers (five-case strong induction).
* `collatz_iff_mul_three`: `(∀ n > 0, ReachesOne n) ↔ ∀ u, u % 2 = 1 → ReachesOne u → ReachesOne (3 * u)`.
-/

namespace CollatzConjecture.CrestMulPow

open Function TowerJumpIsCollatz CrestClassSuffices

/-- Multiplicative power-of-3 closure on odd numbers. -/
def MulPow (e : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ u, u % 2 = 1 → P u → P (3 ^ e * u)

private theorem inv_iter {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ k n, P n ↔ P (shortcutStep^[k] n)
  | 0, _ => Iff.rfl
  | k + 1, n => by
    rw [iterate_succ_apply]
    exact (hp n).trans (inv_iter hp k (shortcutStep n))

private theorem ss_two_mul (m : ℕ) : shortcutStep (2 * m) = m := by
  rw [ss_even (2 * m) (by omega)]; omega

private theorem ss_halve_pow (k u : ℕ) : shortcutStep^[k] (2 ^ k * u) = u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply, show 2 ^ (k + 1) * u = 2 * (2 ^ k * u) by ring,
      ss_two_mul, ih]

private theorem ss2_four_mul_add_one (y : ℕ) :
    shortcutStep^[2] (4 * y + 1) = 3 * y + 1 := by
  simp only [iterate_succ_apply, iterate_zero, id_eq]
  have e1 : shortcutStep (4 * y + 1) = 2 * (3 * y + 1) := by
    rw [ss_odd (4 * y + 1) (by omega)]; omega
  rw [e1, ss_two_mul]

private theorem ss_pow_four_add_one (k a : ℕ) :
    shortcutStep^[2 * k] (a * 4 ^ k + 1) = a * 3 ^ k + 1 := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, iterate_add_apply,
      show a * 4 ^ (k + 1) + 1 = 4 * (a * 4 ^ k) + 1 by ring,
      ss2_four_mul_add_one,
      show 3 * (a * 4 ^ k) + 1 = (3 * a) * 4 ^ k + 1 by ring,
      ih (3 * a)]
    ring

private theorem ss2_four_mul_add_two (y : ℕ) :
    shortcutStep^[2] (4 * y + 2) = 3 * y + 2 := by
  simp only [iterate_succ_apply, iterate_zero, id_eq]
  have e1 : shortcutStep (4 * y + 2) = 2 * y + 1 := by
    rw [ss_even (4 * y + 2) (by omega)]; omega
  have e2 : shortcutStep (2 * y + 1) = 3 * y + 2 := by
    rw [ss_odd (2 * y + 1) (by omega)]; omega
  rw [e1, e2]

private theorem ss_pow_four_add_two (k a : ℕ) :
    shortcutStep^[2 * k] (a * 4 ^ k + 2) = a * 3 ^ k + 2 := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, iterate_add_apply,
      show a * 4 ^ (k + 1) + 2 = 4 * (a * 4 ^ k) + 2 by ring,
      ss2_four_mul_add_two,
      show 3 * (a * 4 ^ k) + 2 = (3 * a) * 4 ^ k + 2 by ring,
      ih (3 * a)]
    ring

private theorem pow_four_eq_two_pow (e : ℕ) : 4 ^ e = 2 ^ (2 * e) := by
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]

private theorem four_le_pow_four {e : ℕ} (he : 1 ≤ e) : 4 ≤ 4 ^ e := by
  calc 4 = 4 ^ 1 := by norm_num
    _ ≤ 4 ^ e := Nat.pow_le_pow_right (by norm_num) he

private theorem four_dvd_pow_four {e : ℕ} (he : 1 ≤ e) : ∃ m, 4 ^ e = 4 * m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' he
  exact ⟨4 ^ k, by rw [pow_succ']⟩

private theorem pow_three_mul_mod_two (e : ℕ) {u : ℕ} (hu : u % 2 = 1) :
    (3 ^ e * u) % 2 = 1 := by
  rw [Nat.mul_mod, Nat.pow_mod]
  simp [hu]

private theorem ss_three_mul_add_one_odd {v : ℕ} (hv : v % 2 = 1) :
    shortcutStep (3 * v + 1) = shortcutStep v := by
  rw [ss_even (3 * v + 1) (by omega), ss_odd v hv]

private theorem mulPow_low_iff {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (e t : ℕ) :
    P (4 ^ (e + 1) * t + 2 * 4 ^ e + 1 - 1) ↔ P (2 * t + 1) := by
  have hsub : 4 ^ (e + 1) * t + 2 * 4 ^ e + 1 - 1 = 2 ^ (2 * e + 1) * (2 * t + 1) := by
    rw [Nat.add_sub_cancel, pow_succ', pow_succ', pow_four_eq_two_pow]
    ring
  rw [hsub, inv_iter hp (2 * e + 1), ss_halve_pow]

private theorem mulPow_high_iff {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (e t : ℕ) :
    P (3 * (4 ^ (e + 1) * t + 2 * 4 ^ e + 1) - 1) ↔ P (3 ^ e * (2 * t + 1)) := by
  set u := 2 * t + 1
  have hu : u % 2 = 1 := by omega
  have hsub : 3 * (4 ^ (e + 1) * t + 2 * 4 ^ e + 1) - 1 = 2 * ((3 * u) * 4 ^ e + 1) := by
    have h : 3 * (4 ^ (e + 1) * t + 2 * 4 ^ e + 1) = 2 * ((3 * u) * 4 ^ e + 1) + 1 := by
      dsimp only [u]; rw [pow_succ']; ring
    rw [h, Nat.add_sub_cancel]
  rw [hsub, hp, ss_two_mul, inv_iter hp (2 * e), ss_pow_four_add_one]
  have hmul : (3 * u) * 3 ^ e + 1 = 3 * (3 ^ e * u) + 1 := by ring
  rw [hmul, hp (3 * (3 ^ e * u) + 1), ss_three_mul_add_one_odd (pow_three_mul_mod_two e hu)]
  exact (hp (3 ^ e * u)).symm

/-- **(1) Multiplicative form of the crest class `c ≡ 2 * 4^e + 1 (mod 4^(e+1))`.**
For every `e ≥ 1`, the tower jump on this single crest class is equivalent to
`MulPow e P : ∀ u, u % 2 = 1 → P u → P (3^e * u)`. -/
theorem crestJumpOn_iff_mulPow {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (e : ℕ) (he : 1 ≤ e) :
    CrestClassSuffices.CrestJumpOn (4 ^ (e + 1)) [2 * 4 ^ e + 1] P ↔ MulPow e P := by
  have h4ge : 4 ≤ 4 ^ e := four_le_pow_four he
  obtain ⟨m4, hm4⟩ := four_dvd_pow_four he
  constructor
  · intro hJ u hu hPu
    set t := u / 2
    have hu_eq : u = 2 * t + 1 := by omega
    set c := 4 ^ (e + 1) * t + 2 * 4 ^ e + 1
    have h5 : 5 ≤ c := by
      dsimp only [c]; omega
    have hc4 : c % 4 = 1 := by
      have hce : c = 4 * (4 ^ e * t + 2 * m4) + 1 := by
        dsimp only [c]
        rw [pow_succ', hm4]
        ring
      rw [hce]; omega
    have hmod : c % 4 ^ (e + 1) ∈ [2 * 4 ^ e + 1] := by
      simp only [List.mem_singleton]
      have hlt : 2 * 4 ^ e + 1 < 4 ^ (e + 1) := by
        rw [pow_succ']; omega
      have hadd : c = 4 ^ (e + 1) * t + (2 * 4 ^ e + 1) := by dsimp only [c]; omega
      rw [hadd, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    have hlow : P (c - 1) := (mulPow_low_iff hp e t).mpr (hu_eq ▸ hPu)
    have hhigh : P (3 * c - 1) := hJ c h5 hc4 hmod hlow
    have hres : P (3 ^ e * (2 * t + 1)) := (mulPow_high_iff hp e t).mp hhigh
    rwa [← hu_eq] at hres
  · intro hM c _ _ hmod hlow
    simp only [List.mem_singleton] at hmod
    set t := c / 4 ^ (e + 1)
    have hc : c = 4 ^ (e + 1) * t + 2 * 4 ^ e + 1 := by
      have hdiv : 4 ^ (e + 1) * t + c % 4 ^ (e + 1) = c := Nat.div_add_mod c (4 ^ (e + 1))
      rw [hmod] at hdiv
      rw [← hdiv]; ring
    rw [hc] at hlow ⊢
    have hPu : P (2 * t + 1) := (mulPow_low_iff hp e t).mp hlow
    have hP3 : P (3 ^ e * (2 * t + 1)) := hM (2 * t + 1) (by omega) hPu
    exact (mulPow_high_iff hp e t).mpr hP3

private theorem affine_low_iff {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (e s : ℕ) :
    P (4 ^ e * s + 1 - 1) ↔ P s := by
  rw [Nat.add_sub_cancel, pow_four_eq_two_pow, inv_iter hp (2 * e), ss_halve_pow]

private theorem affine_high_iff {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (e s : ℕ) :
    P (3 * (4 ^ e * s + 1) - 1) ↔ P (3 ^ (e + 1) * s + 2) := by
  have hsub : 3 * (4 ^ e * s + 1) - 1 = (3 * s) * 4 ^ e + 2 := by
    have h : 3 * (4 ^ e * s + 1) = ((3 * s) * 4 ^ e + 2) + 1 := by ring
    rw [h, Nat.add_sub_cancel]
  rw [hsub, inv_iter hp (2 * e), ss_pow_four_add_two]
  have hmul : (3 * s) * 3 ^ e + 2 = 3 ^ (e + 1) * s + 2 := by rw [pow_succ']; ring
  rw [hmul]

/-- **(2) Affine form of the crest class `c ≡ 1 (mod 4^e)`.**
For every `e ≥ 1`, the tower jump on this single crest class is equivalent to
`∀ s > 0, P s → P (3^(e+1) * s + 2)`. -/
theorem crestJumpOn_iff_affine {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (e : ℕ) (he : 1 ≤ e) :
    CrestClassSuffices.CrestJumpOn (4 ^ e) [1] P ↔
      ∀ s, 0 < s → P s → P (3 ^ (e + 1) * s + 2) := by
  have h4ge : 4 ≤ 4 ^ e := four_le_pow_four he
  obtain ⟨m4, hm4⟩ := four_dvd_pow_four he
  constructor
  · intro hJ s hs hPs
    set c := 4 ^ e * s + 1
    have h5 : 5 ≤ c := by
      dsimp only [c]
      have : 4 ≤ 4 ^ e * s := Nat.le_trans h4ge (Nat.le_mul_of_pos_right _ hs)
      omega
    have hc4 : c % 4 = 1 := by
      have hce : c = 4 * (m4 * s) + 1 := by dsimp only [c]; rw [hm4]; ring
      rw [hce]; omega
    have hmod : c % 4 ^ e ∈ [1] := by
      simp only [List.mem_singleton]
      dsimp only [c]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hlow : P (c - 1) := (affine_low_iff hp e s).mpr hPs
    have hhigh : P (3 * c - 1) := hJ c h5 hc4 hmod hlow
    exact (affine_high_iff hp e s).mp hhigh
  · intro hA c h5 _ hmod hlow
    simp only [List.mem_singleton] at hmod
    set s := c / 4 ^ e
    have hc : c = 4 ^ e * s + 1 := by
      have hdiv : 4 ^ e * s + c % 4 ^ e = c := Nat.div_add_mod c (4 ^ e)
      rw [hmod] at hdiv
      exact hdiv.symm
    have hs : 0 < s := by
      refine Nat.pos_of_ne_zero fun hs0 => ?_
      rw [hs0, Nat.mul_zero, Nat.zero_add] at hc
      omega
    rw [hc] at hlow ⊢
    have hPs : P s := (affine_low_iff hp e s).mp hlow
    have hP3 : P (3 ^ (e + 1) * s + 2) := hA s hs hPs
    exact (affine_high_iff hp e s).mpr hP3

/-- **(3) Five-case strong induction for `MulPow 1 P`.**
A shortcut-invariant label `P` with `P 1` and `∀ u odd, P u → P (3 * u)` holds on every positive
integer. -/
theorem label_of_mulPow_one {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (h : MulPow 1 P) (h1 : P 1) : ∀ n, 0 < n → P n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.lt_or_ge n 2 with h2 | h2
    · have e : n = 1 := by omega
      rw [e]; exact h1
    · rcases Nat.mod_two_eq_zero_or_one n with he | ho
      · -- Case 1: n even
        have e : shortcutStep n = n / 2 := ss_even n he
        have hh : P (n / 2) := ih (n / 2) (by omega) (by omega)
        rw [← e] at hh
        exact (hp n).mpr hh
      · have h4 : n % 4 = 1 ∨ n % 4 = 3 := by omega
        rcases h4 with h41 | h43
        · -- Case 2: n ≡ 1 (mod 4)
          have e1 : shortcutStep n = (3 * n + 1) / 2 := ss_odd n ho
          have e2 : shortcutStep ((3 * n + 1) / 2) = (3 * n + 1) / 4 := by
            rw [ss_even ((3 * n + 1) / 2) (by omega)]; omega
          have hq : P ((3 * n + 1) / 4) := ih ((3 * n + 1) / 4) (by omega) (by omega)
          rw [← e2] at hq
          have hq1 : P ((3 * n + 1) / 2) := (hp _).mpr hq
          rw [← e1] at hq1
          exact (hp n).mpr hq1
        · have h3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
          rcases h3 with h30 | h31 | h32
          · -- Case 3: n ≡ 3 (mod 4), n ≡ 0 (mod 3)
            have hu : P (n / 3) := ih (n / 3) (by omega) (by omega)
            have hmul : P (3 ^ 1 * (n / 3)) := h (n / 3) (by omega) hu
            have heq : 3 ^ 1 * (n / 3) = n := by rw [pow_one]; omega
            rwa [heq] at hmul
          · -- Case 5: n ≡ 3 (mod 4), n ≡ 1 (mod 3)
            set u := (2 * n + 1) / 3
            have hu : P u := ih u (by omega) (by omega)
            have h3u : P (3 ^ 1 * u) := h u (by omega) hu
            have heq1 : 3 ^ 1 * u = 2 * n + 1 := by rw [pow_one]; dsimp only [u]; omega
            rw [heq1] at h3u
            have h9u : P (3 ^ 1 * (2 * n + 1)) := h (2 * n + 1) (by omega) h3u
            have heq2 : 3 ^ 1 * (2 * n + 1) = 6 * n + 3 := by rw [pow_one]; omega
            rw [heq2] at h9u
            have s1 : shortcutStep (6 * n + 3) = 9 * n + 5 := by
              rw [ss_odd (6 * n + 3) (by omega)]; omega
            have s2 : shortcutStep (9 * n + 5) = (9 * n + 5) / 2 := by
              rw [ss_even (9 * n + 5) (by omega)]
            have s3 : shortcutStep ((9 * n + 5) / 2) = (9 * n + 5) / 4 := by
              rw [ss_even ((9 * n + 5) / 2) (by omega)]; omega
            have r1 : shortcutStep n = (3 * n + 1) / 2 := ss_odd n ho
            have r2 : shortcutStep ((3 * n + 1) / 2) = (9 * n + 5) / 4 := by
              rw [ss_odd ((3 * n + 1) / 2) (by omega)]; omega
            have p1 : P (9 * n + 5) := s1 ▸ (hp (6 * n + 3)).mp h9u
            have p2 : P ((9 * n + 5) / 2) := s2 ▸ (hp (9 * n + 5)).mp p1
            have p3 : P ((9 * n + 5) / 4) := s3 ▸ (hp ((9 * n + 5) / 2)).mp p2
            rw [← r2] at p3
            have q1 : P ((3 * n + 1) / 2) := (hp _).mpr p3
            rw [← r1] at q1
            exact (hp n).mpr q1
          · -- Case 4: n ≡ 3 (mod 4), n ≡ 2 (mod 3)
            set m := (2 * n - 1) / 3
            have hm : P m := ih m (by omega) (by omega)
            have e : shortcutStep m = n := by
              rw [ss_odd m (by omega)]; dsimp only [m]; omega
            have t := (hp m).mp hm
            rwa [e] at t

private theorem reach_inv (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
  rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
  exact (shortcutReachesOne_step_iff x).symm

private theorem reach_one : ReachesOne 1 := (reachesOne_iff_shortcut 1).mpr ⟨0, rfl⟩

/-- **(4) `Collatz ⇔ R(u) → R(3u)` on odd `u`.** -/
theorem collatz_iff_mul_three :
    (∀ n, 0 < n → ReachesOne n) ↔ ∀ u, u % 2 = 1 → ReachesOne u → ReachesOne (3 * u) := by
  constructor
  · intro H u hu _
    exact H (3 * u) (by omega)
  · intro h
    refine label_of_mulPow_one reach_inv ?_ reach_one
    intro u hu hr
    simpa [pow_one] using h u hu hr

end CollatzConjecture.CrestMulPow
