import Collatz.Ledger.ExitCheck
import Collatz.Ledger.ProtectedShortcutClocks

/-!
# Elementary lower bounds for finite exit-certificate horizons

Formalizes the growing-prefix argument in finite-exit-certificates.md.
If t >= 2 and 3 * 2^t <= X, a successful Boolean exit certificate at
cutoff X must satisfy 2*t < max H C. No analytic input is used.
-/

namespace CollatzConjecture.ExitHorizonBounds

open Function

theorem ordinary_two_eq_shortcut {n : ℕ} (h : ¬ Even n) :
    collatzStep^[2] n = shortcutStep n := by
  have he : Even (3 * n + 1) := by
    rw [Nat.even_iff] at *
    omega
  simp [show (2 : ℕ) = 1 + 1 from rfl, iterate_succ_apply',
    collatzStep, shortcutStep, h, he]

theorem ordinary_even_time {t x i : ℕ} (h : AllOddShortcutPrefix t x) (hi : i ≤ t) :
    collatzStep^[2 * i] x = shortcutStep^[i] x := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hodd : ¬ Even (shortcutStep^[i] x) := h i (by omega)
    rw [show 2 * (i + 1) = 2 + 2 * i by omega, iterate_add_apply,
      ih (by omega), ordinary_two_eq_shortcut hodd, iterate_succ_apply']

/-- The odd-departure endpoints of a finite all-odd shortcut prefix are strictly increasing. -/
theorem shortcut_strict_growth {t x : ℕ} (_hx : 1 < x)
    (h : AllOddShortcutPrefix t x) :
    ∀ i j, i < j → j ≤ t → shortcutStep^[i] x < shortcutStep^[j] x := by
  let u := fun i : ℕ => shortcutStep^[i] x
  have hlo (i : ℕ) (hi : i ≤ t) : x ≤ u i :=
    le_shortcutIterate_of_allOdd (fun k hk => h k (by omega))
  have hs (i : ℕ) (hi : i < t) : 2 * u (i + 1) = 3 * u i + 1 := by
    have ho := h i hi
    dsimp only [u]
    rw [iterate_succ_apply', shortcutStep, ite_eq_right ho]
    rw [Nat.even_iff] at ho
    omega
  have hinc (i : ℕ) (hi : i < t) : u i < u (i + 1) := by
    have := hlo i (by omega)
    have := hs i hi
    omega
  have hmono (i j : ℕ) (hij : i ≤ j) (hj : j ≤ t) : u i ≤ u j := by
    induction j with
    | zero =>
      have : i = 0 := by omega
      subst i
      exact le_rfl
    | succ j ih =>
      by_cases he : i = j + 1
      · subst i
        exact le_rfl
      · exact (ih (by omega) (by omega)).trans (hinc j (by omega)).le
  intro i j hij hj
  exact (hinc i (by omega)).trans_le (hmono (i + 1) j (by omega) hj)

/-- No shortcut endpoint is twice another endpoint of the same all-odd prefix. -/
theorem shortcut_ne_double {t x : ℕ} (hx : 1 < x)
    (h : AllOddShortcutPrefix t x) {i j : ℕ} (hi : i ≤ t) (hj : j ≤ t) :
    shortcutStep^[j] x ≠ 2 * shortcutStep^[i] x := by
  let u := fun i : ℕ => shortcutStep^[i] x
  have hlo (k : ℕ) (hk : k ≤ t) : x ≤ u k :=
    le_shortcutIterate_of_allOdd (fun m hm => h m (by omega))
  have hs (k : ℕ) (hk : k < t) : 2 * u (k + 1) = 3 * u k + 1 := by
    have ho := h k hk
    dsimp only [u]
    rw [iterate_succ_apply', shortcutStep, ite_eq_right ho]
    rw [Nat.even_iff] at ho
    omega
  have hm (a b : ℕ) (hab : a ≤ b) (hb : b ≤ t) : u a ≤ u b := by
    rcases lt_or_eq_of_le hab with hh | hh
    · exact (shortcut_strict_growth hx h a b hh hb).le
    · subst a
      exact le_rfl
  change u j ≠ 2 * u i
  intro he
  by_cases hji : j ≤ i
  · have := hm j i hji hi
    have := hlo i hi
    omega
  · by_cases hnext : j = i + 1
    · subst j
      have := hs i (by omega)
      have := hlo i hi
      omega
    · have h1 := hs i (by omega)
      have h2 := hs (i + 1) (by omega)
      change 2 * u (i + 2) = 3 * u (i + 1) + 1 at h2
      have h3 := hm (i + 2) j (by omega) hj
      omega

theorem ordinary_time_cases {t x k : ℕ} (h : AllOddShortcutPrefix t x)
    (hk : k ≤ 2 * t) :
    (∃ i, i ≤ t ∧ k = 2 * i ∧ collatzStep^[k] x = shortcutStep^[i] x) ∨
    (∃ i, i < t ∧ k = 2 * i + 1 ∧
      collatzStep^[k] x = 2 * shortcutStep^[i + 1] x) := by
  by_cases he : k % 2 = 0
  · have heq : k = 2 * (k / 2) := by omega
    refine Or.inl ⟨k / 2, by omega, heq, ?_⟩
    calc
      collatzStep^[k] x = collatzStep^[2 * (k / 2)] x := congrArg (fun m => collatzStep^[m] x) heq
      _ = shortcutStep^[k / 2] x := ordinary_even_time h (by omega)
  · have heq : k = 2 * (k / 2) + 1 := by omega
    have hi : k / 2 < t := by omega
    have ho := h (k / 2) hi
    have hs : 2 * shortcutStep^[k / 2 + 1] x =
        3 * shortcutStep^[k / 2] x + 1 := by
      rw [iterate_succ_apply', shortcutStep, ite_eq_right ho]
      rw [Nat.even_iff] at ho
      omega
    refine Or.inr ⟨k / 2, hi, heq, ?_⟩
    calc
      collatzStep^[k] x = collatzStep^[2 * (k / 2) + 1] x :=
        congrArg (fun m => collatzStep^[m] x) heq
      _ = 3 * shortcutStep^[k / 2] x + 1 := by
        rw [iterate_succ_apply', ordinary_even_time h (by omega), collatzStep, ite_eq_right ho]
      _ = 2 * shortcutStep^[k / 2 + 1] x := hs.symm

/-- The ordinary orbit has no repeated state through time 2*t. -/
theorem ordinary_prefix_injective {t x i j : ℕ} (hx : 1 < x)
    (h : AllOddShortcutPrefix t x) (hi : i ≤ 2 * t) (hj : j ≤ 2 * t)
    (he : collatzStep^[i] x = collatzStep^[j] x) : i = j := by
  have hu {a b : ℕ} (ha : a ≤ t) (hb : b ≤ t)
      (he : shortcutStep^[a] x = shortcutStep^[b] x) : a = b := by
    rcases lt_trichotomy a b with hh | hh | hh
    · exact False.elim ((Nat.ne_of_lt (shortcut_strict_growth hx h a b hh hb)) he)
    · exact hh
    · exact False.elim ((Nat.ne_of_gt (shortcut_strict_growth hx h b a hh ha)) he)
  rcases ordinary_time_cases h hi with ⟨a, ha, hia, hsa⟩ | ⟨a, ha, hia, hsa⟩ <;>
    rcases ordinary_time_cases h hj with ⟨b, hb, hjb, hsb⟩ | ⟨b, hb, hjb, hsb⟩
  · have hab := hu ha hb (hsa.symm.trans (he.trans hsb))
    omega
  · exact False.elim (shortcut_ne_double hx h (by omega : b + 1 ≤ t) ha
      (hsa.symm.trans (he.trans hsb)))
  · exact False.elim (shortcut_ne_double hx h (by omega : a + 1 ≤ t) hb
      (hsb.symm.trans (he.symm.trans hsa)))
  · have hab : shortcutStep^[a + 1] x = shortcutStep^[b + 1] x := by
      have := hsa.symm.trans (he.trans hsb)
      omega
    have := hu (by omega : a + 1 ≤ t) (by omega : b + 1 ≤ t) hab
    omega


/-- Every positive ordinary time through 2*t lies above the departure cutoff. -/
theorem ordinary_prefix_above {X t x : ℕ} (ht : 0 < t) (hx : 1 < x)
    (h : AllOddShortcutPrefix t x) (hband : 2 * X < 3 * x + 1) :
    ∀ k, 0 < k → k ≤ 2 * t → X < collatzStep^[k] x := by
  have hfirst : X < shortcutStep x := by
    have ho : ¬ Even x := by simpa using h 0 ht
    rw [shortcutStep, ite_eq_right ho]
    rw [Nat.even_iff] at ho
    omega
  have hlarge (i : ℕ) (hi : 0 < i) (hit : i ≤ t) :
      X < shortcutStep^[i] x := by
    rcases eq_or_lt_of_le (show 1 ≤ i by omega) with he | he
    · have : i = 1 := by omega
      simpa [this] using hfirst
    · exact hfirst.trans (by simpa using shortcut_strict_growth hx h 1 i he hit)
  intro k hk hkt
  rcases ordinary_time_cases h hkt with ⟨i, hi, he, hs⟩ | ⟨i, hi, he, hs⟩
  · rw [hs]
    exact hlarge i (by omega) hi
  · rw [hs]
    have := hlarge (i + 1) (by omega) (by omega)
    omega

/-- Elementary part of finite-exit-certificates.md, with all quantifiers explicit. -/
theorem no_return_or_repeat {X t x : ℕ} (ht : 0 < t) (hx : 1 < x)
    (hdiv : 2 ^ t ∣ x + 1) (hband : 2 * X < 3 * x + 1) :
    ¬ ReturnOrRepeat X (2 * t) x := by
  have h := allOddShortcutPrefix_of_dvd_add_one hdiv
  rintro (⟨j, hj, hjt, hr⟩ | ⟨i, j, hij, hjt, he⟩)
  · have := ordinary_prefix_above ht hx h hband j hj hjt
    omega
  · have := ordinary_prefix_injective hx h (by omega) hjt he
    omega

/-- There is a suitable forced prefix in the top third of every sufficiently large cutoff. -/
theorem exists_departure_band_start {X t : ℕ} (ht : 2 ≤ t) (hX : 3 * 2 ^ t ≤ X) :
    ∃ x, 1 < x ∧ x ≤ X ∧ 2 ^ t ∣ x + 1 ∧ 2 * X < 3 * x + 1 := by
  let d := 2 ^ t
  have hd : 4 ≤ d := by
    simpa [d] using Nat.pow_le_pow_right (by decide : 0 < 2) ht
  have hr : (X + 1) % d < d := Nat.mod_lt _ (by omega)
  have he := Nat.mod_add_div (X + 1) d
  let x := d * ((X + 1) / d) - 1
  have hprod : 1 ≤ d * ((X + 1) / d) := by
    change 3 * d ≤ X at hX
    omega
  have hx : x + 1 = d * ((X + 1) / d) := Nat.sub_add_cancel hprod
  refine ⟨x, ?_, ?_, ⟨(X + 1) / d, hx⟩, ?_⟩ <;>
    change 3 * d ≤ X at hX <;> omega

/-- A successful checker needs a combined filter/witness horizon greater than 2*t. -/
theorem exit_certificate_horizon_gt {X H C t : ℕ} (ht : 2 ≤ t)
    (hX : 3 * 2 ^ t ≤ X) (hcheck : exitCertificateCheck X H C = true) :
    2 * t < max H C := by
  obtain ⟨x, hx, hxX, hd, hb⟩ := exists_departure_band_start ht hX
  have hno := no_return_or_repeat (by omega : 0 < t) hx hd hb
  have hcert := returnOrRepeat_of_exit_checks (by omega : 0 < X)
    ((exitCertificateCheck_spec X H C).mp hcheck) x hxX
  by_contra hsmall
  have hm : max (max 3 H) C ≤ 2 * t := by omega
  exact hno (returnOrRepeat_mono hm hcert)

theorem exit_certificate_check_false {X H C t : ℕ} (ht : 2 ≤ t)
    (hX : 3 * 2 ^ t ≤ X) (hH : H ≤ 2 * t) (hC : C ≤ 2 * t) :
    exitCertificateCheck X H C = false := by
  cases hc : exitCertificateCheck X H C with
  | false => rfl
  | true =>
    have := exit_certificate_horizon_gt ht hX hc
    omega

end CollatzConjecture.ExitHorizonBounds
