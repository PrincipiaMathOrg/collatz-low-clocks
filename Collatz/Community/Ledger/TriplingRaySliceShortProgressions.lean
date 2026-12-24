import Collatz.Community.Ledger.TriplingOneFamilySparseRequests

/-!
# The ray-0 slice of the tripling sparse set holds only short progressions

Ray 0 of the paper request list sends the parent `B = 10 + 144k` to the source
`4B - 1 = 576k + 39`. Its slice of the sparse set is the set of `k` whose source survives
the paper test `drops s (Nat.size s) s = false`.

Main theorem `ray0_short_progression`: if `576 (a + 2^j d' u) + 39` survives for every
`u < L`, with `d'` odd, then `L * 2^(j+6) < 8 * 3^(j+6) + 2 * 2^(j+6)`. So a progression of
modulus `d = 2^j d'` inside the slice has length `O((3/2)^j) = O(d^0.585)`.

Proof (research note n-d530c974a9, section 4; Lean part lean-fd8740596fdf):
* all starts agree modulo `2^(j+6)`, so after `j+6` steps they form an affine family with
  odd slope;
* some `u` in `[2^m, 2^(m+1))` is then followed by `m` halvings;
* the bound `3·2^n·T^n x < 3^o (3x + 2^n)` puts that iterate strictly below the start,
  inside the test window.
-/

namespace CollatzConjecture.TriplingRaySliceShortProgressions

theorem step_even {x : ℕ} (h : x % 2 = 0) : shortcutStep x = x / 2 := by
  simp [shortcutStep, Nat.even_iff, h]

theorem step_odd {x : ℕ} (h : x % 2 = 1) : shortcutStep x = (3 * x + 1) / 2 := by
  simp [shortcutStep, Nat.even_iff, h]

theorem step_pos {x : ℕ} (hx : 0 < x) : 0 < shortcutStep x := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · rw [step_even h]; omega
  · rw [step_odd h]; omega

theorem iterate_pos {x : ℕ} (hx : 0 < x) : ∀ n, 0 < shortcutStep^[n] x
  | 0 => by simpa using hx
  | n + 1 => by
      rw [Function.iterate_succ_apply']
      exact step_pos (iterate_pos hx n)

/-- The number of odd points among the first `n` shortcut iterates of `x`. -/
def oddSteps (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => oddSteps x n + (if shortcutStep^[n] x % 2 = 1 then 1 else 0)

theorem oddSteps_le (x : ℕ) : ∀ n, oddSteps x n ≤ n
  | 0 => by simp [oddSteps]
  | n + 1 => by
      have := oddSteps_le x n
      simp only [oddSteps]
      split <;> omega

/-- Starts that agree modulo `2^N` have the same first `n ≤ N` parities, and the shortcut
iterates form an affine family. -/
theorem iterate_affine (x N y : ℕ) : ∀ n, n ≤ N →
    shortcutStep^[n] (x + 2 ^ N * y)
      = shortcutStep^[n] x + 3 ^ oddSteps x n * 2 ^ (N - n) * y := by
  intro n
  induction n with
  | zero => intro _; simp [oddSteps]
  | succ n ih =>
    intro hn
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
    have hp : 2 ^ (N - n) = 2 * 2 ^ (N - (n + 1)) := by
      rw [← pow_succ']
      congr 1
      omega
    simp only [oddSteps]
    rw [hp]
    generalize shortcutStep^[n] x = v
    generalize hK : 3 ^ oddSteps x n * 2 ^ (N - (n + 1)) * y = K
    have e1 : v + 3 ^ oddSteps x n * (2 * 2 ^ (N - (n + 1))) * y = v + 2 * K := by
      rw [← hK]; ring
    rw [e1]
    rcases Nat.mod_two_eq_zero_or_one v with hv | hv
    · rw [step_even (x := v + 2 * K) (by omega), step_even hv, if_neg (show ¬ (v % 2 = 1) by omega), add_zero, hK]
      omega
    · rw [step_odd (x := v + 2 * K) (by omega), step_odd hv, if_pos hv, pow_succ]
      have e2 : 3 ^ oddSteps x n * 3 * 2 ^ (N - (n + 1)) * y = 3 * K := by
        rw [← hK]; ring
      rw [e2]
      omega

/-- The classical size bound `2^n T^n(x) = 3^o x + ρ` with `3ρ < 3^o 2^n`, in integer form. -/
theorem iterate_bound (x : ℕ) : ∀ n,
    3 * 2 ^ n * shortcutStep^[n] x < 3 ^ oddSteps x n * (3 * x + 2 ^ n) := by
  intro n
  induction n with
  | zero =>
    simp only [oddSteps, Function.iterate_zero, id_eq, pow_zero]
    omega
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    simp only [oddSteps]
    generalize hv : shortcutStep^[n] x = v at ih ⊢
    rcases Nat.mod_two_eq_zero_or_one v with h | h
    · rw [step_even h, if_neg (show ¬ (v % 2 = 1) by omega), add_zero]
      have hv2 : v = 2 * (v / 2) := by omega
      generalize v / 2 = w at hv2 ⊢
      subst hv2
      rw [pow_succ]
      linarith [ih, Nat.zero_le (3 ^ oddSteps x n * 2 ^ n)]
    · rw [step_odd h, if_pos h, pow_succ, pow_succ]
      have hw : 2 * ((3 * v + 1) / 2) = 3 * v + 1 := by omega
      generalize (3 * v + 1) / 2 = w at hw ⊢
      have hw2 : 2 ^ n * (2 * w) = 2 ^ n * (3 * v + 1) := by rw [hw]
      have hQP : 2 ^ n ≤ 3 ^ oddSteps x n * 2 ^ n :=
        Nat.le_mul_of_pos_left _ (by positivity)
      linarith [ih, hw2, hQP]

/-- `m` halvings of `2^m k`. -/
theorem iterate_pow_two_mul : ∀ m k : ℕ, shortcutStep^[m] (2 ^ m * k) = k
  | 0, k => by simp
  | m + 1, k => by
      have e : 2 ^ (m + 1) * k = 2 * (2 ^ m * k) := by ring
      rw [Function.iterate_succ_apply, e, step_even (x := 2 * (2 ^ m * k)) (by omega),
        show 2 * (2 ^ m * k) / 2 = 2 ^ m * k by omega, iterate_pow_two_mul m k]

/-- An iterate inside the window that lies in `(0, n)` makes the paper test drop. -/
theorem drops_of_iterate (n : ℕ) : ∀ (f x i : ℕ), i ≤ f → 0 < shortcutStep^[i] x →
    shortcutStep^[i] x < n → TriplingOneFamilySparseRequests.drops n f x = true
  | 0, x, i, hi, h1, h2 => by
      have hi0 : i = 0 := by omega
      subst hi0
      simp only [Function.iterate_zero, id_eq] at h1 h2
      simp [TriplingOneFamilySparseRequests.drops, h1, h2]
  | f + 1, x, 0, _, h1, h2 => by
      simp only [Function.iterate_zero, id_eq] at h1 h2
      simp [TriplingOneFamilySparseRequests.drops, h1, h2]
  | f + 1, x, i + 1, hi, h1, h2 => by
      rw [Function.iterate_succ_apply] at h1 h2
      have := drops_of_iterate n f (shortcutStep x) i (by omega) h1 h2
      simp [TriplingOneFamilySparseRequests.drops, this]

/-- For odd `c`, some `u < 2^m` makes `A + c u` divisible by `2^m`. -/
theorem exists_kill (A c : ℕ) (hc : c % 2 = 1) : ∀ m, ∃ u, u < 2 ^ m ∧ 2 ^ m ∣ A + c * u
  | 0 => ⟨0, by simp, by simp⟩
  | m + 1 => by
      obtain ⟨u, hu, q, hq⟩ := exists_kill A c hc m
      rcases Nat.even_or_odd q with ⟨r, hr⟩ | ⟨r, hr⟩
      · refine ⟨u, by rw [pow_succ]; omega, r, ?_⟩
        rw [hq, hr, pow_succ]; ring
      · obtain ⟨t, ht⟩ : ∃ t, c = 2 * t + 1 := ⟨c / 2, by omega⟩
        refine ⟨u + 2 ^ m, by rw [pow_succ]; omega, r + t + 1, ?_⟩
        calc A + c * (u + 2 ^ m) = (A + c * u) + c * 2 ^ m := by ring
          _ = 2 ^ m * q + c * 2 ^ m := by rw [hq]
          _ = 2 ^ (m + 1) * (r + t + 1) := by rw [hr, ht, pow_succ]; ring

/-- **Short progressions on the ray-0 slice.** If the ray-0 sources `576 k + 39` survive the
paper test for all `k = a + 2^j d' u`, `u < L`, with `d'` odd, then
`L < 8 (3/2)^(j+6) + 2`. -/
theorem ray0_short_progression (a j d' L : ℕ) (hodd : d' % 2 = 1)
    (hall : ∀ u < L, TriplingOneFamilySparseRequests.drops (576 * (a + 2 ^ j * d' * u) + 39)
      (Nat.size (576 * (a + 2 ^ j * d' * u) + 39)) (576 * (a + 2 ^ j * d' * u) + 39) = false) :
    L * 2 ^ (j + 6) < 8 * 3 ^ (j + 6) + 2 * 2 ^ (j + 6) := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨N, hN⟩ : ∃ N, j + 6 = N := ⟨_, rfl⟩
  rw [hN] at hcon
  obtain ⟨o, ho_def⟩ : ∃ o, oddSteps (576 * a + 39) N = o := ⟨_, rfl⟩
  have ho : o ≤ N := by rw [← ho_def]; exact oddSteps_le _ N
  have hPN : 0 < 2 ^ N := by positivity
  have h3N : 0 < 3 ^ N := by positivity
  -- the number `m` of halvings needed
  have hex : ∃ m, 2 * 3 ^ o ≤ 2 ^ (N + m) :=
    ⟨2 * 3 ^ o, (Nat.lt_two_pow_self (n := 2 * 3 ^ o)).le.trans
      (Nat.pow_le_pow_right (by norm_num) (by omega))⟩
  obtain ⟨m, hm, hmin⟩ : ∃ m, 2 * 3 ^ o ≤ 2 ^ (N + m) ∧ ∀ m' < m, ¬ 2 * 3 ^ o ≤ 2 ^ (N + m') :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m' h => Nat.find_min hex h⟩
  have hLm : 2 ^ (m + 1) < L := by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      by_contra hle
      push_neg at hle
      have h2 : L * 2 ^ N ≤ 2 * 2 ^ N := Nat.mul_le_mul_right _ (by simpa using hle)
      omega
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have hlt := hmin m' (by omega)
      push_neg at hlt
      have h3o : 3 ^ o ≤ 3 ^ N := Nat.pow_le_pow_right (by norm_num) ho
      have e : 2 ^ (m' + 1 + 1) * 2 ^ N = 4 * 2 ^ (N + m') := by ring
      have h4 : 2 ^ (m' + 1 + 1) * 2 ^ N < L * 2 ^ N := by omega
      exact Nat.lt_of_mul_lt_mul_right h4
  -- an odd slope, and the start `u* = u0 + 2^m` followed by `m` halvings
  have h3 : Odd (3 : ℕ) := Nat.odd_iff.mpr rfl
  have h9 : Odd (9 * d') := (Nat.odd_iff.mpr rfl : Odd (9 : ℕ)).mul (Nat.odd_iff.mpr hodd)
  have hc : (3 ^ o * (9 * d')) % 2 = 1 := Nat.odd_iff.mp ((h3.pow).mul h9)
  obtain ⟨u0, hu0, k, hk⟩ :=
    exists_kill (shortcutStep^[N] (576 * a + 39)) (3 ^ o * (9 * d')) hc m
  have hlt2 : u0 + 2 ^ m < 2 ^ (m + 1) := by rw [pow_succ]; omega
  have hsurv := hall (u0 + 2 ^ m) (by omega)
  have hs : 576 * (a + 2 ^ j * d' * (u0 + 2 ^ m)) + 39
      = (576 * a + 39) + 2 ^ N * (9 * d' * (u0 + 2 ^ m)) := by
    rw [← hN]; ring
  rw [hs] at hsurv
  have hy1 : 2 ^ m ≤ 9 * d' * (u0 + 2 ^ m) :=
    le_trans (by omega) (Nat.le_mul_of_pos_left (u0 + 2 ^ m) (by omega : 0 < 9 * d'))
  generalize hy : 9 * d' * (u0 + 2 ^ m) = y at hsurv hy1
  -- the iterate after `N` steps is `2^m (k + c)`
  have hV : shortcutStep^[N] ((576 * a + 39) + 2 ^ N * y)
      = 2 ^ m * (k + 3 ^ o * (9 * d')) := by
    rw [iterate_affine _ N y N le_rfl, Nat.sub_self, pow_zero, mul_one, ho_def, ← hy]
    calc shortcutStep^[N] (576 * a + 39) + 3 ^ o * (9 * d' * (u0 + 2 ^ m))
        = (shortcutStep^[N] (576 * a + 39) + 3 ^ o * (9 * d') * u0)
            + 2 ^ m * (3 ^ o * (9 * d')) := by ring
      _ = 2 ^ m * k + 2 ^ m * (3 ^ o * (9 * d')) := by rw [hk]
      _ = 2 ^ m * (k + 3 ^ o * (9 * d')) := by ring
  have hX : shortcutStep^[m + N] ((576 * a + 39) + 2 ^ N * y) = k + 3 ^ o * (9 * d') := by
    rw [Function.iterate_add_apply, hV, iterate_pow_two_mul]
  have hsbig : 2 ^ (m + N) ≤ (576 * a + 39) + 2 ^ N * y := by
    have e : 2 ^ (m + N) = 2 ^ N * 2 ^ m := by ring
    rw [e]
    have := Nat.mul_le_mul_left (2 ^ N) hy1
    omega
  have hB := iterate_bound (576 * a + 39) N
  rw [ho_def] at hB
  have hBV : 3 * 2 ^ N * (2 ^ m * (k + 3 ^ o * (9 * d')))
      < 3 ^ o * (3 * ((576 * a + 39) + 2 ^ N * y) + 2 ^ N) := by
    rw [← hV, iterate_affine _ N y N le_rfl, Nat.sub_self, pow_zero, mul_one, ho_def]
    linarith [hB]
  generalize hxdef : k + 3 ^ o * (9 * d') = x at hX hBV
  generalize hsdef : (576 * a + 39) + 2 ^ N * y = s at hX hBV hsbig hsurv
  have hspos : 0 < s := lt_of_lt_of_le (by positivity) hsbig
  have hxpos : 0 < x := by rw [← hX]; exact iterate_pos hspos _
  have hsN : 2 ^ N ≤ s := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hsbig
  have hxlt : x < s := by
    by_contra hge
    push_neg at hge
    have hBV' : 3 * 2 ^ (N + m) * x < 3 ^ o * (3 * s + 2 ^ N) := by
      have e : 3 * 2 ^ (N + m) * x = 3 * 2 ^ N * (2 ^ m * x) := by rw [pow_add]; ring
      rw [e]; exact hBV
    have h1 : 2 * 3 ^ o * s ≤ 2 ^ (N + m) * s := Nat.mul_le_mul_right s hm
    have h2 : 2 ^ (N + m) * s ≤ 2 ^ (N + m) * x := Nat.mul_le_mul_left _ hge
    have h3 : 3 ^ o * 2 ^ N ≤ 3 ^ o * s := Nat.mul_le_mul_left _ hsN
    linarith [hBV', h1, h2, h3, Nat.zero_le (3 ^ o * s)]
  have hwin : m + N ≤ Nat.size s := by
    by_contra hw
    push_neg at hw
    have := Nat.size_le.mp hw.le
    omega
  have hdrop : TriplingOneFamilySparseRequests.drops s (Nat.size s) s = true :=
    drops_of_iterate s (Nat.size s) s (m + N) hwin (by rw [hX]; exact hxpos)
      (by rw [hX]; exact hxlt)
  rw [hsurv] at hdrop
  exact Bool.false_ne_true hdrop

end CollatzConjecture.TriplingRaySliceShortProgressions
