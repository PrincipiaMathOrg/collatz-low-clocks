import Collatz.Community.Ledger.TriplingOneFamilySparseRequests

/-! # Survivor occupancy on affine rays via forced parities (n-466193fab7)

For a source ray `n = x + u t` with `2^w ∥ u`, the first `w` shortcut parities of `n` are those
of `x`. Survival is the exact one-family test `drops n (Nat.size n) n = false`.

* `finite_test`: if some `i ≤ w` has `shortcutSlope i x < 2^i`, every surviving `n` on the ray
  satisfies `n ≤ max (2^(i-1) - 1) ((2^i T^i(x) - A x) / (2^i - A))`, `A = shortcutSlope i x`.
* `occupancy`: otherwise, for `k = b + d t` with `d > 0`, there are `C, s₀` such that for every
  `s ≥ s₀` the number of surviving `t` with `2^(s-1) ≤ k < 2^s` is at least `|words (s - C)|`,
  the number of binary words of length `s - C` whose every prefix of length `j` has
  `2^j ≤ 2·3^(ones)`.
* `dichotomy`: the two together.

Occupancy only: nothing here infers payment from survival. -/

namespace CollatzConjecture.AffineRaySurvivorOccupancy

open Function
open TriplingOneFamilySparseRequests (drops)

/-- The exact one-family survival test (fuel `Nat.size`). -/
def Survives (n : ℕ) : Prop := drops n (Nat.size n) n = false

instance : DecidablePred Survives := fun n => by unfold Survives; infer_instance

theorem drops_false_iff (n : ℕ) : ∀ f y, drops n f y = false ↔
    ∀ j ≤ f, ¬(0 < shortcutStep^[j] y ∧ shortcutStep^[j] y < n)
  | 0, y => by
    simp only [drops, decide_eq_false_iff_not]
    constructor
    · intro h j hj
      obtain rfl : j = 0 := by omega
      simpa using h
    · intro h; simpa using h 0 le_rfl
  | f+1, y => by
    rw [drops, Bool.or_eq_false_iff, decide_eq_false_iff_not, drops_false_iff n f]
    constructor
    · rintro ⟨h0, h⟩ j hj
      cases j with
      | zero => simpa using h0
      | succ j => rw [iterate_succ_apply]; exact h j (by omega)
    · intro h
      refine ⟨by simpa using h 0 (by omega), fun j hj => ?_⟩
      have := h (j+1) (by omega)
      rwa [iterate_succ_apply] at this

/-! ## Slopes -/

theorem slope_odd : ∀ k n, Odd (shortcutSlope k n)
  | 0, n => by simp [shortcutSlope]
  | k+1, n => by
    show Odd ((if Even n then 1 else 3) * shortcutSlope k (shortcutStep n))
    split_ifs
    · simpa using slope_odd k _
    · exact (by decide : Odd 3).mul (slope_odd k _)

theorem slope_pos (k n : ℕ) : 0 < shortcutSlope k n := (slope_odd k n).pos

theorem slope_add (b : ℕ) : ∀ a n, shortcutSlope (a+b) n =
    shortcutSlope a n * shortcutSlope b (shortcutStep^[a] n)
  | 0, n => by simp [shortcutSlope]
  | a+1, n => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    show (if Even n then 1 else 3) * shortcutSlope (a+b) (shortcutStep n) =
      (if Even n then 1 else 3) * shortcutSlope a (shortcutStep n) *
        shortcutSlope b (shortcutStep^[a+1] n)
    rw [slope_add b a, iterate_succ_apply, mul_assoc]

private theorem step_add_double (r t : ℕ) :
    shortcutStep (r + 2 * t) = shortcutStep r + (if Even r then 1 else 3) * t := by
  have he : Even (r + 2 * t) ↔ Even r := by simp only [Nat.even_iff]; omega
  simp only [shortcutStep, he]
  split_ifs <;> omega

theorem slope_mod : ∀ k r t, shortcutSlope k (r + 2^k * t) = shortcutSlope k r
  | 0, r, t => rfl
  | k+1, r, t => by
    have e : r + 2^(k+1) * t = r + 2 * (2^k * t) := by ring
    have he : Even (r + 2 * (2^k * t)) ↔ Even r := by
      generalize 2^k * t = X; simp only [Nat.even_iff]; omega
    show (if Even (r + 2^(k+1)*t) then 1 else 3) * shortcutSlope k (shortcutStep (r + 2^(k+1)*t)) =
      (if Even r then 1 else 3) * shortcutSlope k (shortcutStep r)
    rw [e, step_add_double]
    have hc : (if Even (r + 2 * (2^k * t)) then 1 else 3) = (if Even r then 1 else 3) := by
      simp only [he]
    rw [hc, show (if Even r then 1 else 3) * (2^k * t) = 2^k * ((if Even r then 1 else 3) * t) by ring,
      slope_mod k]

theorem slope_mul_le : ∀ k n, shortcutSlope k n * n ≤ 2^k * shortcutStep^[k] n
  | 0, n => by simp [shortcutSlope]
  | k+1, n => by
    have ih := slope_mul_le k (shortcutStep n)
    have step : (if Even n then 1 else 3) * n ≤ 2 * shortcutStep n := by
      unfold shortcutStep
      split_ifs with h
      · rw [Nat.even_iff] at h; omega
      · omega
    calc shortcutSlope (k+1) n * n
        = shortcutSlope k (shortcutStep n) * ((if Even n then 1 else 3) * n) := by
          show (if Even n then 1 else 3) * shortcutSlope k (shortcutStep n) * n = _; ring
      _ ≤ shortcutSlope k (shortcutStep n) * (2 * shortcutStep n) := Nat.mul_le_mul_left _ step
      _ = 2 * (shortcutSlope k (shortcutStep n) * shortcutStep n) := by ring
      _ ≤ 2 * (2^k * shortcutStep^[k] (shortcutStep n)) := Nat.mul_le_mul_left _ ih
      _ = 2^(k+1) * shortcutStep^[k+1] n := by rw [iterate_succ_apply, pow_succ]; ring

/-- Survival from slopes: if every prefix up to the binary horizon has slope at least `2^j`. -/
theorem survives_of_slope {n : ℕ} (h : ∀ j ≤ Nat.size n, 2^j ≤ shortcutSlope j n) :
    Survives n := by
  unfold Survives
  rw [drops_false_iff]
  rintro j hj ⟨-, lt⟩
  have a := slope_mul_le j n
  have b := Nat.mul_le_mul_right n (h j hj)
  have c := Nat.le_of_mul_le_mul_left (le_trans b a) (by positivity)
  omega

/-! ## The finite test -/

theorem finite_test {x u i : ℕ} (hi : 2^i ∣ u) (slow : shortcutSlope i x < 2^i) (t : ℕ)
    (surv : Survives (x + u*t)) :
    x + u*t ≤ max (2^(i-1) - 1)
      ((2^i * shortcutStep^[i] x - shortcutSlope i x * x) / (2^i - shortcutSlope i x)) := by
  obtain ⟨u', rfl⟩ := hi
  set n := x + 2^i * u' * t with hn
  by_cases small : Nat.size n < i
  · apply le_max_of_le_left
    have h1 := Nat.lt_size_self n
    have h2 : 2^(Nat.size n) ≤ 2^(i-1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  apply le_max_of_le_right
  have hs := (drops_false_iff n _ n).mp surv i (by omega)
  have it : shortcutStep^[i] n = shortcutStep^[i] x + shortcutSlope i x * (u' * t) := by
    rw [hn, mul_assoc, shortcutIterate_add_pow]
  by_cases n0 : n = 0
  · rw [n0]; exact Nat.zero_le _
  have pos : 0 < shortcutStep^[i] n := by
    have h1 := slope_mul_le i n
    have h2 := Nat.mul_pos (slope_pos i n) (Nat.pos_of_ne_zero n0)
    rcases Nat.eq_zero_or_pos (shortcutStep^[i] n) with z | z
    · rw [z, mul_zero] at h1; omega
    · exact z
  have ge : n ≤ shortcutStep^[i] n := by
    by_contra lt; exact hs ⟨pos, by omega⟩
  rw [it] at ge
  set A := shortcutSlope i x
  set y := shortcutStep^[i] x
  set s := u' * t
  obtain ⟨D, hD⟩ := Nat.exists_eq_add_of_lt slow
  have nE : n = x + (A + D + 1) * s := by rw [hn, mul_assoc, hD]
  rw [nE] at ge ⊢
  rw [hD, show A + D + 1 - A = D + 1 by omega]
  rw [Nat.le_div_iff_mul_le (by omega)]
  have hy : x + (D + 1) * s ≤ y := by nlinarith
  apply Nat.le_sub_of_add_le
  nlinarith [Nat.mul_le_mul_left (A + D + 1) hy]

/-! ## Prescribed parities -/

/-- `true` exactly when the `j`-th shortcut iterate is odd. -/
def bit (Y j : ℕ) : Bool := !decide (Even (shortcutStep^[j] Y))

theorem prescribe : ∀ (k : ℕ) (v : ℕ → Bool), ∃ r < 2^k, ∀ Y, Y % 2^k = r → ∀ j < k, bit Y j = v j
  | 0, v => ⟨0, by norm_num, fun Y _ j hj => absurd hj (Nat.not_lt_zero _)⟩
  | k+1, v => by
    obtain ⟨r', hr', hP⟩ := prescribe k (fun j => v (j+1))
    have key : ∃ y < 2^(k+1), ∀ Y, Y % 2^(k+1) = y →
        bit Y 0 = v 0 ∧ shortcutStep Y % 2^k = r' := by
      have P2 : 2^(k+1) = 2 * 2^k := by ring
      cases hv : v 0
      · refine ⟨2 * r', by omega, fun Y hY => ?_⟩
        have dm := Nat.div_add_mod Y (2^(k+1))
        rw [hY, P2, mul_assoc] at dm
        have ev : Even Y := by rw [Nat.even_iff]; omega
        refine ⟨by simp [bit, ev], ?_⟩
        have : shortcutStep Y = 2^k * (Y / (2 * 2^k)) + r' := by
          simp only [shortcutStep, ev, ite_true]; omega
        rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hr']
      · have cop : Nat.Coprime 3 (2^(k+1)) := Nat.Coprime.pow_right _ (by norm_num)
        obtain ⟨m, hm, hm3⟩ :=
          Nat.exists_mul_mod_eq_of_coprime (2 * r' + 2^(k+1) - 1) cop (by positivity)
        refine ⟨m, hm, fun Y hY => ?_⟩
        obtain ⟨M, hM⟩ : ∃ M, M = 2^(k+1) := ⟨_, rfl⟩
        rw [← hM] at hY hm hm3 P2
        have e1 : Y ≡ m [MOD M] := by unfold Nat.ModEq; rw [hY, Nat.mod_eq_of_lt hm]
        have e2 : 3*Y + 1 ≡ 3*m + 1 [MOD M] := (e1.mul_left 3).add_right 1
        have e3 : 3*m + 1 ≡ 2*r' + M - 1 + 1 [MOD M] := Nat.ModEq.add_right 1 hm3
        have e4 : 2*r' + M - 1 + 1 = 2*r' + M*1 := by omega
        have e5 : 2*r' + M*1 ≡ 2*r' [MOD M] := Nat.add_mul_mod_self_left _ _ _
        have md : (3*Y + 1) % M = 2*r' := by
          have := (e2.trans e3).trans (e4 ▸ e5)
          unfold Nat.ModEq at this; rw [this, Nat.mod_eq_of_lt (by omega)]
        have dm := Nat.div_add_mod (3*Y + 1) M
        rw [md, P2, mul_assoc] at dm
        have od : ¬ Even Y := by rw [Nat.even_iff]; omega
        refine ⟨by simp [bit, od], ?_⟩
        have : shortcutStep Y = 2^k * ((3*Y+1) / (2 * 2^k)) + r' := by
          simp only [shortcutStep, od, ite_false]; omega
        rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hr']
    obtain ⟨y, hy, hY⟩ := key
    refine ⟨y, hy, fun Y hYm j hj => ?_⟩
    obtain ⟨h0, h1⟩ := hY Y hYm
    cases j with
    | zero => exact h0
    | succ j =>
      have := hP (shortcutStep Y) h1 j (by omega)
      show (!decide (Even (shortcutStep^[j+1] Y))) = v (j+1)
      rw [iterate_succ_apply]; exact this

/-- Number of `true` letters among `v 0, …, v (j-1)`. -/
def ones (v : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | j+1 => ones v j + (if v j then 1 else 0)

theorem slope_of_bits {Y : ℕ} {v : ℕ → Bool} : ∀ k, (∀ j < k, bit Y j = v j) →
    shortcutSlope k Y = 3^(ones v k)
  | 0, _ => rfl
  | k+1, h => by
    rw [slope_add 1 k, slope_of_bits k (fun j hj => h j (by omega))]
    have hk := h k (by omega)
    show 3^(ones v k) * ((if Even (shortcutStep^[k] Y) then 1 else 3) * 1) =
      3^(ones v k + (if v k then 1 else 0))
    unfold bit at hk
    cases hvk : v k <;> rw [hvk] at hk <;> simp_all [pow_succ]

/-! ## Words -/

/-- A finite word read as a sequence, `false` past its end. -/
def ext {m : ℕ} (w : Fin m → Bool) (j : ℕ) : Bool := if h : j < m then w ⟨j, h⟩ else false

/-- Every prefix of length `j` has `2^j ≤ 2·3^(ones)`. -/
def Good {m : ℕ} (w : Fin m → Bool) : Prop := ∀ j ≤ m, 2^j ≤ 2 * 3^(ones (ext w) j)

instance {m : ℕ} (w : Fin m → Bool) : Decidable (Good w) := by unfold Good; infer_instance

/-- The admissible words of length `m`. -/
def words (m : ℕ) : Finset (Fin m → Bool) := Finset.univ.filter Good

/-- `q` forced odd steps followed by the word. -/
def seq (q : ℕ) {m : ℕ} (w : Fin m → Bool) (j : ℕ) : Bool := if j < q then true else ext w (j - q)

theorem ones_seq_low (q : ℕ) {m : ℕ} (w : Fin m → Bool) : ∀ i ≤ q, ones (seq q w) i = i
  | 0, _ => rfl
  | i+1, h => by
    rw [ones, ones_seq_low q w i (by omega)]
    simp [seq, show i < q by omega]

theorem ones_seq_high (q : ℕ) {m : ℕ} (w : Fin m → Bool) : ∀ i,
    ones (seq q w) (q + i) = q + ones (ext w) i
  | 0 => ones_seq_low q w q le_rfl
  | i+1 => by
    rw [show q + (i+1) = (q + i) + 1 by omega, ones, ones_seq_high q w i, ones]
    simp [seq]
    omega

theorem seq_inj (q : ℕ) {m : ℕ} {w w' : Fin m → Bool}
    (h : ∀ j < q + m, seq q w j = seq q w' j) : w = w' := by
  funext i
  have := h (q + i) (by omega)
  simpa [seq, ext, i.isLt] using this

/-! ## Occupancy -/

private theorem shell_point (a L p : ℕ) (hp : 0 < p) (ha : a ≤ L) :
    ∃ z, L ≤ a + p*z ∧ a + p*z < L + p := by
  have ex : ∃ z, L ≤ a + p*z := ⟨L, by nlinarith⟩
  classical
  refine ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
  rcases h : Nat.find ex with _ | z
  · have := Nat.find_spec ex; rw [h] at this; omega
  · have := Nat.find_min ex (show z < Nat.find ex by omega)
    rw [Nat.not_le] at this
    rw [mul_add]; omega

theorem occupancy {x u b d w : ℕ} (hd : 0 < d) (hw : 2^w ∣ u) (hw' : ¬ 2^(w+1) ∣ u)
    (forced : ∀ i ≤ w, 2^i ≤ shortcutSlope i x) :
    ∃ C s₀, ∀ s ≥ s₀, (words (s - C)).card ≤
      ((Finset.range (2^s)).filter
        (fun t => 2^(s-1) ≤ b + d*t ∧ b + d*t < 2^s ∧ Survives (x + u*t))).card := by
  obtain ⟨u', hu'⟩ := hw
  have u'odd : Odd u' := by
    rw [Nat.odd_iff]
    by_contra ev
    apply hw'
    obtain ⟨z, hz⟩ : 2 ∣ u' := by omega
    exact ⟨z, by rw [hu', hz, pow_succ]; ring⟩
  set A := shortcutSlope w x with hA
  set α := A * u' with hα
  have αodd : Odd α := (slope_odd w x).mul u'odd
  set y0 := shortcutStep^[w] x
  obtain ⟨H, hH⟩ : ∃ H, H = d + 1 := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = u := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = H + R + 1 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = 2 * c := ⟨_, rfl⟩
  have q3 : 2^(q + c) ≤ 3^q := by
    calc 2^(q + c) = 8^c := by rw [show q + c = 3 * c by omega, pow_mul]; norm_num
      _ ≤ 9^c := Nat.pow_le_pow_left (by norm_num) c
      _ = 3^q := by rw [hq, pow_mul]; norm_num
  refine ⟨q + H, q + H + x + b + 2, fun s hs => ?_⟩
  set m := s - (q + H) with hm
  have sE : s = q + H + m := by omega
  set M := 2^(q + m) with hMdef
  have hMpos : 0 < M := by positivity
  -- the shell
  have L2 : 2^s = 2 * 2^(s-1) := by rw [← pow_succ']; congr 1; omega
  have bL : b ≤ 2^(s-1) := by
    have := Nat.lt_two_pow_self (n := s - 1); omega
  have xs : x < 2^s := by have := Nat.lt_two_pow_self (n := s); omega
  have dM : d * M ≤ 2^(s-1) := by
    have d2 : d ≤ 2^d := (Nat.lt_two_pow_self).le
    calc d * M ≤ 2^d * 2^(q+m) := Nat.mul_le_mul_right _ d2
      _ = 2^(s-1) := by rw [← pow_add]; congr 1; omega
  have R2 : u + 1 ≤ 2^R := by rw [hR]; exact Nat.lt_two_pow_self
  -- for each word, a residue and a parameter
  have resid : ∀ wd : Fin m → Bool, ∃ ρ < M, ∀ Y, Y % M = ρ → ∀ j < q + m, bit Y j = seq q wd j :=
    fun wd => prescribe (q + m) (seq q wd)
  choose ρ hρM hρ using resid
  have cop : Nat.Coprime α M := Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr αodd)
  have param : ∀ wd : Fin m → Bool, ∃ t, (y0 + α * t) % M = ρ wd ∧
      2^(s-1) ≤ b + d*t ∧ b + d*t < 2^s := by
    intro wd
    obtain ⟨τ, hτ, hτm⟩ := Nat.exists_mul_mod_eq_of_coprime (ρ wd + M * y0 - y0) cop hMpos.ne'
    have resτ : ∀ z, (y0 + α * (τ + M * z)) % M = ρ wd := by
      intro z
      have e : y0 + α * (τ + M * z) = (y0 + α * τ) + M * (α * z) := by ring
      rw [e, Nat.add_mul_mod_self_left, Nat.add_mod, hτm, ← Nat.add_mod,
        show y0 + (ρ wd + M * y0 - y0) = ρ wd + M * y0 by
          have : y0 ≤ M * y0 := Nat.le_mul_of_pos_left _ hMpos
          omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hρM wd)]
    have dτ : d * τ < d * M := Nat.mul_lt_mul_of_pos_left hτ hd
    by_cases low : b + d * τ ≤ 2^(s-1)
    · obtain ⟨z, h1, h2⟩ := shell_point (b + d*τ) (2^(s-1)) (d*M) (by positivity) low
      refine ⟨τ + M * z, resτ z, ?_, ?_⟩
      · rw [mul_add, ← add_assoc, ← mul_assoc]; exact h1
      · rw [mul_add, ← add_assoc, ← mul_assoc]; omega
    · exact ⟨τ, by simpa using resτ 0, by omega, by omega⟩
  choose T hTres hT1 hT2 using param
  -- survival of every constructed parameter for an admissible word
  have surv : ∀ wd, Good wd → Survives (x + u * T wd) := by
    intro wd good
    have hT2' := hT2 wd
    have hres := hTres wd
    generalize T wd = t at hT2' hres ⊢
    set n := x + u * t with hn
    have tlt : t < 2^s := by
      have : t ≤ d * t := Nat.le_mul_of_pos_left t hd; omega
    have nlt : n < 2^(s + R) := by
      have : u * t ≤ u * 2^s := Nat.mul_le_mul_left _ tlt.le
      calc n < 2^s + u * 2^s := by omega
        _ = (u + 1) * 2^s := by ring
        _ ≤ 2^R * 2^s := Nat.mul_le_mul_right _ R2
        _ = 2^(s+R) := by rw [← pow_add, add_comm]
    have size : Nat.size n ≤ s + R := Nat.size_le.mpr nlt
    have nE : n = x + 2^w * (u' * t) := by rw [hn, hu', mul_assoc]
    have yE : shortcutStep^[w] n = y0 + α * t := by
      rw [nE, shortcutIterate_add_pow, hα, mul_assoc]
    have ybits : ∀ j < q + m, bit (shortcutStep^[w] n) j = seq q wd j :=
      hρ wd _ (by rw [yE]; exact hres)
    apply survives_of_slope
    intro j hj
    by_cases jw : j ≤ w
    · have e : n = x + 2^j * (2^(w-j) * (u' * t)) := by
        rw [nE, ← mul_assoc (2^j), ← pow_add, Nat.add_sub_cancel' jw]
      rw [e, slope_mod]; exact forced j jw
    obtain ⟨i, rfl⟩ : ∃ i, j = w + i := ⟨j - w, by omega⟩
    rw [slope_add i w n]
    have sw : shortcutSlope w n = A := by rw [nE, slope_mod]
    rw [sw, pow_add]
    apply Nat.mul_le_mul (forced w le_rfl)
    set Y := shortcutStep^[w] n
    by_cases iq : i ≤ q
    · rw [slope_of_bits i (fun j hj => ybits j (by omega)), ones_seq_low q wd i iq]
      exact Nat.pow_le_pow_left (by norm_num) i
    obtain ⟨g, rfl⟩ : ∃ g, i = q + g := ⟨i - q, by omega⟩
    by_cases gm : g ≤ m
    · rw [slope_of_bits (q + g) (fun j hj => ybits j (by omega)), ones_seq_high, pow_add,
        pow_add]
      have hg := good g gm
      calc 2^q * 2^g ≤ 2^q * (2 * 3^(ones (ext wd) g)) := Nat.mul_le_mul_left _ hg
        _ = 2^(q+1) * 3^(ones (ext wd) g) := by ring
        _ ≤ 3^q * 3^(ones (ext wd) g) := by
          apply Nat.mul_le_mul_right
          exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) q3
    · obtain ⟨e, rfl⟩ : ∃ e, g = m + e := ⟨g - m, by omega⟩
      rw [show q + (m + e) = (q + m) + e by omega, slope_add e (q + m),
        slope_of_bits (q + m) (fun j hj => ybits j hj), ones_seq_high]
      have hg := good m le_rfl
      have big : (q + m) + e ≤ s + R := by omega
      have ex : s + R = (q + c - 1) + m := by omega
      calc 2^((q + m) + e) ≤ 2^(s + R) := Nat.pow_le_pow_right (by norm_num) big
        _ = 2^(q + c - 1) * 2^m := by rw [ex, pow_add]
        _ ≤ 2^(q + c - 1) * (2 * 3^(ones (ext wd) m)) := Nat.mul_le_mul_left _ hg
        _ = 2^(q + c) * 3^(ones (ext wd) m) := by
          rw [← mul_assoc, ← pow_succ, show q + c - 1 + 1 = q + c by omega]
        _ ≤ 3^q * 3^(ones (ext wd) m) := Nat.mul_le_mul_right _ q3
        _ = 3^(q + ones (ext wd) m) := by rw [pow_add]
        _ ≤ 3^(q + ones (ext wd) m) * shortcutSlope e _ :=
          Nat.le_mul_of_pos_right _ (slope_pos _ _)
  -- injection
  apply Finset.card_le_card_of_injOn T
  · intro wd hwd
    have good : Good wd := (Finset.mem_filter.mp hwd).2
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range]
    have := hT2 wd
    exact ⟨by have : T wd ≤ d * T wd := Nat.le_mul_of_pos_left _ hd; omega,
      hT1 wd, hT2 wd, surv wd good⟩
  · intro w1 _ w2 _ eq
    apply seq_inj q
    intro j hj
    have r1 := hρ w1 (ρ w1) (Nat.mod_eq_of_lt (hρM w1)) j hj
    have r2 := hρ w2 (ρ w1) (by rw [← hTres w1, eq, hTres w2]; exact Nat.mod_eq_of_lt (hρM w2)) j hj
    rw [← r1, ← r2]

/-- The dichotomy for one ray. -/
theorem dichotomy {x u b d w : ℕ} (hd : 0 < d) (hw : 2^w ∣ u) (hw' : ¬ 2^(w+1) ∣ u) :
    (∃ i ≤ w, shortcutSlope i x < 2^i ∧ ∀ t, Survives (x + u*t) →
      x + u*t ≤ max (2^(i-1) - 1)
        ((2^i * shortcutStep^[i] x - shortcutSlope i x * x) / (2^i - shortcutSlope i x))) ∨
    (∃ C s₀, ∀ s ≥ s₀, (words (s - C)).card ≤
      ((Finset.range (2^s)).filter
        (fun t => 2^(s-1) ≤ b + d*t ∧ b + d*t < 2^s ∧ Survives (x + u*t))).card) := by
  by_cases h : ∃ i ≤ w, shortcutSlope i x < 2^i
  · obtain ⟨i, hi, slow⟩ := h
    exact Or.inl ⟨i, hi, slow, fun t surv =>
      finite_test (Nat.pow_dvd_of_le_of_pow_dvd hi hw) slow t surv⟩
  · push Not at h
    exact Or.inr (occupancy hd hw hw' h)


end CollatzConjecture.AffineRaySurvivorOccupancy
