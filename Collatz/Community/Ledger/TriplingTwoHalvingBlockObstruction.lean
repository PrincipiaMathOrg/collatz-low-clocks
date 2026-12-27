import Collatz.Community.Ledger.TriplingFace128IntervalTransport

/-! # Exact two-halving block obstruction with arbitrary odd inverse tails

Formalizes the block induction of n-28589346d6 (lower-selected clock-three profile (3;1,3)).
Notation: `T = shortcutStep`; `I z = (2z-1)/3`, legal when `z % 3 = 2`; a *direct gate* site is
`z % 9 = 1`, a *reverse gate* site is `z % 81 = 8` (helper `(z+1)/9 ≡ 1 mod 9`).

Itinerary hypothesis (`Blocks`): from the start `x` of each block, `x + 1 = 2^r m` with `r ≥ 5`
and `3^r m ≡ 5 (mod 8)`, so the native path is `O^r H H` and the next block starts at
`(3^r m - 1)/4`.

Main theorem `obstruction`: with `X = v + 1`, `27 B + 14 = 16 X`, `X ≡ 200 (mod 3^17)` and
`faceRank B = B`, every endpoint `z` of a legal pure inverse tail `I^j` started at any visited
site of the native path from `v` (through all blocks), or at any site of the native path from
`w = (v-1)/2` up to its merge with the `v` path, satisfies `faceRank B < 2 z`, `z % 81 ≠ 8`, and
`z % 9 = 1 → z = v ∧ faceRank B < faceRank z`. Also the `w` path merges: `T^[r₀+1] w = T^[r₀+2] v`.
No interval premise, no `Below` premise: this is an obstruction (impossibility of a purchase),
not a comparison.
-/

namespace CollatzConjecture.TriplingTwoHalvingBlockObstruction

open TriplingFace128Audit (faceRank faceRank_floor)

/-- `ITail z z'`: `z'` is reached from `z` by finitely many legal inverse odd steps
`I z = (2z-1)/3` (legal when `z % 3 = 2`). -/
inductive ITail : ℕ → ℕ → Prop
  | refl (z : ℕ) : ITail z z
  | step {z z' : ℕ} : z % 3 = 2 → ITail ((2 * z - 1) / 3) z' → ITail z z'

/-- The obstruction property of one endpoint. -/
abbrev Safe (B v z : ℕ) : Prop := B < 2 * z ∧ z % 81 ≠ 8 ∧ (z % 9 = 1 → z = v)

/-- Every legal pure inverse tail from `z` ends at a safe point. -/
abbrev TailSafe (B v z : ℕ) : Prop := ∀ z', ITail z z' → Safe B v z'

theorem tailSafe_intro {B v z : ℕ} (h : Safe B v z)
    (hI : z % 3 = 2 → TailSafe B v ((2 * z - 1) / 3)) : TailSafe B v z := by
  intro z' hz
  cases hz with
  | refl => exact h
  | step h3 hrest => exact hI h3 _ hrest

theorem tailSafe_stop {B v z : ℕ} (h : Safe B v z) (h3 : z % 3 ≠ 2) : TailSafe B v z :=
  tailSafe_intro h (fun h' => absurd h' h3)

theorem T_odd {x : ℕ} (h : x % 2 = 1) : shortcutStep x = (3 * x + 1) / 2 := by
  have he : ¬ Even x := by rw [Nat.even_iff]; omega
  simp only [shortcutStep, he, ↓reduceIte]

theorem T_even {x : ℕ} (h : x % 2 = 0) : shortcutStep x = x / 2 := by
  have he : Even x := by rw [Nat.even_iff]; omega
  simp only [shortcutStep, he, ↓reduceIte]

/-- The odd run: `T^[i] (2^r m - 1) = 2^(r-i) 3^i m - 1` for `i ≤ r`. -/
theorem run_sites (r m : ℕ) (hm : 0 < m) :
    ∀ i, i ≤ r → shortcutStep^[i] (2 ^ r * m - 1) = 2 ^ (r - i) * 3 ^ i * m - 1 := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    rw [Function.iterate_succ_apply', ih (by omega)]
    obtain ⟨s, hs⟩ : ∃ s, r - i = s + 1 := ⟨r - i - 1, by omega⟩
    have hs' : r - (i + 1) = s := by omega
    have ha : 2 ^ (r - i) * 3 ^ i * m = 2 * (2 ^ s * 3 ^ i * m) := by rw [hs, pow_succ]; ring
    have hb : 2 ^ (r - (i + 1)) * 3 ^ (i + 1) * m = 3 * (2 ^ s * 3 ^ i * m) := by
      rw [hs', pow_succ]; ring
    have apos : 0 < 2 ^ s * 3 ^ i * m := by positivity
    rw [ha, hb]
    generalize 2 ^ s * 3 ^ i * m = a at apos ⊢
    rw [T_odd (x := 2 * a - 1) (by omega)]
    omega

theorem three_pow_ge (r : ℕ) (hr : 5 ≤ r) : 7 * 2 ^ r ≤ 3 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ n _ ih => rw [pow_succ, pow_succ]; omega

/-- Gate residues at the run sites with index `i ≥ 1`. -/
theorem site_res {x r m i : ℕ} (hi : i ≤ r) (h1 : 1 ≤ i) (hm : 0 < m)
    (hx : x + 1 = 2 ^ r * m) (h27 : (x + 1) % 27 ≠ 6) (h9 : (x + 1) % 9 ≠ 4) :
    (2 ^ (r - i) * 3 ^ i * m - 1) % 81 ≠ 8 ∧ (2 ^ (r - i) * 3 ^ i * m - 1) % 9 ≠ 1 := by
  rcases (show i = 1 ∨ i = 2 ∨ 3 ≤ i by omega) with h | h | h
  · subst h
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    have e1 : 2 ^ (s + 1 - 1) * 3 ^ 1 * m = 3 * (2 ^ s * m) := by
      rw [show s + 1 - 1 = s by omega]; ring
    have e2 : 2 ^ (s + 1) * m = 2 * (2 ^ s * m) := by ring
    have pos : 0 < 2 ^ s * m := by positivity
    rw [e1]; rw [e2] at hx
    generalize 2 ^ s * m = R at *
    omega
  · subst h
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
    have e1 : 2 ^ (s + 2 - 2) * 3 ^ 2 * m = 9 * (2 ^ s * m) := by
      rw [show s + 2 - 2 = s by omega]; ring
    have e2 : 2 ^ (s + 2) * m = 4 * (2 ^ s * m) := by ring
    have pos : 0 < 2 ^ s * m := by positivity
    rw [e1]; rw [e2] at hx
    generalize 2 ^ s * m = R at *
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 3 := ⟨i - 3, by omega⟩
    have e1 : 2 ^ (r - (k + 3)) * 3 ^ (k + 3) * m = 27 * (2 ^ (r - (k + 3)) * 3 ^ k * m) := by
      ring
    have pos : 0 < 2 ^ (r - (k + 3)) * 3 ^ k * m := by positivity
    rw [e1]
    generalize 2 ^ (r - (k + 3)) * 3 ^ k * m = R at *
    omega

/-- Every run site of a block, with its whole pure inverse tail, is safe, given that the block
start is (with its tail) and the start satisfies the two residue conditions. -/
theorem sites_safe {B v x r m : ℕ} (hx : x + 1 = 2 ^ r * m) (hm : 0 < m)
    (h27 : (x + 1) % 27 ≠ 6) (h9 : (x + 1) % 9 ≠ 4) (hB : B < 2 * x)
    (h0 : TailSafe B v x) :
    ∀ i, i ≤ r → TailSafe B v (2 ^ (r - i) * 3 ^ i * m - 1) := by
  intro i
  induction i with
  | zero =>
    intro _
    have : 2 ^ (r - 0) * 3 ^ 0 * m - 1 = x := by simp only [Nat.sub_zero, pow_zero, mul_one]; omega
    rw [this]; exact h0
  | succ i ih =>
    intro hi
    have prev := ih (by omega)
    obtain ⟨s, hs⟩ : ∃ s, r - i = s + 1 := ⟨r - i - 1, by omega⟩
    have hs' : r - (i + 1) = s := by omega
    have ha : 2 ^ (r - i) * 3 ^ i * m = 2 * (2 ^ s * 3 ^ i * m) := by rw [hs, pow_succ]; ring
    have hb : 2 ^ (r - (i + 1)) * 3 ^ (i + 1) * m = 3 * (2 ^ s * 3 ^ i * m) := by
      rw [hs', pow_succ]; ring
    have big : x + 1 ≤ 2 ^ (r - (i + 1)) * 3 ^ (i + 1) * m := by
      calc x + 1 = 2 ^ (r - (i + 1)) * 2 ^ (i + 1) * m := by
            rw [hx, ← pow_add, Nat.sub_add_cancel hi]
        _ ≤ 2 ^ (r - (i + 1)) * 3 ^ (i + 1) * m :=
            Nat.mul_le_mul (Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left (by norm_num) _)) le_rfl
    obtain ⟨r81, r9⟩ := site_res hi (by omega) hm hx h27 h9
    rw [hb] at big r81 r9 ⊢
    rw [ha] at prev
    have apos : 0 < 2 ^ s * 3 ^ i * m := by positivity
    generalize 2 ^ s * 3 ^ i * m = a at apos big r81 r9 prev ⊢
    apply tailSafe_intro
    · exact ⟨by omega, r81, fun h => absurd h r9⟩
    · intro _
      have e : (2 * (3 * a - 1) - 1) / 3 = 2 * a - 1 := by omega
      rw [e]; exact prev

/-- A later block start: `4(y+1) ≡ 3 (mod 243)` and `3B + 2 < 4y` make `y` and its whole
pure inverse tail (which is `y` and the inverse exit `t = (2y-1)/3`) safe. -/
theorem later_start {B v y : ℕ} (h243 : 4 * (y + 1) % 243 = 3) (hB : 3 * B + 2 < 4 * y) :
    TailSafe B v y := by
  apply tailSafe_intro
  · exact ⟨by omega, by omega, fun h => by omega⟩
  · intro _
    apply tailSafe_stop
    · exact ⟨by omega, by omega, fun h => by omega⟩
    · omega

/-- One block `O^r H H`. -/
theorem block {B v x r m A : ℕ} (hAdef : A = 3 ^ r * m) (hr : 5 ≤ r) (hx : x + 1 = 2 ^ r * m)
    (hA : A % 8 = 5) (h27 : (x + 1) % 27 ≠ 6) (h9 : (x + 1) % 9 ≠ 4) (hB : B < 2 * x)
    (h0 : TailSafe B v x) :
    (∀ n, n ≤ r + 2 → TailSafe B v (shortcutStep^[n] x)) ∧
    shortcutStep^[r + 2] x = (A - 1) / 4 ∧
    4 * ((A - 1) / 4 + 1) % 243 = 3 ∧ 3 * B + 2 < 4 * ((A - 1) / 4) := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at hAdef; omega
    · exact h
  have hP : 0 < 2 ^ r * m := by positivity
  have hxeq : x = 2 ^ r * m - 1 := by omega
  have sites := run_sites r m hm
  have safe := sites_safe hx hm h27 h9 hB h0
  have hcrest : shortcutStep^[r] x = A - 1 := by
    rw [hxeq, sites r le_rfl, hAdef]; simp
  have big : 7 * (x + 1) ≤ A := by
    rw [hx, hAdef]
    calc 7 * (2 ^ r * m) = (7 * 2 ^ r) * m := by ring
      _ ≤ 3 ^ r * m := Nat.mul_le_mul (three_pow_ge r hr) le_rfl
  have d243 : 243 ∣ A := by
    obtain ⟨k, hk⟩ := (pow_dvd_pow 3 hr : 3 ^ 5 ∣ 3 ^ r)
    exact ⟨k * m, by rw [hAdef, hk]; ring⟩
  have h1 : shortcutStep^[r + 1] x = (A - 1) / 2 := by
    rw [Function.iterate_succ_apply', hcrest, T_even (x := A - 1) (by omega)]
  have h2 : shortcutStep^[r + 2] x = (A - 1) / 4 := by
    show shortcutStep^[(r + 1) + 1] x = _
    rw [Function.iterate_succ_apply', h1, T_even (x := (A - 1) / 2) (by omega)]
    omega
  have hy243 : 4 * ((A - 1) / 4 + 1) % 243 = 3 := by omega
  have hyB : 3 * B + 2 < 4 * ((A - 1) / 4) := by omega
  refine ⟨?_, h2, hy243, hyB⟩
  intro n hn
  rcases (show n ≤ r ∨ n = r + 1 ∨ n = r + 2 by omega) with h | h | h
  · rw [hxeq, sites n h]; exact safe n h
  · subst h; rw [h1]
    apply tailSafe_stop
    · exact ⟨by omega, by omega, fun h => by omega⟩
    · omega
  · subst h; rw [h2]; exact later_start hy243 hyB

/-- Native itinerary: a list of odd-run lengths, each followed by exactly two halvings. -/
def Blocks : List ℕ → ℕ → Prop
  | [], _ => True
  | r :: rs, x => 5 ≤ r ∧ ∃ m, x + 1 = 2 ^ r * m ∧ 3 ^ r * m % 8 = 5 ∧
      Blocks rs ((3 ^ r * m - 1) / 4)

/-- Number of shortcut steps of an itinerary. -/
def span : List ℕ → ℕ
  | [] => 0
  | r :: rs => r + 2 + span rs

/-- Induction by blocks from a later block start. -/
theorem chain {B v : ℕ} (rs : List ℕ) : ∀ x, Blocks rs x → 4 * (x + 1) % 243 = 3 →
    3 * B + 2 < 4 * x → ∀ n, n ≤ span rs → TailSafe B v (shortcutStep^[n] x) := by
  induction rs with
  | nil =>
    intro x _ h243 hB n hn
    simp only [span] at hn
    have : n = 0 := by omega
    subst this
    exact later_start h243 hB
  | cons r rs ih =>
    intro x hb h243 hB n hn
    simp only [Blocks] at hb
    obtain ⟨hr, m, hx, hA, hrest⟩ := hb
    simp only [span] at hn
    obtain ⟨hsites, hy, hy243, hyB⟩ := block rfl hr hx hA (by omega) (by omega) (by omega)
      (later_start (v := v) h243 hB)
    by_cases hn' : n ≤ r + 2
    · exact hsites n hn'
    · rw [show n = (n - (r + 2)) + (r + 2) by omega, Function.iterate_add_apply, hy]
      exact ih _ hrest hy243 hyB _ (by omega)

/-- The `v` path through all blocks. -/
theorem native_v {B v r₀ m₀ : ℕ} (rs : List ℕ)
    (rel : 27 * B + 14 = 16 * (v + 1)) (hX : (v + 1) % 3 ^ 17 = 200)
    (hr₀ : 5 ≤ r₀) (hx : v + 1 = 2 ^ r₀ * m₀) (hA : 3 ^ r₀ * m₀ % 8 = 5)
    (hrest : Blocks rs ((3 ^ r₀ * m₀ - 1) / 4)) :
    ∀ n, n ≤ r₀ + 2 + span rs → TailSafe B v (shortcutStep^[n] v) := by
  have h81 : (v + 1) % 81 = 38 := by norm_num at hX; omega
  have hv0 : TailSafe B v v :=
    tailSafe_stop ⟨by omega, by omega, fun _ => rfl⟩ (by omega)
  obtain ⟨hsites, hy, hy243, hyB⟩ := block rfl hr₀ hx hA (by omega) (by omega) (by omega) hv0
  intro n hn
  by_cases hn' : n ≤ r₀ + 2
  · exact hsites n hn'
  · rw [show n = (n - (r₀ + 2)) + (r₀ + 2) by omega, Function.iterate_add_apply, hy]
    exact chain rs _ hrest hy243 hyB _ (by omega)

/-- The native `w = (v-1)/2` run, its halving, and its odd step to the merge point. -/
theorem w_arm {B v s m₀ : ℕ} (rel : 27 * B + 14 = 16 * (v + 1)) (h81 : (v + 1) % 81 = 38)
    (hs4 : 4 ≤ s) (hm : 0 < m₀) (hx : v + 1 = 2 * (2 ^ s * m₀))
    (hA : 3 * (3 ^ s * m₀) % 8 = 5) :
    shortcutStep^[s + 1 + 1] ((v - 1) / 2) = (3 * (3 ^ s * m₀) - 1) / 4 ∧
    ∀ n, n ≤ s + 1 → TailSafe B v (shortcutStep^[n] ((v - 1) / 2)) := by
  have hP : 0 < 2 ^ s * m₀ := by positivity
  have g' : 14 * (2 ^ s * m₀) ≤ 3 * (3 ^ s * m₀) := by
    have g0 : 7 * 2 ^ (s + 1) ≤ 3 ^ (s + 1) := three_pow_ge _ (Nat.succ_le_succ hs4)
    have := Nat.mul_le_mul g0 (le_refl m₀)
    rw [pow_succ, pow_succ] at this
    linarith
  have d81 : 81 ∣ 3 ^ s * m₀ := by
    obtain ⟨k, hk⟩ := (pow_dvd_pow 3 hs4 : 3 ^ 4 ∣ 3 ^ s)
    exact ⟨k * m₀, by rw [hk]; ring⟩
  have sites := run_sites s m₀ hm
  have hw : (v - 1) / 2 = 2 ^ s * m₀ - 1 := by omega
  have hw1 : (v - 1) / 2 + 1 = 2 ^ s * m₀ := by omega
  have h0 : TailSafe B v ((v - 1) / 2) :=
    tailSafe_stop ⟨by omega, by omega, fun h => by omega⟩ (by omega)
  have safe := sites_safe hw1 hm (by omega) (by omega) (by omega) h0
  have hlast : shortcutStep^[s] ((v - 1) / 2) = 3 ^ s * m₀ - 1 := by
    rw [hw, sites s le_rfl]; simp
  generalize 3 ^ s * m₀ = Q at g' d81 hA hlast ⊢
  have ht : shortcutStep^[s + 1] ((v - 1) / 2) = (Q - 1) / 2 := by
    rw [Function.iterate_succ_apply', hlast, T_even (x := Q - 1) (by omega)]
  have hmerge : shortcutStep^[s + 1 + 1] ((v - 1) / 2) = (3 * Q - 1) / 4 := by
    rw [Function.iterate_succ_apply', ht, T_odd (x := (Q - 1) / 2) (by omega)]
    omega
  refine ⟨hmerge, ?_⟩
  intro n hn
  rcases Nat.lt_or_ge s n with h | h
  · have hn' : n = s + 1 := le_antisymm hn h
    subst hn'
    rw [ht]
    clear hmerge ht hlast sites safe h0 hn h hw hw1 h81
    have hQ : 7 ≤ Q % 8 := by omega
    have hsize : B < 2 * ((Q - 1) / 2) := by clear d81; omega
    clear rel hx g' hP
    apply tailSafe_stop
    · exact ⟨hsize, by omega, fun h => by exfalso; omega⟩
    · omega
  · rw [hw, sites n h]; exact safe n h

/-- The native `w = (v-1)/2` path up to its merge with the `v` path. -/
theorem native_w {B v r₀ m₀ : ℕ}
    (rel : 27 * B + 14 = 16 * (v + 1)) (hX : (v + 1) % 3 ^ 17 = 200)
    (hr₀ : 5 ≤ r₀) (hx : v + 1 = 2 ^ r₀ * m₀) (hA : 3 ^ r₀ * m₀ % 8 = 5) :
    shortcutStep^[r₀ + 1] ((v - 1) / 2) = shortcutStep^[r₀ + 2] v ∧
    ∀ n, n ≤ r₀ + 1 → TailSafe B v (shortcutStep^[n] ((v - 1) / 2)) := by
  have h81 : (v + 1) % 81 = 38 := by norm_num at hX; omega
  obtain ⟨s, rfl⟩ : ∃ s, r₀ = s + 1 := ⟨r₀ - 1, by omega⟩
  have hs4 : 4 ≤ s := Nat.le_of_succ_le_succ hr₀
  have hm : 0 < m₀ := by
    rcases Nat.eq_zero_or_pos m₀ with h | h
    · subst h; simp at hA
    · exact h
  have hv0 : TailSafe B v v :=
    tailSafe_stop ⟨by omega, by omega, fun _ => rfl⟩ (by omega)
  obtain ⟨_, hy, hy243, hyB⟩ := block rfl hr₀ hx hA (by omega) (by omega) (by omega) hv0
  have e2 : 2 ^ (s + 1) * m₀ = 2 * (2 ^ s * m₀) := by ring
  have e3 : 3 ^ (s + 1) * m₀ = 3 * (3 ^ s * m₀) := by ring
  rw [e2] at hx
  rw [e3] at hA hy hy243 hyB
  obtain ⟨hmerge, hsafe⟩ := w_arm (B := B) rel h81 hs4 hm hx hA
  refine ⟨by rw [hmerge, hy], ?_⟩
  intro n hn
  rcases Nat.lt_or_ge (s + 1) n with h | h
  · have hn' : n = s + 1 + 1 := le_antisymm hn h
    subst hn'
    rw [hmerge]
    exact later_start hy243 hyB
  · exact hsafe n h

/-- **Main theorem.** Exact two-halving block obstruction at a Free face-128 parent `B`
(`faceRank B = B`): along the native path `O^{r₀} H H O^{r₁} H H …` from `v`, and along the native
`(v-1)/2` path through its merge, every legal pure inverse tail endpoint `z` is above `B/2` at face
price, never a reverse-gate site, and a direct-gate site only at `z = v`, where the purchase
is not strictly cheaper than `B`. -/
theorem obstruction {B v r₀ m₀ : ℕ} (rs : List ℕ)
    (rel : 27 * B + 14 = 16 * (v + 1)) (hX : (v + 1) % 3 ^ 17 = 200)
    (hfree : faceRank B = B)
    (hr₀ : 5 ≤ r₀) (hx : v + 1 = 2 ^ r₀ * m₀) (hA : 3 ^ r₀ * m₀ % 8 = 5)
    (hrest : Blocks rs ((3 ^ r₀ * m₀ - 1) / 4)) :
    shortcutStep^[r₀ + 1] ((v - 1) / 2) = shortcutStep^[r₀ + 2] v ∧
    (∀ n, n ≤ r₀ + 2 + span rs → ∀ z, ITail (shortcutStep^[n] v) z →
        faceRank B < 2 * z ∧ z % 81 ≠ 8 ∧ (z % 9 = 1 → z = v ∧ faceRank B < faceRank z)) ∧
    (∀ n, n ≤ r₀ + 1 → ∀ z, ITail (shortcutStep^[n] ((v - 1) / 2)) z →
        faceRank B < 2 * z ∧ z % 81 ≠ 8 ∧ (z % 9 = 1 → z = v ∧ faceRank B < faceRank z)) := by
  have hBv : B < v := by omega
  have conv : ∀ z, Safe B v z →
      faceRank B < 2 * z ∧ z % 81 ≠ 8 ∧ (z % 9 = 1 → z = v ∧ faceRank B < faceRank z) := by
    intro z hs
    obtain ⟨h1, h2, h3⟩ := hs
    refine ⟨by rw [hfree]; exact h1, h2, fun h => ?_⟩
    have hz := h3 h
    refine ⟨hz, ?_⟩
    rw [hfree, hz]
    exact lt_of_lt_of_le hBv (faceRank_floor v)
  obtain ⟨hmerge, hw⟩ := native_w (B := B) rel hX hr₀ hx hA
  refine ⟨hmerge, fun n hn z hz => conv z (native_v rs rel hX hr₀ hx hA hrest n hn z hz),
    fun n hn z hz => conv z (hw n hn z hz)⟩

#print axioms obstruction

end CollatzConjecture.TriplingTwoHalvingBlockObstruction
