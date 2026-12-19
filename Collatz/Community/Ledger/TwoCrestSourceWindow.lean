import Collatz.Community.Ledger.TriplingMersenneSupport
import Collatz.Community.Ledger.OneFamilySparseS

/-! # Two-crest original source window (n-483e7b38b7), part 1

Parameters: `h ≥ 23`, `L ≥ 6h+11` (one less than the note's `6h+12`, so `2^N ∣ q+1` with `N ≥ 6h+12` qualifies), odd `w, r` with `f = 2^h w = 17 + 243k` and
`q + 1 = 3^(h+2) w + 1 = 2^(L+1) r`. Put `B = 10 + 144k`, `u = h + L`, `C = 3^L r − 1`, and the three
physical sources `n₁ = 4B − 1`, `n₂ = 2f − 1`, `n₃ = f/4 − 1`.

* `n1_path`, `n1_le_upto_crest`: `n₁` reaches `C` at clock `u + 7`, staying at least `n₁`.
* `n1_survives`: `2^(Nat.size n₁) ≤ 128·3^u` implies `n₁` survives the exact one-family test.
* `n2_drops`, `n3_drops`: the other two sources drop strictly below themselves within their bit
  horizons, at clocks `2h+4` and `5h+4`.
* `window_survives`: every `r` with `r·2^(u+1) ≤ 3^(2h+L+5)` gives a surviving `n₁`.
* `S_of_n1`: if `n₁` survives then `B ∈ S` (`OneFamilySparseS.S`), through row 0
  `⟨615,576,154,144⟩` of the paper table at `t = k − 1`.
* `window_S`: hence every such `B` with `r ≤ ⌊3^(2h+L+5)/2^(u+1)⌋` lies in `S` (unconditionally).
* `S_iff_n1`: under the exact request screen, stated as the hypothesis `Screen`
  (`B ∈ S` only through one of the three physical sources), `B ∈ S ↔ n₁` survives.
* `tower_S`: the negative upper tower of n-7098c4c163 lies in `S`: `h ≥ 23`,
  `N ≥ max(6h+12, 4m+11)`, `w ≤ 2^N·3^(m+5)`, `2^N ∣ 3^(h+2) w + 1`, `2^h w = 17 + 243k`
  give `B ∈ S` (no incidence hypothesis).
* `S_in_every_ball`: every ternary ball `k ≡ a mod 3^m` contains `S` parents `B = 10 + 144k`
  with `k` arbitrarily large. -/

namespace CollatzConjecture.TwoCrestSourceWindow

open Function
open TriplingOneFamilySparseRequests (drops)

/-- The exact one-family survival test. -/
def Survives (n : ℕ) : Prop := drops n (Nat.size n) n = false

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

theorem drops_of_hit {n f y j : ℕ} (hj : j ≤ f) (pos : 0 < shortcutStep^[j] y)
    (lt : shortcutStep^[j] y < n) : drops n f y = true := by
  by_contra h
  rw [Bool.not_eq_true, drops_false_iff] at h
  exact h j hj ⟨pos, lt⟩

/-! ## Shortcut steps -/

theorem step_even {x : ℕ} (h : x % 2 = 0) : shortcutStep x = x / 2 := by
  simp [shortcutStep, Nat.even_iff.mpr h]

theorem step_odd {x : ℕ} (h : x % 2 = 1) : shortcutStep x = (3 * x + 1) / 2 := by
  have : ¬ Even x := by rw [Nat.even_iff]; omega
  simp [shortcutStep, this]

theorem step_double (y : ℕ) : shortcutStep (2 * y) = y := by
  rw [step_even (by omega)]; omega

/-- An odd run: `T^a (2^a m − 1) = 3^a m − 1`. -/
theorem odd_run : ∀ a m, 0 < m → shortcutStep^[a] (2^a * m - 1) = 3^a * m - 1
  | 0, m, _ => by simp
  | a+1, m, hm => by
    rw [iterate_succ_apply]
    have p : 0 < 2^a * m := by positivity
    have e1 : 2^(a+1) * m = 2 * (2^a * m) := by rw [pow_succ]; ring
    have e : shortcutStep (2 * (2^a * m) - 1) = 3 * (2^a * m) - 1 := by
      rw [step_odd (by omega)]; omega
    rw [e1, e, show 3 * (2^a * m) = 2^a * (3 * m) by ring, odd_run a (3*m) (by omega), pow_succ,
      mul_assoc]

theorem odd_run_ge (a m : ℕ) (hm : 0 < m) : ∀ i ≤ a, 2^a * m - 1 ≤ shortcutStep^[i] (2^a * m - 1) := by
  intro i hi
  have e : 2^a * m = 2^i * (2^(a-i) * m) := by rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hi]
  rw [e, odd_run i _ (by positivity)]
  have : 2^i ≤ 3^i := Nat.pow_le_pow_left (by norm_num) i
  have := Nat.mul_le_mul_right (2^(a-i) * m) this
  omega

/-- `h` halvings. -/
theorem halvings : ∀ n M, shortcutStep^[n] (2^n * M) = M
  | 0, M => by simp
  | n+1, M => by
    rw [iterate_succ_apply, pow_succ, mul_comm (2^n) 2, mul_assoc, step_double, halvings n M]

/-- Odd–even laps: `T^(2n) (1 + 4^n y) = 1 + 3^n y`. -/
theorem laps : ∀ n y, shortcutStep^[2*n] (1 + 4^n * y) = 1 + 3^n * y
  | 0, y => by simp
  | n+1, y => by
    rw [show 2*(n+1) = 2*n + 2 by ring, iterate_add_apply]
    have t1 : shortcutStep (1 + 4^(n+1) * y) = 2 * (1 + 3 * (4^n * y)) := by
      rw [show 4^(n+1) * y = 4 * (4^n * y) by ring]
      generalize 4^n * y = X
      rw [step_odd (by omega)]; omega
    have t2 : shortcutStep^[2] (1 + 4^(n+1) * y) = 1 + 4^n * (3 * y) := by
      rw [iterate_succ_apply', iterate_one, t1, step_double]; ring
    rw [t2, laps n (3*y), pow_succ]; ring

/-- `T x + 1 ≥ (x + 1)/2`, iterated. -/
theorem half_bound : ∀ j x, x + 1 ≤ 2^j * (shortcutStep^[j] x + 1)
  | 0, x => by simp
  | j+1, x => by
    rw [iterate_succ_apply']
    have ih := half_bound j x
    have one : shortcutStep^[j] x + 1 ≤ 2 * (shortcutStep (shortcutStep^[j] x) + 1) := by
      generalize shortcutStep^[j] x = y
      rcases Nat.mod_two_eq_zero_or_one y with h | h
      · rw [step_even h]; omega
      · rw [step_odd h]; omega
    calc x + 1 ≤ 2^j * (shortcutStep^[j] x + 1) := ih
      _ ≤ 2^j * (2 * (shortcutStep (shortcutStep^[j] x) + 1)) := Nat.mul_le_mul_left _ one
      _ = 2^(j+1) * (shortcutStep (shortcutStep^[j] x) + 1) := by ring

theorem two_three : ∀ h, 3 ≤ h → 2 * 3^h ≤ 2^h * 2^h := by
  intro h hh
  induction h, hh using Nat.le_induction with
  | base => norm_num
  | succ h _ ih =>
    calc 2 * 3^(h+1) = 3 * (2 * 3^h) := by ring
      _ ≤ 3 * (2^h * 2^h) := by omega
      _ ≤ 4 * (2^h * 2^h) := by omega
      _ = 2^(h+1) * 2^(h+1) := by ring

theorem size_pow_le {n : ℕ} (pos : 0 < n) : 2^(Nat.size n) ≤ 2 * n := by
  have h1 : Nat.size n - 1 < Nat.size n := by
    have : 0 < Nat.size n := Nat.size_pos.mpr pos
    omega
  have h2 := Nat.lt_size.mp h1
  have h3 : 2^(Nat.size n) = 2 * 2^(Nat.size n - 1) := by
    rw [← pow_succ']; congr 1; have : 0 < Nat.size n := Nat.size_pos.mpr pos; omega
  omega

/-! ## The physical family -/

/-- The physical parameters of n-483e7b38b7. -/
structure Family (h L w r k : ℕ) : Prop where
  h23 : 23 ≤ h
  hL : 6 * h + 11 ≤ L
  wodd : w % 2 = 1
  rodd : r % 2 = 1
  hf : 2^h * w = 17 + 243 * k
  hq : 3^(h+2) * w + 1 = 2^(L+1) * r

variable {h L w r k : ℕ}

def B (k : ℕ) : ℕ := 10 + 144 * k
def n1 (k : ℕ) : ℕ := 4 * B k - 1
def n2 (h w : ℕ) : ℕ := 2 * (2^h * w) - 1
def n3 (h w : ℕ) : ℕ := 2^h * w / 4 - 1
def C (L r : ℕ) : ℕ := 3^L * r - 1

theorem w_pos (F : Family h L w r k) : 0 < w := by have := F.wodd; omega
theorem r_pos (F : Family h L w r k) : 0 < r := by have := F.rodd; omega

theorem hq2 (F : Family h L w r k) : 3^(h+2) * w + 1 = 2 * (2^L * r) := by
  rw [F.hq, pow_succ]; ring

/-- `w ≥ 2^(4h+8)`. -/
theorem w_big (F : Family h L w r k) : 2^(4*h+8) ≤ w := by
  have h1 : 3^(h+2) ≤ 2^(2*h+4) := by
    rw [show 2*h+4 = 2*(h+2) by ring, pow_mul]; exact Nat.pow_le_pow_left (by norm_num) _
  have h2 : 2^(6*h+12) ≤ 2^(L+1) * r :=
    le_trans (Nat.pow_le_pow_right (by norm_num) (by have := F.hL; omega))
      (Nat.le_mul_of_pos_right _ (r_pos F))
  by_contra hw
  push Not at hw
  have h3 : 2^(2*h+4) * (w + 1) ≤ 2^(6*h+12) := by
    calc 2^(2*h+4) * (w + 1) ≤ 2^(2*h+4) * 2^(4*h+8) := Nat.mul_le_mul_left _ hw
      _ = 2^(6*h+12) := by rw [← pow_add]; ring_nf
  have h4 : 3^(h+2) * w ≤ 2^(2*h+4) * w := Nat.mul_le_mul_right _ h1
  have h5 : 2^(2*h+4) * (w + 1) = 2^(2*h+4) * w + 2^(2*h+4) := by ring
  have h6 : 2 ≤ 2^(2*h+4) := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ 2*h+4))
  have := F.hq
  omega

theorem B_le_f (F : Family h L w r k) : B k ≤ 2^h * w := by
  unfold B; have := F.hf; omega

theorem n1_eq (k : ℕ) : n1 k = 39 + 576 * k := by unfold n1 B; omega

/-! ## The source `n₁` -/

private theorem s1 (k : ℕ) : shortcutStep (39 + 576 * k) = 59 + 864 * k := by
  rw [step_odd (by omega)]; omega
private theorem s2 (k : ℕ) : shortcutStep (59 + 864 * k) = 89 + 1296 * k := by
  rw [step_odd (by omega)]; omega
private theorem s3 (k : ℕ) : shortcutStep (89 + 1296 * k) = 134 + 1944 * k := by
  rw [step_odd (by omega)]; omega
private theorem s4 (k : ℕ) : shortcutStep (134 + 1944 * k) = 67 + 972 * k := by
  rw [step_even (by omega)]; omega

theorem n1_head (k : ℕ) : shortcutStep^[4] (39 + 576 * k) = 67 + 972 * k := by
  simp only [iterate_succ_apply, iterate_zero_apply, s1, s2, s3, s4]

theorem n1_head_ge (k : ℕ) : ∀ i ≤ 4, 39 + 576 * k ≤ shortcutStep^[i] (39 + 576 * k) := by
  intro i hi
  interval_cases i <;> simp only [iterate_succ_apply, iterate_zero_apply, s1, s2, s3, s4] <;> omega

/-- `4f − 1 = 2^(h+2) w − 1`. -/
theorem four_f (F : Family h L w r k) : 67 + 972 * k = 2^(h+2) * w - 1 := by
  have e : 2^(h+2) * w = 4 * (2^h * w) := by rw [pow_add]; ring
  rw [e, F.hf]; omega

theorem crest_half (F : Family h L w r k) :
    shortcutStep (3^(h+2) * w - 1) = 2^L * r - 1 := by
  have hq := hq2 F
  have : 0 < 2^L * r := Nat.mul_pos (by positivity) (r_pos F)
  have e : 3^(h+2) * w - 1 = 2 * (2^L * r - 1) := by omega
  rw [e, step_double]

/-- The full forward path of `n₁` to the crest `C` at clock `u + 7`. -/
theorem n1_path (F : Family h L w r k) : shortcutStep^[h + L + 7] (n1 k) = C L r := by
  rw [n1_eq, show h + L + 7 = L + (1 + ((h+2) + 4)) by ring, iterate_add_apply, iterate_add_apply,
    iterate_add_apply, n1_head, four_f F, odd_run _ _ (w_pos F), iterate_one, crest_half F,
    odd_run _ _ (r_pos F)]
  rfl

theorem crest_ge (F : Family h L w r k) : 39 + 576 * k ≤ 2^L * r - 1 := by
  have hq := hq2 F; have hf := F.hf
  have p3 : 2^h ≤ 3^h := Nat.pow_le_pow_left (by norm_num) h
  have : 2^h * w ≤ 3^h * w := Nat.mul_le_mul_right _ p3
  have e9 : 3^(h+2) * w = 9 * (3^h * w) := by ring
  omega

theorem n1_le_upto_crest (F : Family h L w r k) :
    ∀ j ≤ h + L + 7, n1 k ≤ shortcutStep^[j] (n1 k) := by
  intro j hj
  rw [n1_eq]
  have cg := crest_ge F
  by_cases j4 : j ≤ 4
  · exact n1_head_ge k j j4
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 4 := ⟨j - 4, by omega⟩
  rw [iterate_add_apply, n1_head, four_f F]
  have base : 39 + 576 * k ≤ 2^(h+2) * w - 1 := by rw [← four_f F]; omega
  by_cases ih : i ≤ h + 2
  · exact le_trans base (odd_run_ge _ _ (w_pos F) i ih)
  obtain ⟨g, rfl⟩ : ∃ g, i = g + (h+2) := ⟨i - (h+2), by omega⟩
  rw [iterate_add_apply, odd_run _ _ (w_pos F)]
  cases g with
  | zero => simp only [iterate_zero_apply]; have := hq2 F; omega
  | succ g =>
    rw [iterate_succ_apply, crest_half F]
    exact le_trans cg (odd_run_ge _ _ (r_pos F) g (by omega))

/-- `3^u (n₁ + 1) ≤ 2^u (C + 1)`. -/
theorem crest_ratio (F : Family h L w r k) : 3^(h+L) * (n1 k + 1) ≤ 2^(h+L) * (C L r + 1) := by
  have hq := F.hq
  have hB := B_le_f F
  have Cp : C L r + 1 = 3^L * r := by
    unfold C; have : 0 < 3^L * r := Nat.mul_pos (by positivity) (r_pos F); omega
  have np : n1 k + 1 = 4 * B k := by unfold n1 B; omega
  rw [Cp, np]
  have key : 2 * (2^(h+L) * (3^L * r)) = 2^h * 3^L * (3^(h+2) * w + 1) := by
    rw [hq, pow_add, pow_succ]; ring
  have low : 2^h * 3^L * (3^(h+2) * w + 1) = 9 * (3^(h+L) * (2^h * w)) + 2^h * 3^L := by
    rw [pow_add, pow_add]; ring
  have b8 : 3^(h+L) * B k ≤ 3^(h+L) * (2^h * w) := Nat.mul_le_mul_left _ hB
  have e4 : 3^(h+L) * (4 * B k) = 4 * (3^(h+L) * B k) := by ring
  omega

/-- **Survival criterion.** `2^H ≤ 128·3^u` implies `n₁` survives. -/
theorem n1_survives (F : Family h L w r k) (budget : 2^(Nat.size (n1 k)) ≤ 128 * 3^(h+L)) :
    Survives (n1 k) := by
  unfold Survives
  rw [drops_false_iff]
  rintro j hj ⟨-, lt⟩
  by_cases jp : j ≤ h + L + 7
  · exact absurd (n1_le_upto_crest F j jp) (by omega)
  obtain ⟨e, rfl⟩ : ∃ e, j = e + (h + L + 7) := ⟨j - (h + L + 7), by omega⟩
  rw [iterate_add_apply, n1_path F] at lt
  have hb := half_bound e (C L r)
  have pe : 2^e * 2^(h+L) * 128 ≤ 128 * 3^(h+L) := by
    calc 2^e * 2^(h+L) * 128 = 2^(e + (h + L + 7)) := by rw [pow_add, pow_add]; ring
      _ ≤ 2^(Nat.size (n1 k)) := Nat.pow_le_pow_right (by norm_num) hj
      _ ≤ _ := budget
  have pe' : 2^e * 2^(h+L) ≤ 3^(h+L) := by omega
  have cr := crest_ratio F
  have hh : 2^e * (n1 k + 1) * 2^(h+L) ≤ 2^(h+L) * (C L r + 1) := by
    calc 2^e * (n1 k + 1) * 2^(h+L) = (2^e * 2^(h+L)) * (n1 k + 1) := by ring
      _ ≤ 3^(h+L) * (n1 k + 1) := Nat.mul_le_mul_right _ pe'
      _ ≤ _ := cr
  have c2 : 2^e * (n1 k + 1) ≤ C L r + 1 := by
    rw [mul_comm (2^(h+L))] at hh
    exact Nat.le_of_mul_le_mul_right hh (by positivity)
  have c3 : 2^e * (n1 k + 1) ≤ 2^e * (shortcutStep^[e] (C L r) + 1) := le_trans c2 hb
  have := Nat.le_of_mul_le_mul_left c3 (by positivity)
  omega

/-! ## The other two sources drop -/

theorem n2_drops (F : Family h L w r k) : drops (n2 h w) (Nat.size (n2 h w)) (n2 h w) = true := by
  have hq := F.hq
  have wb := w_big F
  have h23 := F.h23
  have hL := F.hL
  obtain ⟨M, hM⟩ : ∃ M, M = 2^(L - h - 2) * r := ⟨_, rfl⟩
  have hqM : 3^(h+2) * w + 1 = 2^(h+3) * M := by
    rw [hq, hM, ← mul_assoc, ← pow_add]; congr 2; omega
  have e4 : 2^(h+3) * M = 4 * (2^(h+1) * M) := by rw [show h+3 = (h+1)+2 by ring, pow_add]; ring
  have e3 : 3^(h+2) * w = 3 * (3^(h+1) * w) := by ring
  obtain ⟨z, hz⟩ : ∃ z, 3 * z + 1 = 2^(h+1) * M := ⟨(2^(h+1) * M) / 3, by omega⟩
  have ev : (2^(h+1) * M) % 2 = 0 := by
    rw [show 2^(h+1) * M = 2 * (2^h * M) by ring]; omega
  have zodd : z % 2 = 1 := by omega
  have wp := w_pos F
  have x0p : 0 < 3^(h+1) * w := Nat.mul_pos (by positivity) wp
  have x0 : 3^(h+1) * w - 1 = 2 * (2 * z) := by omega
  have hz2 : (3 * z + 1) / 2 = 2^h * M := by
    rw [hz, show 2^(h+1) * M = 2 * (2^h * M) by ring]; omega
  have e0 : n2 h w = 2^(h+1) * w - 1 := by unfold n2; rw [pow_succ]; ring_nf
  have path : shortcutStep^[2*h + 4] (n2 h w) = M := by
    rw [e0, show 2*h + 4 = h + (1 + (2 + (h+1))) by ring, iterate_add_apply, iterate_add_apply,
      iterate_add_apply, odd_run _ _ wp, x0]
    simp only [iterate_succ_apply, iterate_zero_apply, step_double]
    rw [step_odd zodd, hz2, halvings]
  have Mpos : 0 < M := by rw [hM]; exact Nat.mul_pos (by positivity) (r_pos F)
  -- M < n2
  have p3 : 3^h ≤ 2^h * 2^h := by rw [← mul_pow]; exact Nat.pow_le_pow_left (by norm_num) h
  have q1 : 3^h * w ≤ 2^h * 2^h * w := Nat.mul_le_mul_right _ p3
  have hp : 1 ≤ 2^h := Nat.one_le_two_pow
  have q2 : 2^h ≤ 2^h * 2^h * w := by
    calc 2^h = 2^h * 1 * 1 := by ring
      _ ≤ 2^h * 2^h * w := Nat.mul_le_mul (Nat.mul_le_mul_left _ hp) wp
  have big : 2^(h+3) * M < 2^(h+3) * (2^(h+1) * w - 1) := by
    have a1 : 2^(h+3) * (2^(h+1) * w - 1) = 16 * (2^h * 2^h * w) - 8 * 2^h := by
      rw [Nat.mul_sub_one, show 2^(h+3) * (2^(h+1) * w) = 16 * (2^h * 2^h * w) by ring,
        show 2^(h+3) = 8 * 2^h by ring]
    have a2 : 3^(h+2) * w = 9 * (3^h * w) := by ring
    have q3 : 2 * (3^h * w) ≤ 2^h * 2^h * w := by
      calc 2 * (3^h * w) = (2 * 3^h) * w := by ring
        _ ≤ 2^h * 2^h * w := Nat.mul_le_mul_right _ (two_three h (by omega))
    rw [a1, ← hqM, a2]
    omega
  have Mlt : M < n2 h w := by rw [e0]; exact Nat.lt_of_mul_lt_mul_left big
  -- bit horizon
  have hor : 2 * h + 4 ≤ Nat.size (n2 h w) := by
    have : 2^(2*h+4) ≤ n2 h w := by
      rw [e0]
      have : 2^(2*h+4) * 2 ≤ 2^(h+1) * w := by
        calc 2^(2*h+4) * 2 ≤ 2^(h+1) * 2^(4*h+8) := by
              rw [← pow_succ, ← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
          _ ≤ 2^(h+1) * w := Nat.mul_le_mul_left _ wb
      have : 0 < 2^(2*h+4) := by positivity
      omega
    exact (Nat.lt_size.mpr this).le
  exact drops_of_hit hor (by rw [path]; exact Mpos) (by rw [path]; exact Mlt)

theorem n3_drops (F : Family h L w r k) : drops (n3 h w) (Nat.size (n3 h w)) (n3 h w) = true := by
  have hq := F.hq
  have wb := w_big F
  have h23 := F.h23
  have hL := F.hL
  have wp := w_pos F
  obtain ⟨m, rfl⟩ : ∃ m, h = m + 2 := ⟨h - 2, by omega⟩
  obtain ⟨G, hG⟩ : ∃ G, G = 2^(L - 5 - 4*(m+2)) * r := ⟨_, rfl⟩
  have Gp : 0 < G := by rw [hG]; exact Nat.mul_pos (by positivity) (r_pos F)
  obtain ⟨P, hP⟩ : ∃ P, P = 3^m := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 2^m := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = P * w := ⟨_, rfl⟩
  obtain ⟨Dd, hDd⟩ : ∃ Dd, Dd = Q^4 * G := ⟨_, rfl⟩
  have E : 16384 * Dd = 81 * Y + 1 := by
    have : 3^(m+2+2) * w + 1 = 81 * Y + 1 := by rw [hY, hP]; ring
    rw [← this, hq, hDd, hG, hQ]
    have ex : L + 1 = 14 + 4*m + (L - 5 - 4*(m+2)) := by omega
    rw [ex, pow_add, pow_add]; ring
  obtain ⟨t, ht⟩ : ∃ t, Y = 64 * t + 15 := ⟨Y / 64, by omega⟩
  have hD : 256 * Dd = 81 * t + 19 := by omega
  have e0 : n3 (m+2) w = Q * w - 1 := by
    unfold n3
    rw [show 2^(m+2) * w = 4 * (Q * w) by rw [hQ]; ring]
    omega
  have st : shortcutStep^[6] (64 * t + 14) = 81 * t + 20 := by
    have a1 : shortcutStep (64 * t + 14) = 32 * t + 7 := by rw [step_even (by omega)]; omega
    have a2 : shortcutStep (32 * t + 7) = 48 * t + 11 := by rw [step_odd (by omega)]; omega
    have a3 : shortcutStep (48 * t + 11) = 72 * t + 17 := by rw [step_odd (by omega)]; omega
    have a4 : shortcutStep (72 * t + 17) = 108 * t + 26 := by rw [step_odd (by omega)]; omega
    have a5 : shortcutStep (108 * t + 26) = 54 * t + 13 := by rw [step_even (by omega)]; omega
    have a6 : shortcutStep (54 * t + 13) = 81 * t + 20 := by rw [step_odd (by omega)]; omega
    simp only [iterate_succ_apply, iterate_zero_apply, a1, a2, a3, a4, a5, a6]
  have p4 : (4:ℕ)^(2*(m+2)) = 256 * Q^4 := by
    calc (4:ℕ)^(2*(m+2)) = (2^2)^(2*(m+2)) := by norm_num
      _ = 256 * Q^4 := by rw [← pow_mul, hQ]; ring
  have path : shortcutStep^[5*(m+2) + 4] (n3 (m+2) w) = 1 + 3^(2*(m+2)) * G := by
    rw [e0, hQ, show 5*(m+2) + 4 = 2*(2*(m+2)) + (6 + m) by ring, iterate_add_apply,
      iterate_add_apply, odd_run _ _ wp, ← hP, ← hY, show Y - 1 = 64 * t + 14 by omega, st,
      show 81 * t + 20 = 1 + 4^(2*(m+2)) * G by rw [p4, mul_assoc, ← hDd]; omega, laps]
  have hP3 : P^3 ≤ Q^5 := by
    rw [hP, hQ, ← pow_mul, ← pow_mul, mul_comm m 3, mul_comm m 5, pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (by norm_num) m
  have hP2 : P^2 ≤ Q^4 := by
    rw [hP, hQ, ← pow_mul, ← pow_mul, mul_comm m 2, mul_comm m 4, pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (by norm_num) m
  have Qp : 1 ≤ Q := by rw [hQ]; exact Nat.one_le_two_pow
  have Q4p : 1 ≤ Q^4 := Nat.one_le_pow _ _ Qp
  have w4 : 4 ≤ w := le_trans (by
    calc 4 = 2^2 := by norm_num
      _ ≤ 2^(4*(m+2)+8) := Nat.pow_le_pow_right (by norm_num) (by omega)) wb
  have Qw : 4 ≤ Q * w := le_trans w4 (Nat.le_mul_of_pos_left _ Qp)
  have key : 16384 * Q^4 * (81 * (P^2 * G) + 2) < 16384 * Q^4 * (Q * w) := by
    have e1 : 16384 * Q^4 * (81 * (P^2 * G) + 2) = 81 * P^2 * (16384 * Dd) + 32768 * Q^4 := by
      rw [hDd]; ring
    rw [e1, E]
    have e2 : 81 * P^2 * (81 * Y + 1) = 6561 * (P^3 * w) + 81 * P^2 := by rw [hY]; ring
    have e3 : 16384 * Q^4 * (Q * w) = 16384 * (Q^5 * w) := by ring
    rw [e2, e3]
    have b1 : P^3 * w ≤ Q^5 * w := Nat.mul_le_mul_right _ hP3
    have b3 : 4 * Q^4 ≤ Q^5 * w := by
      calc 4 * Q^4 ≤ (Q * w) * Q^4 := Nat.mul_le_mul_right _ Qw
        _ = Q^5 * w := by ring
    omega
  have lt1 : 81 * (P^2 * G) + 2 < Q * w := Nat.lt_of_mul_lt_mul_left key
  have val : 1 + 3^(2*(m+2)) * G = 1 + 81 * (P^2 * G) := by rw [hP]; ring
  have big : 2^(5*m+14) ≤ n3 (m+2) w := by
    rw [e0, hQ]
    have : 2^(5*m+15) ≤ 2^m * w := by
      calc 2^(5*m+15) ≤ 2^m * 2^(4*(m+2)+8) := by
            rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ 2^m * w := Nat.mul_le_mul_left _ wb
    have : 2^(5*m+15) = 2 * 2^(5*m+14) := by rw [pow_succ]; ring
    have : 0 < 2^(5*m+14) := by positivity
    omega
  have hor : 5*(m+2) + 4 ≤ Nat.size (n3 (m+2) w) := by
    have := Nat.lt_size.mpr big
    omega
  refine drops_of_hit hor (by rw [path]; omega) ?_
  rw [path, val, e0]
  omega

/-! ## The window and `S` -/

theorem k_pos (F : Family h L w r k) : 1 ≤ k := by
  have h1 : 2^23 ≤ 2^h := Nat.pow_le_pow_right (by norm_num) F.h23
  have h2 : 2^h ≤ 2^h * w := Nat.le_mul_of_pos_right _ (w_pos F)
  have := F.hf
  omega

/-- **The window.** `r ≤ ⌊3^(2h+L+5) / 2^(u+1)⌋` gives `2^H ≤ 128·3^u`, so `n₁` survives. -/
theorem window_survives (F : Family h L w r k) (hr : r ≤ 3^(2*h+L+5) / 2^(h+L+1)) :
    Survives (n1 k) := by
  have hr' : r * 2^(h+L+1) ≤ 3^(2*h+L+5) := (Nat.le_div_iff_mul_le (by positivity)).mp hr
  have f27 : 27 * (n1 k + 1) < 64 * (2^h * w) := by rw [F.hf, n1_eq]; omega
  have q : 3^(h+2) * w < 2^(L+1) * r := by have := F.hq; omega
  have a : 3^(h+5) * (n1 k + 1) < 3^(h+5) * (64 * 3^(h+L)) := by
    calc 3^(h+5) * (n1 k + 1) = 3^(h+2) * (27 * (n1 k + 1)) := by ring
      _ < 3^(h+2) * (64 * (2^h * w)) := Nat.mul_lt_mul_of_pos_left f27 (by positivity)
      _ = 64 * 2^h * (3^(h+2) * w) := by ring
      _ ≤ 64 * 2^h * (2^(L+1) * r) := Nat.mul_le_mul_left _ q.le
      _ = 64 * (r * 2^(h+L+1)) := by ring
      _ ≤ 64 * 3^(2*h+L+5) := Nat.mul_le_mul_left _ hr'
      _ = 3^(h+5) * (64 * 3^(h+L)) := by ring
  have b : n1 k + 1 < 64 * 3^(h+L) := Nat.lt_of_mul_lt_mul_left a
  have pos : 0 < n1 k := by rw [n1_eq]; omega
  apply n1_survives F
  have := size_pow_le pos
  omega

open OneFamilySparseS in
/-- `n₁` surviving puts `B` in `S`, via row 0 of the paper table at `t = k − 1`. -/
theorem S_of_n1 (hk : 1 ≤ k) (hs : Survives (n1 k)) : S (B k) := by
  have e1 : TriplingOneFamilySparseRequests.parent (toRay row0) (k - 1) = B k := by
    show 154 + 144 * (k - 1) = B k
    unfold B; omega
  have e2 : TriplingOneFamilySparseRequests.source (toRay row0) (k - 1) = n1 k := by
    show 615 + 576 * (k - 1) = n1 k
    rw [n1_eq]; omega
  have h := TriplingOneFamilySparseRequests.sparse_of_request (fuel := Nat.size) (rays := rays)
    (List.mem_map_of_mem row0_mem) (t := k - 1) (by decide) (by rw [e1]; unfold B; omega)
    (by rw [e2]; exact hs)
  rw [e1] at h
  exact h

/-- The window lies in `S`. -/
theorem window_S (F : Family h L w r k) (hr : r ≤ 3^(2*h+L+5) / 2^(h+L+1)) :
    OneFamilySparseS.S (B k) :=
  S_of_n1 (k_pos F) (window_survives F hr)

/-- The exact request screen for this family, as a hypothesis: `B ∈ S` only through one of the
three physical sources. -/
def Screen (h w k : ℕ) : Prop :=
  OneFamilySparseS.S (B k) → Survives (n1 k) ∨ Survives (n2 h w) ∨ Survives (n3 h w)

/-- Under the screen, `B ∈ S` iff `n₁` survives. -/
theorem S_iff_n1 (F : Family h L w r k) (screen : Screen h w k) :
    OneFamilySparseS.S (B k) ↔ Survives (n1 k) := by
  refine ⟨fun hS => ?_, S_of_n1 (k_pos F)⟩
  rcases screen hS with h1 | h2 | h3
  · exact h1
  · exact absurd ((n2_drops F).symm.trans h2) (by decide)
  · exact absurd ((n3_drops F).symm.trans h3) (by decide)

/-! ## The negative upper tower lies in `S` -/

theorem tower_ratio (m : ℕ) : ∀ s, 4 * m + 34 ≤ s → 2 * 3^(m+3) * 2^s ≤ 3^s := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base =>
    have a : (2^m)^4 ≤ (3^m)^3 := by
      rw [← pow_mul, ← pow_mul, mul_comm m 4, mul_comm m 3, pow_mul, pow_mul]
      exact Nat.pow_le_pow_left (by norm_num) m
    have e1 : 2 * 3^(m+3) * 2^(4*m+34) = (54 * 2^34) * ((2^m)^4 * 3^m) := by ring
    have e2 : 3^(4*m+34) = 3^34 * ((3^m)^3 * 3^m) := by ring
    rw [e1, e2]
    calc (54 * 2^34) * ((2^m)^4 * 3^m) ≤ (54 * 2^34) * ((3^m)^3 * 3^m) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ a)
      _ ≤ 3^34 * ((3^m)^3 * 3^m) := Nat.mul_le_mul_right _ (by norm_num)
  | succ s _ ih =>
    calc 2 * 3^(m+3) * 2^(s+1) = 2 * (2 * 3^(m+3) * 2^s) := by ring
      _ ≤ 2 * 3^s := by omega
      _ ≤ 3^(s+1) := by rw [pow_succ]; omega

/-- **The negative upper tower is in `S`.** -/
theorem tower_S {h N m w k : ℕ} (h23 : 23 ≤ h) (hN : 6 * h + 12 ≤ N) (hm : 4 * m + 11 ≤ N)
    (hw : w ≤ 2^N * 3^(m+5)) (dvd : 2^N ∣ 3^(h+2) * w + 1) (hf : 2^h * w = 17 + 243 * k) :
    OneFamilySparseS.S (B k) := by
  have wodd : w % 2 = 1 := by
    by_contra hc
    obtain ⟨c, rfl⟩ : ∃ c, w = 2 * c := ⟨w / 2, by omega⟩
    have h2 : (2:ℕ) ∣ 3^(h+2) * (2 * c) + 1 := dvd_trans (dvd_pow_self 2 (by omega)) dvd
    rw [show 3^(h+2) * (2 * c) + 1 = 2 * (3^(h+2) * c) + 1 by ring] at h2
    omega
  obtain ⟨e, r, rodd, hr⟩ := Nat.exists_eq_two_pow_mul_odd (n := 3^(h+2) * w + 1) (by omega)
  have r1 : r % 2 = 1 := Nat.odd_iff.mp rodd
  have eN : N ≤ e := by
    by_contra hc
    push Not at hc
    have d2 : 2^e * 2 ∣ 2^e * r := by
      rw [← pow_succ, ← hr]; exact dvd_trans (Nat.pow_dvd_pow 2 (by omega)) dvd
    have := Nat.dvd_of_mul_dvd_mul_left (by positivity) d2
    omega
  obtain ⟨L, rfl⟩ : ∃ L, e = L + 1 := ⟨e - 1, by omega⟩
  have F : Family h L w r k := ⟨h23, by omega, wodd, r1, hf, hr⟩
  apply window_S F
  rw [Nat.le_div_iff_mul_le (by positivity)]
  have t := tower_ratio m (h + N) (by omega)
  have A : r * 2^(h+L+1) = 2^h * (3^(h+2) * w + 1) := by rw [hr]; ring
  have B1 : 3^(h+2) * w ≤ 3^(h+2) * (2^N * 3^(m+5)) := Nat.mul_le_mul_left _ hw
  have C1 : 3^(2*h+N+4) ≤ 3^(2*h+L+5) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have t2 : 3^(h+4) * (2 * 3^(m+3) * 2^(h+N)) ≤ 3^(h+4) * 3^(h+N) := Nat.mul_le_mul_left _ t
  have e1 : 3^(h+4) * 3^(h+N) = 3^(2*h+N+4) := by ring
  have e2 : 3^(h+4) * (2 * 3^(m+3) * 2^(h+N)) =
      2 * (2^h * (3^(h+2) * (2^N * 3^(m+5)))) := by ring
  have e3 : 2^h ≤ 2^h * (3^(h+2) * (2^N * 3^(m+5))) := Nat.le_mul_of_pos_right _ (by positivity)
  have e4 : 2^h * (3^(h+2) * w + 1) = 2^h * (3^(h+2) * w) + 2^h := by ring
  have e5 : 2^h * (3^(h+2) * w) ≤ 2^h * (3^(h+2) * (2^N * 3^(m+5))) := Nat.mul_le_mul_left _ B1
  rw [A]
  omega

/-- **Unbounded `S` in every ternary ball.** -/
theorem S_in_every_ball (m a M : ℕ) :
    ∃ k, M ≤ k ∧ k % 3^m = a % 3^m ∧ OneFamilySparseS.S (B k) := by
  obtain ⟨h, hh⟩ : ∃ h, h = 23 + M := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = 6 * h + 12 + 4 * m + 11 := ⟨_, rfl⟩
  have co2 : Nat.Coprime (3^(h+2)) (2^N) := Nat.Coprime.pow _ _ (by norm_num)
  obtain ⟨x, -, hx⟩ := Nat.exists_mul_mod_eq_of_coprime (2^N - 1) co2 (by positivity)
  have co3 : Nat.Coprime (2^h) (3^(m+5)) := Nat.Coprime.pow _ _ (by norm_num)
  obtain ⟨y, -, hy⟩ := Nat.exists_mul_mod_eq_of_coprime (17 + 243 * a) co3 (by positivity)
  have co : Nat.Coprime (2^N) (3^(m+5)) := Nat.Coprime.pow _ _ (by norm_num)
  obtain ⟨w, hw2, hw3, wlt⟩ : ∃ w, Nat.ModEq (2^N) w x ∧ Nat.ModEq (3^(m+5)) w y ∧
      w < 2^N * 3^(m+5) :=
    ⟨Nat.chineseRemainder co x y, (Nat.chineseRemainder co x y).2.1,
      (Nat.chineseRemainder co x y).2.2,
      Nat.chineseRemainder_lt_mul co x y (by positivity) (by positivity)⟩
  have p : 1 ≤ 2^N := Nat.one_le_two_pow
  have m1 : (3^(h+2) * w) % 2^N = (2^N - 1) % 2^N := by
    rw [← hx]; exact Nat.ModEq.mul_left _ hw2
  rw [Nat.mod_eq_of_lt (by omega : 2^N - 1 < 2^N)] at m1
  have d : 2^N ∣ 3^(h+2) * w + 1 := by
    have := Nat.div_add_mod (3^(h+2) * w) (2^N)
    exact Dvd.intro ((3^(h+2) * w) / 2^N + 1) (by rw [mul_add, mul_one]; omega)
  have wpos : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h0 | h0
    · subst h0
      have h2 : (2:ℕ) ∣ 1 := by
        have := dvd_trans (dvd_pow_self 2 (by omega : N ≠ 0)) d
        simp at this
      omega
    · exact h0
  have mf : (2^h * w) % 3^(m+5) = (17 + 243 * a) % 3^(m+5) := by
    rw [← hy]; exact Nat.ModEq.mul_left _ hw3
  have p243 : 3^(m+5) = 243 * 3^m := by ring
  have dv : 243 ∣ 3^(m+5) := by rw [p243]; exact dvd_mul_right _ _
  have f243 : (2^h * w) % 243 = 17 := by
    have := congrArg (· % 243) mf
    simp only [Nat.mod_mod_of_dvd _ dv] at this
    omega
  obtain ⟨k, hk⟩ : ∃ k, 2^h * w = 17 + 243 * k := ⟨(2^h * w) / 243, by omega⟩
  refine ⟨k, ?_, ?_, tower_S (by omega) (by omega) (by omega) wlt.le d hk⟩
  · have h1 : 2^h ≤ 2^h * w := Nat.le_mul_of_pos_right _ wpos
    have h2 : 2^h = 8388608 * 2^M := by rw [hh, pow_add]; norm_num
    have h3 := @Nat.lt_two_pow_self M
    omega
  · have e : Nat.ModEq (243 * 3^m) (243 * k) (243 * a) := by
      rw [hk] at mf
      unfold Nat.ModEq
      rw [← p243]
      exact Nat.ModEq.add_left_cancel' 17 mf
    exact Nat.ModEq.mul_left_cancel' (by norm_num) e

end CollatzConjecture.TwoCrestSourceWindow
