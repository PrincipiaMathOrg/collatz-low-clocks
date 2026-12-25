import Collatz.Ledger.MixedResiduesMore
import Mathlib.Tactic

/-! # The linear first-entry lag on both genuine sparse upper rises

Part lean-ebdb3a1efd42 (hand proof n-f5a0f19c91; CRT family n-7098c4c163).
Let `f = 2^h w`, `q = 3^(h+2) w`, `27 B + 2 = 16 f`, `U = 9B - 1`, `T = shortcutStep`.
The two rising segments are
`Y_j = 3^j 2^(h+2-j) w - 1` (`j ≤ h+2`, raw clock `2+j`) and
`Z_j = 3^j (q+1)/2^(j+1) - 1` (`j < N`, raw clock `h+5+j`, `2^N ∣ q+1`).
`rise_Y`/`rise_Z` prove these are the forward iterates of `U` (for odd `w`).

For any `d > 0` with `d + 1 ≤ 9B` whose forward orbit first meets the two rising segments at
clock `i`, at an interior vertex (`j ≥ 1`):
* `lag_Y`: entering at `Y_j` forces `i ≥ j + 2 ((3j+15)/10)`;
* `lag_Z`: entering at `Z_j` forces `i ≥ h + j + 2 ((3j+15)/10)`;
* `bounded_lag_Z`: a receiver clock `i ≤ h+5+j+Δ` at `Z_j` forces `3j ≤ 5Δ + 19`.
`face_bound`/`cash_bound` give `d + 1 ≤ 9B` for both faces of an eligible strict-price
comparison `V c < B` (with `c ≤ V c`) and for cash-labelled `196609 d ≤ B`.

Proof. First entry excludes the odd predecessor `Y_{j-1}` (resp. `Z_{j-1}`), so the
entering step comes from `2y`. Run the last `j` inverse branches from the signed `-1`: with
`v = -signed - 1` the invariant `2^k (y+1) = 3^o (a+1+v)` holds, `3^j ∣ y+1` makes each legal
odd inverse legal for the shadow, and the counting core (`Run`, copied from the note) gives
`10e ≥ 3j+6` doubles. Each double is a forward even step with `3(Tn+1) ≤ 2(n+1)`, and every
step has `2(Tn+1) ≤ 3(n+1)`, so `2^O 3^e (y+1) ≤ 3^O 2^e (d+1)` with `O = i - e`. Comparing
with the exact segment heights gives `i - 2e ≥ j` (resp. `h + j`).

The theorem excludes only bounded-relative-lag interior entry, not arbitrary inverse paths.
It does not use membership of `B` in `S`; it holds for every parameter of the family shape.
-/

namespace CollatzConjecture.SparseUpperRiseLag
open Function

/-! ## Signed-word counting core (from n-f5a0f19c91) -/

inductive Run : ℕ → ℕ → ℕ → Prop
  | seed : Run 0 0 3
  | double (prior : Run e o v) : Run (e+1) o (2*v+1)
  | oddInverse (prior : Run e o (3*u)) : Run e (o+1) (2*u)

theorem floor {e o v : ℕ} (run : Run e o v) : 2 ≤ v := by
  induction run with
  | seed => decide
  | double prior ih => omega
  | oddInverse prior ih => omega

theorem weighted {e o v : ℕ} (run : Run e o v) :
    (v : ℚ) ≤ 3*(5/2)^e*(2/3)^o := by
  induction run with
  | seed => norm_num
  | @double e o v prior ih =>
    have lower : (2:ℚ) ≤ v := by exact_mod_cast floor prior
    calc
      ((2*v+1 : ℕ):ℚ) = 2*(v:ℚ)+1 := by push_cast; ring
      _ ≤ (5/2)*(v:ℚ) := by linarith
      _ ≤ (5/2)*(3*(5/2)^e*(2/3)^o) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = 3*(5/2)^(e+1)*(2/3)^o := by rw [pow_succ]; ring
  | @oddInverse e o u prior ih =>
    calc
      ((2*u : ℕ):ℚ) = (2/3)*((3*u : ℕ):ℚ) := by push_cast; ring
      _ ≤ (2/3)*(3*(5/2)^e*(2/3)^o) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = 3*(5/2)^e*(2/3)^(o+1) := by rw [pow_succ]; ring

theorem odd_count {e o v : ℕ} (run : Run e o v) : 3*o ≤ 7*e+8 := by
  have lower : (1:ℚ) ≤ v := by
    exact_mod_cast (show 1 ≤ v from (by decide : 1≤2).trans (floor run))
  have ratio : ((3/2):ℚ)^o ≤ 3*(5/2)^e := by
    calc
      ((3/2):ℚ)^o = 1*((3/2)^o) := by ring
      _ ≤ (v:ℚ)*(3/2)^o := mul_le_mul_of_nonneg_right lower (by positivity)
      _ ≤ (3*(5/2)^e*(2/3)^o)*(3/2)^o := mul_le_mul_of_nonneg_right (weighted run) (by positivity)
      _ = 3*(5/2)^e := by rw [mul_assoc, ←mul_pow]; norm_num
  have strict : ((3/2):ℚ)^(3*o) < ((3/2):ℚ)^(7*e+9) := calc
    ((3/2):ℚ)^(3*o) = (((3/2):ℚ)^o)^3 := by rw [Nat.mul_comm 3, pow_mul]
    _ ≤ (3*(5/2)^e)^3 := pow_le_pow_left₀ (by positivity) ratio 3
    _ = 27*(((5/2):ℚ)^3)^e := by
      rw [mul_pow, ←pow_mul, Nat.mul_comm e 3, pow_mul]
      norm_num
    _ ≤ 27*((((3/2):ℚ)^7)^e) :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by norm_num : ((5/2):ℚ)^3 ≤ ((3/2):ℚ)^7) e)
        (by positivity)
    _ < (((3/2):ℚ)^9)*((((3/2):ℚ)^7)^e) :=
      mul_lt_mul_of_pos_right (by norm_num) (by positivity)
    _ = ((3/2):ℚ)^(7*e+9) := by rw [←pow_mul, pow_add]; ring
  by_contra bad
  exact (not_lt_of_ge (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤3/2) (show 7*e+9≤3*o by omega))) strict

theorem full_count {e o v : ℕ} (run : Run e o v) :
    3*(e+2+o)+6 ≤ 10*(e+2) := by
  have limit := odd_count run
  omega

/-- Inverse branches of the shadow `v = -signed-1` after the forced first double `0 ↦ 1`. -/
inductive Walk : ℕ → ℕ → ℕ → Prop
  | first : Walk 1 0 1
  | double (prior : Walk e o v) : Walk (e+1) o (2*v+1)
  | oddInverse (prior : Walk e o (3*u)) : Walk e (o+1) (2*u)

theorem walk_run {e o v : ℕ} (w : Walk e o v) :
    (e = 1 ∧ o = 0 ∧ v = 1) ∨ (2 ≤ e ∧ Run (e-2) o v) := by
  induction w with
  | first => exact Or.inl ⟨rfl, rfl, rfl⟩
  | @double e o v prior ih =>
    rcases ih with ⟨rfl, rfl, rfl⟩ | ⟨he, r⟩
    · exact Or.inr ⟨le_refl _, Run.seed⟩
    · refine Or.inr ⟨by omega, ?_⟩
      rw [show e + 1 - 2 = (e - 2) + 1 by omega]
      exact Run.double r
  | @oddInverse e o u prior ih =>
    rcases ih with ⟨_, _, h⟩ | ⟨he, r⟩
    · omega
    · exact Or.inr ⟨he, Run.oddInverse r⟩

theorem walk_count {e o v : ℕ} (w : Walk e o v) : 3*(e+o)+6 ≤ 10*e := by
  rcases walk_run w with ⟨rfl, rfl, rfl⟩ | ⟨he, r⟩
  · norm_num
  · have := full_count r
    rw [show e - 2 + 2 = e by omega] at this
    omega

/-! ## One-step facts for the shortcut -/

theorem step_even {n : ℕ} (h : n % 2 = 0) : shortcutStep n = n / 2 := by
  simp [shortcutStep, Nat.even_iff, h]

theorem step_odd {n : ℕ} (h : n % 2 = 1) : shortcutStep n = (3*n+1) / 2 := by
  simp [shortcutStep, Nat.even_iff, h]

theorem step_pos {n : ℕ} (h : 0 < n) : 0 < shortcutStep n := by
  rcases Nat.mod_two_eq_zero_or_one n with e | o
  · rw [step_even e]; omega
  · rw [step_odd o]; omega

theorem iter_pos {d : ℕ} (h : 0 < d) : ∀ p, 0 < shortcutStep^[p] d
  | 0 => h
  | p+1 => by rw [iterate_succ_apply']; exact step_pos (iter_pos h p)

theorem height_step (n : ℕ) : 2*(shortcutStep n+1) ≤ 3*(n+1) := by
  rcases Nat.mod_two_eq_zero_or_one n with e | o
  · rw [step_even e]; omega
  · rw [step_odd o]; omega

theorem height_iter (d : ℕ) : ∀ p, 2^p*(shortcutStep^[p] d+1) ≤ 3^p*(d+1)
  | 0 => by simp
  | p+1 => by
    rw [iterate_succ_apply', pow_succ, pow_succ]
    have a := height_step (shortcutStep^[p] d)
    have b := height_iter d p
    calc 2^p*2*(shortcutStep (shortcutStep^[p] d)+1)
        = 2^p*(2*(shortcutStep (shortcutStep^[p] d)+1)) := by ring
      _ ≤ 2^p*(3*(shortcutStep^[p] d+1)) := Nat.mul_le_mul_left _ a
      _ = 3*(2^p*(shortcutStep^[p] d+1)) := by ring
      _ ≤ 3*(3^p*(d+1)) := Nat.mul_le_mul_left _ b
      _ = 3^p*3*(d+1) := by ring

/-- The two predecessors of `y`. -/
theorem pred_cases {a y : ℕ} (h : shortcutStep a = y) : a = 2*y ∨ (a % 2 = 1 ∧ 3*a+1 = 2*y) := by
  rcases Nat.mod_two_eq_zero_or_one a with e | o
  · rw [step_even e] at h; omega
  · rw [step_odd o] at h; omega

/-! ## The backward shadow -/

theorem shadow {d i y j : ℕ} (hd : 0 < d) (hy : shortcutStep^[i] d = y) (div : 3^j ∣ y+1)
    (prev : shortcutStep^[i-1] d = 2*y) :
    ∀ k, 1 ≤ k → k ≤ i → k ≤ j → ∃ e o v, e + o = k ∧ Walk e o v ∧
      2^k*(y+1) = 3^o*(shortcutStep^[i-k] d + 1 + v) ∧
      2^o*3^e*(y+1) ≤ 3^o*2^e*(shortcutStep^[i-k] d + 1) := by
  have ypos : 0 < y := hy ▸ iter_pos hd i
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro _ _
    refine ⟨1, 0, 1, rfl, Walk.first, ?_, ?_⟩
    · rw [prev]; ring
    · rw [prev]; simp; omega
  | succ k hk ih =>
    intro hi hj
    obtain ⟨e, o, v, ho, w, eq, ht⟩ := ih (by omega) (by omega)
    set a := shortcutStep^[i-k] d with ha
    set a' := shortcutStep^[i-(k+1)] d with ha'
    have link : shortcutStep a' = a := by
      rw [ha, ha', ← iterate_succ_apply' shortcutStep]
      congr 1; omega
    have apos : 0 < a := iter_pos hd _
    rcases pred_cases link with dbl | ⟨odd, rel⟩
    · refine ⟨e+1, o, 2*v+1, by omega, Walk.double w, ?_, ?_⟩
      · rw [dbl, pow_succ]
        calc 2^k*2*(y+1) = 2*(2^k*(y+1)) := by ring
          _ = 2*(3^o*(a+1+v)) := by rw [eq]
          _ = 3^o*(2*a+1+(2*v+1)) := by ring
      · rw [dbl, pow_succ, pow_succ]
        calc 2^o*(3^e*3)*(y+1) = 3*(2^o*3^e*(y+1)) := by ring
          _ ≤ 3*(3^o*2^e*(a+1)) := Nat.mul_le_mul_left _ ht
          _ = 3^o*2^e*(3*(a+1)) := by ring
          _ ≤ 3^o*2^e*(2*(2*a+1)) := Nat.mul_le_mul_left _ (by omega)
          _ = 3^o*(2^e*2)*(2*a+1) := by ring
    · -- the odd inverse is legal for the shadow: `3 ∣ v`
      have three : 3^(o+1) ∣ 2^k*(y+1) :=
        Dvd.dvd.mul_left ((pow_dvd_pow 3 (by omega)).trans div) _
      rw [eq, pow_succ] at three
      have t3 : 3 ∣ a+1+v := Nat.dvd_of_mul_dvd_mul_left (by positivity) three
      obtain ⟨u, rfl⟩ : 3 ∣ v := by omega
      refine ⟨e, o+1, 2*u, by omega, Walk.oddInverse w, ?_, ?_⟩
      · rw [pow_succ, pow_succ]
        calc 2^k*2*(y+1) = 2*(2^k*(y+1)) := by ring
          _ = 2*(3^o*(a+1+3*u)) := by rw [eq]
          _ = 3^o*(2*a+2+6*u) := by ring
          _ = 3^o*(3*a'+3+6*u) := by rw [show 2*a+2+6*u = 3*a'+3+6*u by omega]
          _ = 3^o*3*(a'+1+2*u) := by ring
      · rw [pow_succ, pow_succ]
        calc 2^o*2*3^e*(y+1) = 2*(2^o*3^e*(y+1)) := by ring
          _ ≤ 2*(3^o*2^e*(a+1)) := Nat.mul_le_mul_left _ ht
          _ = 3^o*2^e*(2*a+2) := by ring
          _ = 3^o*2^e*(3*a'+3) := by rw [show 2*a+2 = 3*a'+3 by omega]
          _ = 3^o*3*2^e*(a'+1) := by ring

/-- The generic lag: a height comparison `L + j + e ≤ O` at the entry vertex turns the
    forced even entry and `3^j ∣ y+1` into `i ≥ L + j + 2⌈(3j+6)/10⌉`. -/
theorem lag_core {d i y j L : ℕ} (hd : 0 < d) (hj : 1 ≤ j) (hy : shortcutStep^[i] d = y)
    (div : 3^j ∣ y+1) (prev : 1 ≤ i → shortcutStep^[i-1] d = 2*y)
    (height : ∀ O e, 2^O*3^e*(y+1) ≤ 3^O*2^e*(d+1) → L + j + e ≤ O) :
    L + j + 2*((3*j+15)/10) ≤ i := by
  rcases Nat.eq_zero_or_pos i with rfl | ipos
  · have := height 0 0 (by simp at hy; simp [hy])
    omega
  obtain ⟨e, o, v, ho, w, -, ht⟩ :=
    shadow hd hy div (prev ipos) (min i j) (by omega) (min_le_left _ _) (min_le_right _ _)
  have early := height_iter d (i - min i j)
  have total : 2^(o+(i-min i j))*3^e*(y+1) ≤ 3^(o+(i-min i j))*2^e*(d+1) := by
    rw [pow_add, pow_add]
    calc 2^o*2^(i-min i j)*3^e*(y+1) = 2^(i-min i j)*(2^o*3^e*(y+1)) := by ring
      _ ≤ 2^(i-min i j)*(3^o*2^e*(shortcutStep^[i-min i j] d+1)) := Nat.mul_le_mul_left _ ht
      _ = 3^o*2^e*(2^(i-min i j)*(shortcutStep^[i-min i j] d+1)) := by ring
      _ ≤ 3^o*2^e*(3^(i-min i j)*(d+1)) := Nat.mul_le_mul_left _ early
      _ = 3^o*3^(i-min i j)*2^e*(d+1) := by ring
  have big := height _ _ total
  have kj : min i j = j := by omega
  have cnt := walk_count w
  rw [kj] at ho
  omega

/-! ## The two rising segments -/

def Y (h w j : ℕ) : ℕ := 3^j * 2^(h+2-j) * w - 1

def Z (q j : ℕ) : ℕ := 3^j * ((q+1) / 2^(j+1)) - 1

/-- The vertex set of the two rising segments (`q = 3^(h+2) w`). -/
def OnRise (h w N n : ℕ) : Prop :=
  (∃ j ≤ h+2, n = Y h w j) ∨ (∃ j < N, n = Z (3^(h+2)*w) j)

theorem pow_lemma_Y (t : ℕ) (h : 1 ≤ t) : 2^(t+2) ≤ 3^(t+1) := by
  induction t, h using Nat.le_induction with
  | base => norm_num
  | succ t _ ih =>
    show 2^((t+2)+1) ≤ 3^((t+1)+1)
    rw [pow_succ 2 (t+2), pow_succ 3 (t+1)]; omega

theorem pow_lemma_Z (t : ℕ) (h : 1 ≤ t) : 2^(t+5) ≤ 3^(t+3) := by
  induction t, h using Nat.le_induction with
  | base => norm_num
  | succ t _ ih =>
    show 2^((t+5)+1) ≤ 3^((t+3)+1)
    rw [pow_succ 2 (t+5), pow_succ 3 (t+3)]; omega

theorem Y_succ_eq {h w j : ℕ} (hw : 0 < w) (hj : j ≤ h+2) :
    Y h w j + 1 = 3^j * 2^(h+2-j) * w := by
  unfold Y
  have : 0 < 3^j * 2^(h+2-j) * w := by positivity
  omega

theorem height_Y {h w j B d : ℕ} (hw : 0 < w) (hB : 27*B+2 = 16*(2^h*w)) (hdB : d+1 ≤ 9*B)
    (hj : j ≤ h+2) : ∀ O e, 2^O*3^e*(Y h w j+1) ≤ 3^O*2^e*(d+1) → 0 + j + e ≤ O := by
  intro O e le
  by_contra bad
  obtain ⟨t, ht⟩ : ∃ t, j + e = O + t := ⟨j + e - O, by omega⟩
  obtain ⟨r, hr⟩ : ∃ r, h + 2 = j + r := ⟨h + 2 - j, by omega⟩
  rw [Y_succ_eq hw hj, show h+2-j = r by omega] at le
  have hf : 16*(2^h*w) = 2^(j+r+2)*w := by
    rw [show j+r+2 = h+4 by omega, pow_add]; ring
  have key : (3^O*2^O*(2^r*w))*3^(t+1) < (3^O*2^O*(2^r*w))*2^(t+2) := by
    calc (3^O*2^O*(2^r*w))*3^(t+1) = 3*(2^O*3^(j+e)*(2^r*w)) := by
            rw [ht]; ring
      _ = 3*(2^O*3^e*(3^j*2^r*w)) := by ring
      _ ≤ 3*(3^O*2^e*(d+1)) := Nat.mul_le_mul_left _ le
      _ = 3^O*2^e*(3*(d+1)) := by ring
      _ < 3^O*2^e*(16*(2^h*w)) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
      _ = 3^O*2^(e+j)*2^(r+2)*w := by rw [hf]; ring
      _ = (3^O*2^O*(2^r*w))*2^(t+2) := by rw [show e+j = O+t by omega]; ring
  have := Nat.lt_of_mul_lt_mul_left key
  have := pow_lemma_Y t (by omega)
  omega

theorem Z_shape {q N j : ℕ} (hN : 2^N ∣ q+1) (hj : j < N) :
    ∃ c, 0 < c ∧ (q+1) / 2^(j+1) = 2^(N-(j+1)) * c ∧ q + 1 = 2^(j+1) * (2^(N-(j+1)) * c) := by
  obtain ⟨c, hc⟩ := hN
  have split : 2^N = 2^(j+1) * 2^(N-(j+1)) := by rw [← pow_add]; congr 1; omega
  have cpos : 0 < c := by
    rcases Nat.eq_zero_or_pos c with rfl | p
    · simp at hc
    · exact p
  refine ⟨c, cpos, ?_, ?_⟩
  · rw [hc, split, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by positivity)]
  · rw [hc, split, Nat.mul_assoc]

theorem height_Z {h w N j B d : ℕ} (hw : 0 < w) (hB : 27*B+2 = 16*(2^h*w)) (hdB : d+1 ≤ 9*B)
    (hN : 2^N ∣ 3^(h+2)*w+1) (hj : j < N) :
    ∀ O e, 2^O*3^e*(Z (3^(h+2)*w) j+1) ≤ 3^O*2^e*(d+1) → h + j + e ≤ O := by
  intro O e le
  obtain ⟨c, cpos, quo, whole⟩ := Z_shape hN hj
  set g := 2^(N-(j+1)) * c with hg
  have gpos : 0 < g := by positivity
  have zval : Z (3^(h+2)*w) j + 1 = 3^j * g := by
    unfold Z; rw [quo]; have : 0 < 3^j * g := by positivity
    omega
  rw [zval] at le
  by_contra bad
  obtain ⟨t, ht⟩ : ∃ t, h + j + e = O + t := ⟨h + j + e - O, by omega⟩
  have key : (3^O*2^O*w)*3^(t+3) < (3^O*2^O*w)*2^(t+5) := by
    calc (3^O*2^O*w)*3^(t+3) = 2^O*3^(h+j+e)*(3^3*w) := by rw [ht]; ring
      _ = 2^O*3^e*3^j*(3*(3^(h+2)*w)) := by ring
      _ < 2^O*3^e*3^j*(3*(3^(h+2)*w+1)) := by
            apply Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
      _ = 3*2^(j+1)*(2^O*3^e*(3^j*g)) := by rw [whole]; ring
      _ ≤ 3*2^(j+1)*(3^O*2^e*(d+1)) := Nat.mul_le_mul_left _ le
      _ = 2^(j+1)*3^O*2^e*(3*(d+1)) := by ring
      _ ≤ 2^(j+1)*3^O*2^e*(16*(2^h*w)) := Nat.mul_le_mul_left _ (by omega)
      _ = 3^O*2^(h+j+e)*2^5*w := by ring
      _ = (3^O*2^O*w)*2^(t+5) := by rw [ht]; ring
  have := Nat.lt_of_mul_lt_mul_left key
  have := pow_lemma_Z t (by omega)
  omega

/-- On the first segment, `Y_m = 2P-1` and `Y_{m+1} = 3P-1`. -/
theorem Y_pair {h w m : ℕ} (hw : 0 < w) (hm : m + 1 ≤ h + 2) :
    ∃ P, 0 < P ∧ Y h w m = 2*P - 1 ∧ Y h w (m+1) = 3*P - 1 := by
  refine ⟨3^m * 2^(h+1-m) * w, by positivity, ?_, ?_⟩
  · unfold Y; rw [show h+2-m = (h+1-m)+1 by omega, pow_succ]; ring_nf
  · unfold Y; rw [show h+2-(m+1) = h+1-m by omega, pow_succ]; ring_nf

/-- On the second segment, `Z_m = 2P-1` and `Z_{m+1} = 3P-1`. -/
theorem Z_pair {q N m : ℕ} (hN : 2^N ∣ q+1) (hm : m + 1 < N) :
    ∃ P, 0 < P ∧ Z q m = 2*P - 1 ∧ Z q (m+1) = 3*P - 1 := by
  obtain ⟨c, cpos, quo, -⟩ := Z_shape hN hm
  obtain ⟨c', cpos', quo', -⟩ := Z_shape hN (show m < N by omega)
  have e1 : (q+1) / 2^(m+1) = 2 * ((q+1) / 2^(m+1+1)) := by
    obtain ⟨c0, hc0⟩ := hN
    have s1 : 2^N = 2^(m+1) * (2 * 2^(N-(m+2))) := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    have s2 : 2^N = 2^(m+1+1) * 2^(N-(m+2)) := by rw [← pow_add]; congr 1; omega
    rw [hc0]
    conv_lhs => rw [s1, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by positivity)]
    conv_rhs => rw [s2, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by positivity)]
    ring
  refine ⟨3^m * ((q+1) / 2^(m+1+1)), ?_, ?_, ?_⟩
  · rw [quo]; positivity
  · unfold Z; rw [e1]; ring_nf
  · unfold Z; rw [pow_succ]; ring_nf

/-- First entry at an interior vertex `y = 3P-1` whose odd predecessor `2P-1` is excluded
    forces the even predecessor. -/
theorem even_entry {a P : ℕ} (hP : 0 < P) (step : shortcutStep a = 3*P - 1) (other : a ≠ 2*P - 1) :
    a = 2*(3*P - 1) := by
  rcases pred_cases step with h | ⟨_, rel⟩
  · exact h
  · exact absurd (by omega) other

theorem Y_dvd {h w j : ℕ} (hw : 0 < w) (hj : j ≤ h+2) : 3^j ∣ Y h w j + 1 := by
  rw [Y_succ_eq hw hj, Nat.mul_assoc]; exact Dvd.intro _ rfl

theorem Z_dvd {q N j : ℕ} (hN : 2^N ∣ q+1) (hj : j < N) : 3^j ∣ Z q j + 1 := by
  obtain ⟨c, cpos, quo, -⟩ := Z_shape hN hj
  unfold Z; rw [quo]
  have : 0 < 3^j * (2^(N-(j+1)) * c) := by positivity
  rw [Nat.sub_add_cancel this]; exact Dvd.intro _ rfl

/-! ## The lag theorems -/

theorem lag_Y {h w N B d i j : ℕ} (hw : 0 < w) (hB : 27*B+2 = 16*(2^h*w)) (hd : 0 < d)
    (hdB : d+1 ≤ 9*B) (hj : 1 ≤ j) (hjh : j ≤ h+2)
    (entry : shortcutStep^[i] d = Y h w j)
    (first : ∀ p < i, ¬ OnRise h w N (shortcutStep^[p] d)) :
    j + 2*((3*j+15)/10) ≤ i := by
  have core := lag_core (L := 0) hd hj entry (Y_dvd hw hjh) ?_ (height_Y hw hB hdB hjh)
  · omega
  intro ipos
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  obtain ⟨P, hP, ym, ym1⟩ := Y_pair (h := h) hw hjh
  have step : shortcutStep (shortcutStep^[i-1] d) = 3*P - 1 := by
    rw [← iterate_succ_apply' shortcutStep, show (i-1).succ = i by omega, entry, ym1]
  have other : shortcutStep^[i-1] d ≠ 2*P - 1 := by
    intro hit
    exact first (i-1) (by omega) (Or.inl ⟨m, by omega, by rw [hit, ym]⟩)
  rw [even_entry hP step other, ym1]

theorem lag_Z {h w N B d i j : ℕ} (hw : 0 < w) (hB : 27*B+2 = 16*(2^h*w)) (hd : 0 < d)
    (hdB : d+1 ≤ 9*B) (hN : 2^N ∣ 3^(h+2)*w+1) (hj : 1 ≤ j) (hjN : j < N)
    (entry : shortcutStep^[i] d = Z (3^(h+2)*w) j)
    (first : ∀ p < i, ¬ OnRise h w N (shortcutStep^[p] d)) :
    h + j + 2*((3*j+15)/10) ≤ i := by
  refine lag_core hd hj entry (Z_dvd hN hjN) ?_ (height_Z hw hB hdB hN hjN)
  intro ipos
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  obtain ⟨P, hP, zm, zm1⟩ := Z_pair hN hjN
  have step : shortcutStep (shortcutStep^[i-1] d) = 3*P - 1 := by
    rw [← iterate_succ_apply' shortcutStep, show (i-1).succ = i by omega, entry, zm1]
  have other : shortcutStep^[i-1] d ≠ 2*P - 1 := by
    intro hit
    exact first (i-1) (by omega) (Or.inr ⟨m, by omega, by rw [hit, zm]⟩)
  rw [even_entry hP step other, zm1]

/-- Relative lag on the second segment: allowance `Δ` over the buyer clock `h+5+j` forces
    `3j ≤ 5Δ+19`, uniformly in the tower length `N`. -/
theorem bounded_lag_Z {h w N B d i j Δ : ℕ} (hw : 0 < w) (hB : 27*B+2 = 16*(2^h*w)) (hd : 0 < d)
    (hdB : d+1 ≤ 9*B) (hN : 2^N ∣ 3^(h+2)*w+1) (hj : 1 ≤ j) (hjN : j < N)
    (entry : shortcutStep^[i] d = Z (3^(h+2)*w) j)
    (first : ∀ p < i, ¬ OnRise h w N (shortcutStep^[p] d)) (allow : i ≤ h+5+j+Δ) :
    3*j ≤ 5*Δ+19 := by
  have := lag_Z hw hB hd hdB hN hj hjN entry first
  omega

/-- Both faces of an eligible strict-price comparison satisfy `d+1 ≤ 9B`. -/
theorem face_bound {V : ℕ → ℕ} {B c : ℕ} (above : c ≤ V c) (cheap : V c < B) :
    c + 1 ≤ 9*B ∧ (9*c - 1) + 1 ≤ 9*B := by omega

/-- A cash-labelled point `196609 d ≤ B` satisfies `d+1 ≤ 9B`. -/
theorem cash_bound {B d : ℕ} (hd : 0 < d) (cash : 196609*d ≤ B) : d + 1 ≤ 9*B := by omega

/-! ## The segments are the actual forward iterates of `U = 9B-1` -/

theorem rise_Y_zero {h w B : ℕ} (hw : 0 < w) (hB : 27*B+2 = 16*(2^h*w)) :
    shortcutStep^[2] (9*B-1) = Y h w 0 := by
  have f4 : 4*(2^h*w) = 2^(h+2)*w := by rw [pow_add]; ring
  have Bpos : 0 < B := by have : 0 < 2^h*w := by positivity
                          omega
  have odd : (9*B-1) % 2 = 1 := by omega
  have s1 : shortcutStep (9*B-1) = 8*(2^h*w) - 2 := by rw [step_odd odd]; omega
  have even : (8*(2^h*w) - 2) % 2 = 0 := by omega
  show shortcutStep (shortcutStep (9*B-1)) = _
  rw [s1, step_even even]
  unfold Y; simp only [pow_zero, one_mul, Nat.sub_zero]
  have : 0 < 2^h*w := by positivity
  omega

theorem Y_step {h w m : ℕ} (hw : 0 < w) (hm : m + 1 ≤ h + 2) :
    shortcutStep (Y h w m) = Y h w (m+1) := by
  obtain ⟨P, hP, ym, ym1⟩ := Y_pair (h := h) hw hm
  rw [ym, ym1, step_odd (by omega)]; omega

theorem rise_Y {h w B : ℕ} (hw : 0 < w) (hB : 27*B+2 = 16*(2^h*w)) :
    ∀ j ≤ h+2, shortcutStep^[2+j] (9*B-1) = Y h w j
  | 0, _ => rise_Y_zero hw hB
  | j+1, hj => by
    rw [show 2+(j+1) = (2+j)+1 by ring, iterate_succ_apply', rise_Y hw hB j (by omega),
      Y_step hw hj]

theorem Z_step {q N m : ℕ} (hN : 2^N ∣ q+1) (hm : m + 1 < N) :
    shortcutStep (Z q m) = Z q (m+1) := by
  obtain ⟨P, hP, zm, zm1⟩ := Z_pair hN hm
  rw [zm, zm1, step_odd (by omega)]; omega

theorem rise_Z {h w N B : ℕ} (hw : w % 2 = 1) (hB : 27*B+2 = 16*(2^h*w))
    (hN : 2^N ∣ 3^(h+2)*w+1) : ∀ j < N, shortcutStep^[h+5+j] (9*B-1) = Z (3^(h+2)*w) j
  | 0, hj => by
    have wpos : 0 < w := by omega
    have top := rise_Y wpos hB (h+2) le_rfl
    rw [show h+5+0 = (2+(h+2))+1 by ring, iterate_succ_apply', top]
    have qodd : (3^(h+2)*w) % 2 = 1 := by
      rw [Nat.mul_mod, Nat.pow_mod]; norm_num [hw]
    have yv : Y h w (h+2) = 3^(h+2)*w - 1 := by unfold Y; simp
    rw [yv, step_even (by omega)]
    unfold Z; simp only [pow_zero, one_mul, zero_add, pow_one]
    omega
  | j+1, hj => by
    rw [show h+5+(j+1) = (h+5+j)+1 by ring, iterate_succ_apply', rise_Z hw hB hN j (by omega),
      Z_step hN hj]

#print axioms lag_Y
#print axioms lag_Z
#print axioms bounded_lag_Z
#print axioms rise_Y
#print axioms rise_Z
end CollatzConjecture.SparseUpperRiseLag
