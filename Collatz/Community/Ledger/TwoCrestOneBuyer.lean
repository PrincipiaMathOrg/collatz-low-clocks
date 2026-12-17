import Collatz.Community.Ledger.TwoCrestSourceWindow

/-! # Two-crest source window, part 2: the odd-count law and one buyer per parity word

Same family as `TwoCrestSourceWindow` (n-483e7b38b7): `h ≥ 23`, `L ≥ 6h+12`, odd `w, r`,
`2^h w = 17 + 243k`, `3^(h+2) w + 1 = 2^(L+1) r`, `B = 10 + 144k`, `n₁ = 4B − 1`,
`C = 3^L r − 1`, `u = h + L`, `H = Nat.size n₁`. `odds x j` counts the odd steps among the
first `j` shortcut steps from `x`.

* `odd_count_bound`: if `n₁` survives and the forward path from the crest `C` reaches
  `y < n₁` after `j` steps with `o` odd steps, then `2^H ≤ 1152·3^(u+o)`.
* `r_lt`: if moreover `y ≤ B`, then `r < 2^j·3^(h+7)`.
* `one_buyer`: at fixed `h, L`, one parity word (any length `j`) taking `C` to some `y ≤ B`
  serves at most one buyer with surviving `n₁`: the words agree mod `2^j`, the chart fixes
  `r` mod `3^(h+7)`, and `r_lt` puts both inputs below the CRT period.
* `odd_count_bound_S`, `one_S_buyer`: the same for genuine `S` buyers, under the request
  screen hypothesis `Screen` of part 1. -/

namespace CollatzConjecture.TwoCrestOneBuyer

open Function TwoCrestSourceWindow
open TriplingOneFamilySparseRequests (drops)

/-- Odd steps among the first `i` shortcut steps from `x`. -/
def odds (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => odds x i + shortcutStep^[i] x % 2

theorem odds_mono (x : ℕ) {i j : ℕ} (hij : i ≤ j) : odds x i ≤ odds x j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => simp only [odds]; omega

theorem step_pos {x : ℕ} (hx : 0 < x) : 0 < shortcutStep x := by
  rcases Nat.even_or_odd' x with ⟨m, rfl | rfl⟩
  · rw [step_double]; omega
  · rw [step_odd (by omega)]; omega

theorem iter_pos {x : ℕ} (hx : 0 < x) : ∀ i, 0 < shortcutStep^[i] x
  | 0 => hx
  | i+1 => by rw [iterate_succ_apply']; exact step_pos (iter_pos hx i)

/-- Upper growth of `x + 1`: `2^i (x_i + 1) ≤ 3^(odds) (x + 1 + 2^i)`. -/
theorem grow_upper (x : ℕ) : ∀ i, 2^i * (shortcutStep^[i] x + 1) ≤ 3^(odds x i) * (x + 1 + 2^i)
  | 0 => by simp only [odds, iterate_zero_apply, pow_zero, one_mul]; omega
  | i+1 => by
    have ih := grow_upper x i
    rw [iterate_succ_apply']
    simp only [odds]
    generalize shortcutStep^[i] x = z at ih ⊢
    generalize odds x i = a at ih ⊢
    have one : 2^i ≤ 3^a * 2^i := Nat.le_mul_of_pos_left _ (by positivity)
    rcases Nat.even_or_odd' z with ⟨m, rfl | rfl⟩
    · rw [step_double, show 2 * m % 2 = 0 by omega, add_zero]
      calc 2^(i+1) * (m+1) = 2^i * (2*m+1) + 2^i := by ring
        _ ≤ 3^a * (x+1+2^i) + 3^a * 2^i := by omega
        _ = 3^a * (x+1+2^(i+1)) := by ring
    · rw [step_odd (by omega), show (2*m+1) % 2 = 1 by omega,
        show (3*(2*m+1)+1)/2 = 3*m+2 by omega]
      calc 2^(i+1) * (3*m+2+1) = 3 * (2^i * (2*m+1+1)) := by ring
        _ ≤ 3 * (3^a * (x+1+2^i)) := by omega
        _ ≤ 3 * (3^a * (x+1+2^i)) + 3 * (3^a * 2^i) := by omega
        _ = 3^(a+1) * (x+1+2^(i+1)) := by ring

/-- Lower growth of `x + 1`: `3^(odds) (x + 1) ≤ 2^i (x_i + 1)`. -/
theorem grow_lower (x : ℕ) : ∀ i, 3^(odds x i) * (x + 1) ≤ 2^i * (shortcutStep^[i] x + 1)
  | 0 => by simp only [odds, iterate_zero_apply, pow_zero, one_mul]; omega
  | i+1 => by
    have ih := grow_lower x i
    rw [iterate_succ_apply']
    simp only [odds]
    generalize shortcutStep^[i] x = z at ih ⊢
    generalize odds x i = a at ih ⊢
    rcases Nat.even_or_odd' z with ⟨m, rfl | rfl⟩
    · rw [step_double, show 2 * m % 2 = 0 by omega, add_zero]
      calc 3^a * (x+1) ≤ 2^i * (2*m+1) := ih
        _ ≤ 2^i * (2*m+1) + 2^i := Nat.le_add_right _ _
        _ = 2^(i+1) * (m+1) := by ring
    · rw [step_odd (by omega), show (2*m+1) % 2 = 1 by omega,
        show (3*(2*m+1)+1)/2 = 3*m+2 by omega]
      calc 3^(a+1) * (x+1) = 3 * (3^a * (x+1)) := by ring
        _ ≤ 3 * (2^i * (2*m+1+1)) := by omega
        _ = 2^(i+1) * (3*m+2+1) := by ring

/-- Inputs sharing a parity word of length `j` agree mod `2^j`. -/
theorem word_congr : ∀ j x y, (∀ i < j, shortcutStep^[i] x % 2 = shortcutStep^[i] y % 2) →
    Nat.ModEq (2^j) x y
  | 0, x, y, _ => by simp [Nat.ModEq, Nat.mod_one]
  | j+1, x, y, hw => by
    have ih := word_congr j (shortcutStep x) (shortcutStep y) (fun i hi => by
      have := hw (i+1) (by omega)
      rwa [iterate_succ_apply, iterate_succ_apply] at this)
    have p0 := hw 0 (by omega)
    simp only [iterate_zero_apply] at p0
    rw [pow_succ']
    rcases Nat.even_or_odd' x with ⟨a, rfl | rfl⟩ <;> rcases Nat.even_or_odd' y with ⟨b, rfl | rfl⟩
    · rw [step_double, step_double] at ih
      exact Nat.ModEq.mul_left' 2 ih
    · omega
    · omega
    · rw [step_odd (by omega), step_odd (by omega), show (3*(2*a+1)+1)/2 = 3*a+2 by omega,
        show (3*(2*b+1)+1)/2 = 3*b+2 by omega] at ih
      have h3 : Nat.ModEq (2^j) (3 * a) (3 * b) := Nat.ModEq.add_right_cancel' 2 ih
      have hab : Nat.ModEq (2^j) a b :=
        Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.pow_left j (by norm_num)) h3
      exact (Nat.ModEq.mul_left' 2 hab).add_right 1

variable {h L w r k : ℕ}

theorem C_succ (F : Family h L w r k) : C L r + 1 = 3^L * r := by
  unfold C; have : 0 < 3^L * r := Nat.mul_pos (by positivity) (r_pos F); omega

theorem C_pos (F : Family h L w r k) : 0 < C L r := by
  have c := C_succ F
  have h3 : 3 ≤ 3^L := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by have := F.hL; omega : 1 ≤ L))
  have : 3^L ≤ 3^L * r := Nat.le_mul_of_pos_right _ (r_pos F)
  omega

theorem n1_succ (k : ℕ) : n1 k + 1 = 4 * B k := by unfold n1 B; omega

/-- `(C + 1)/(n₁ + 1) ≤ (9/2)(3/2)^u`. -/
theorem crest_upper (F : Family h L w r k) :
    2 * 2^(h+L) * (C L r + 1) ≤ 9 * 3^(h+L) * (n1 k + 1) := by
  have key : 2 * 2^(h+L) * (3^L * r) = 2^h * 3^L * (2^(L+1) * r) := by ring
  have low : 2^h * 3^L * (3^(h+2) * w + 1) = 9 * (3^(h+L) * (2^h * w)) + 2^h * 3^L := by ring
  have p : 2^h * 3^L ≤ 3^(h+L) := by
    rw [pow_add]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) h)
  rw [C_succ F, key, ← F.hq, low, F.hf, n1_eq]
  have e1 : 3^(h+L) * (17 + 243*k) = 17 * 3^(h+L) + 243 * (3^(h+L) * k) := by ring
  have e2 : 9 * 3^(h+L) * (39 + 576*k + 1) = 360 * 3^(h+L) + 5184 * (3^(h+L) * k) := by ring
  rw [e1, e2]
  omega

/-- **Odd-count law.** If `n₁` survives and the crest path reaches `y < n₁` after `j` steps,
then `2^H ≤ 1152·3^(u + o)` with `o = odds C j`. -/
theorem odd_count_bound (F : Family h L w r k) (s : Survives (n1 k)) {j : ℕ}
    (low : shortcutStep^[j] (C L r) < n1 k) :
    2^(Nat.size (n1 k)) ≤ 1152 * 3^(h + L + odds (C L r) j) := by
  have s' : drops (n1 k) (Nat.size (n1 k)) (n1 k) = false := s
  obtain ⟨o, ho⟩ : ∃ o, o = odds (C L r) j := ⟨_, rfl⟩
  rw [← ho]
  obtain ⟨H, hH⟩ : ∃ H, H = Nat.size (n1 k) := ⟨_, rfl⟩
  rw [← hH]
  have pu : 2^(h+L) ≤ 3^(h+L) := Nat.pow_le_pow_left (by norm_num) _
  have po : 3^(h+L) ≤ 3^(h+L+o) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have po' : 3^o ≤ 3^(h+L+o) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have Cp := C_pos F
  have n1p : 0 < n1 k := by rw [n1_eq]; omega
  by_cases hp : H ≤ h + L + 7
  · calc 2^H ≤ 2^(h+L+7) := Nat.pow_le_pow_right (by norm_num) hp
      _ = 128 * 2^(h+L) := by ring
      _ ≤ 1152 * 3^(h+L+o) := by omega
  push Not at hp
  obtain ⟨t, ht⟩ : ∃ t, H = (h + L + 7) + t := ⟨H - (h + L + 7), by omega⟩
  have stay : ∀ i ≤ t, n1 k ≤ shortcutStep^[i] (C L r) := by
    intro i hi
    have hs := (drops_false_iff (n1 k) _ _).mp s' (i + (h + L + 7)) (by omega)
    rw [iterate_add_apply, n1_path F] at hs
    have := iter_pos Cp i
    omega
  have jt : t < j := by
    by_contra hj
    push Not at hj
    have := stay j hj
    omega
  have ot : odds (C L r) t ≤ o := ho ▸ odds_mono _ jt.le
  have xt := stay t le_rfl
  have g1 : 2^t * (n1 k + 1) ≤ 3^o * (C L r + 1) + 3^o * 2^t := by
    calc 2^t * (n1 k + 1) ≤ 2^t * (shortcutStep^[t] (C L r) + 1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ 3^(odds (C L r) t) * (C L r + 1 + 2^t) := grow_upper _ t
      _ ≤ 3^o * (C L r + 1 + 2^t) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) ot)
      _ = 3^o * (C L r + 1) + 3^o * 2^t := by ring
  have sz := size_pow_le n1p
  rw [← hH] at sz
  by_cases c1 : n1 k + 1 ≤ 2 * 3^o
  · omega
  push Not at c1
  have c2 : 2 * (3^o * 2^t) < 2^t * (n1 k + 1) := by
    calc 2 * (3^o * 2^t) = 2^t * (2 * 3^o) := by ring
      _ < 2^t * (n1 k + 1) := Nat.mul_lt_mul_of_pos_left c1 (by positivity)
  have g2 : 2^t * (n1 k + 1) < 2 * (3^o * (C L r + 1)) := by omega
  have g6 : (2^t * 2^(h+L)) * (n1 k + 1) < (9 * 3^(h+L+o)) * (n1 k + 1) := by
    calc (2^t * 2^(h+L)) * (n1 k + 1) = 2^(h+L) * (2^t * (n1 k + 1)) := by ring
      _ < 2^(h+L) * (2 * (3^o * (C L r + 1))) := Nat.mul_lt_mul_of_pos_left g2 (by positivity)
      _ = 3^o * (2 * 2^(h+L) * (C L r + 1)) := by ring
      _ ≤ 3^o * (9 * 3^(h+L) * (n1 k + 1)) := Nat.mul_le_mul_left _ (crest_upper F)
      _ = (9 * 3^(h+L+o)) * (n1 k + 1) := by rw [pow_add (3:ℕ) (h+L) o]; ring
  have g7 := Nat.lt_of_mul_lt_mul_right g6
  calc 2^H = 128 * (2^t * 2^(h+L)) := by rw [ht]; ring
    _ ≤ 128 * (9 * 3^(h+L+o)) := by omega
    _ = 1152 * 3^(h+L+o) := by ring

/-- A buyer whose crest path ends at `y ≤ B` after `j` steps has `r < 2^j·3^(h+7)`. -/
theorem r_lt (F : Family h L w r k) (s : Survives (n1 k)) {j : ℕ}
    (low : shortcutStep^[j] (C L r) ≤ B k) : r < 2^j * 3^(h+7) := by
  have nb : B k < n1 k := by unfold n1 B; omega
  have ob := odd_count_bound F s (j := j) (by omega)
  obtain ⟨o, ho⟩ : ∃ o, o = odds (C L r) j := ⟨_, rfl⟩
  rw [← ho] at ob
  have ns := Nat.lt_size_self (n1 k)
  have B4 : 4 * B k ≤ 1152 * 3^(h+L+o) := by have := n1_succ k; omega
  have gl := grow_lower (C L r) j
  rw [← ho, C_succ F] at gl
  have g1 : 3^o * (3^L * r) ≤ 2^j * B k + 2^j := by
    calc 3^o * (3^L * r) ≤ 2^j * (shortcutStep^[j] (C L r) + 1) := gl
      _ ≤ 2^j * (B k + 1) := Nat.mul_le_mul_left _ (by omega)
      _ = 2^j * B k + 2^j := by ring
  by_contra hr
  push Not at hr
  have g2 : 3^o * (3^L * (2^j * 3^(h+7))) ≤ 3^o * (3^L * r) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hr)
  have e1 : 3^o * (3^L * (2^j * 3^(h+7))) = 2187 * (2^j * 3^(h+L+o)) := by ring
  have e3 : 4 * (2^j * B k) ≤ 1152 * (2^j * 3^(h+L+o)) := by
    calc 4 * (2^j * B k) = 2^j * (4 * B k) := by ring
      _ ≤ 2^j * (1152 * 3^(h+L+o)) := Nat.mul_le_mul_left _ B4
      _ = 1152 * (2^j * 3^(h+L+o)) := by ring
  have e5 : 2^j ≤ 2^j * 3^(h+L+o) := Nat.le_mul_of_pos_right _ (by positivity)
  have e6 : 0 < 2^j := by positivity
  omega

/-- The chart: `2^(u+1) r = 17·3^(h+2) + 2^h + 3^(h+7) k`. -/
theorem chart_eq (F : Family h L w r k) :
    2^(h+L+1) * r = (17 * 3^(h+2) + 2^h) + 3^(h+7) * k := by
  calc 2^(h+L+1) * r = 2^h * (2^(L+1) * r) := by ring
    _ = 2^h * (3^(h+2) * w + 1) := by rw [F.hq]
    _ = 3^(h+2) * (2^h * w) + 2^h := by ring
    _ = 3^(h+2) * (17 + 243 * k) + 2^h := by rw [F.hf]
    _ = _ := by ring

/-- **One buyer per word.** At fixed `h, L`, a parity word of any length `j` that takes the
crest of two buyers with surviving `n₁` to values `≤ B` forces the two buyers to coincide. -/
theorem one_buyer {w₁ r₁ k₁ w₂ r₂ k₂ : ℕ} (F₁ : Family h L w₁ r₁ k₁) (F₂ : Family h L w₂ r₂ k₂)
    (s₁ : Survives (n1 k₁)) (s₂ : Survives (n1 k₂)) {j : ℕ}
    (word : ∀ i < j, shortcutStep^[i] (C L r₁) % 2 = shortcutStep^[i] (C L r₂) % 2)
    (low₁ : shortcutStep^[j] (C L r₁) ≤ B k₁) (low₂ : shortcutStep^[j] (C L r₂) ≤ B k₂) :
    r₁ = r₂ ∧ w₁ = w₂ ∧ k₁ = k₂ := by
  have m2 : Nat.ModEq (2^j) (C L r₁ + 1) (C L r₂ + 1) := (word_congr j _ _ word).add_right 1
  rw [C_succ F₁, C_succ F₂] at m2
  have m2' : Nat.ModEq (2^j) r₁ r₂ :=
    Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.pow j L (by norm_num)) m2
  have m3 : Nat.ModEq (3^(h+7)) (2^(h+L+1) * r₁) (2^(h+L+1) * r₂) := by
    unfold Nat.ModEq
    rw [chart_eq F₁, chart_eq F₂, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left]
  have m3' : Nat.ModEq (3^(h+7)) r₁ r₂ :=
    Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.pow _ _ (by norm_num)) m3
  have m : Nat.ModEq (2^j * 3^(h+7)) r₁ r₂ :=
    (Nat.modEq_and_modEq_iff_modEq_mul (Nat.Coprime.pow _ _ (by norm_num))).mp ⟨m2', m3'⟩
  have e : r₁ = r₂ := by
    have a := r_lt F₁ s₁ low₁
    have b := r_lt F₂ s₂ low₂
    unfold Nat.ModEq at m
    rwa [Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt b] at m
  subst e
  have hw : w₁ = w₂ := by
    have := F₁.hq.trans F₂.hq.symm
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3^(h+2)) (by omega)
  subst hw
  exact ⟨rfl, rfl, by have := F₁.hf.symm.trans F₂.hf; omega⟩

/-- The odd-count law for a genuine `S` buyer, under the request screen. -/
theorem odd_count_bound_S (F : Family h L w r k) (screen : Screen h w k)
    (hS : OneFamilySparseS.S (B k)) {j : ℕ} (low : shortcutStep^[j] (C L r) < n1 k) :
    2^(Nat.size (n1 k)) ≤ 1152 * 3^(h + L + odds (C L r) j) :=
  odd_count_bound F ((S_iff_n1 F screen).mp hS) low

/-- One `S` buyer per word, under the request screen. -/
theorem one_S_buyer {w₁ r₁ k₁ w₂ r₂ k₂ : ℕ} (F₁ : Family h L w₁ r₁ k₁) (F₂ : Family h L w₂ r₂ k₂)
    (sc₁ : Screen h w₁ k₁) (sc₂ : Screen h w₂ k₂)
    (S₁ : OneFamilySparseS.S (B k₁)) (S₂ : OneFamilySparseS.S (B k₂)) {j : ℕ}
    (word : ∀ i < j, shortcutStep^[i] (C L r₁) % 2 = shortcutStep^[i] (C L r₂) % 2)
    (low₁ : shortcutStep^[j] (C L r₁) ≤ B k₁) (low₂ : shortcutStep^[j] (C L r₂) ≤ B k₂) :
    r₁ = r₂ ∧ w₁ = w₂ ∧ k₁ = k₂ :=
  one_buyer F₁ F₂ ((S_iff_n1 F₁ sc₁).mp S₁) ((S_iff_n1 F₂ sc₂).mp S₂) word low₁ low₂

end CollatzConjecture.TwoCrestOneBuyer
