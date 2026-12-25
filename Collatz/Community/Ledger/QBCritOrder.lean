import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Logic.Function.Iterate

/-!
# Q(B) crit: bad–good–bad order is optimal (n-a62300bfb4)

Over `ℚ` with `0 < γ < 4`: `phi z = z/3` for `z ≥ 0` and `z` otherwise, `psiG y = phi (2y - γ)`,
`psiB y = phi (2y + 2)`, and `val b s` applies the letters of `s` (true = bad) in order from `b`.

* `delta_antitone`: `y ↦ psiG (psiB^[m] y) - psiB^[m] (psiG y)` is antitone, for every `m`.
* `theoremA`: some `B^a G^h B^(r-a)` (with the same letter counts) is no worse than any word.
* `theoremB`: for `b ≥ 2` it can be taken with the last-applied bad block empty or the good run
  ending at or below `-2`.

Proof: chord monotonicity of `phi = min(z, z/3)` in cross-multiplied form, closed under
composition of strictly increasing maps, replaces the a.e.-slope argument of the paper.
-/

namespace CollatzConjecture.QBCritOrder

def phi (z : ℚ) : ℚ := if 0 ≤ z then z / 3 else z

/-- Cross-multiplied chord monotonicity. -/
def CA (f : ℚ → ℚ) : Prop :=
  ∀ u1 u2 v1 v2 : ℚ, v1 ≤ u1 → v2 ≤ u2 → u1 ≤ u2 → v1 ≤ v2 →
    (f u2 - f u1) * (v2 - v1) ≤ (f v2 - f v1) * (u2 - u1)

theorem phi_strictMono : StrictMono phi := by
  intro x y h; unfold phi; split_ifs <;> linarith

theorem phi_CA : CA phi := by
  intro u1 u2 v1 v2 h1 h2 hu hv
  unfold phi
  split_ifs <;> nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2),
    mul_nonneg (sub_nonneg.2 hu) (sub_nonneg.2 hv), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hv),
    mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hu), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hu),
    mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hv)]

theorem phi_lower (u1 u2 : ℚ) (h : u1 ≤ u2) : (u2 - u1) / 3 ≤ phi u2 - phi u1 := by
  unfold phi; split_ifs <;> linarith

theorem CA_comp {f g : ℚ → ℚ} (hf : CA f) (hg : CA g) (mf : StrictMono f) (mg : Monotone g) :
    CA (g ∘ f) := by
  intro u1 u2 v1 v2 h1 h2 hu hv
  simp only [Function.comp]
  rcases hv.lt_or_eq with hv' | hv'
  · have hb : 0 < f v2 - f v1 := sub_pos.2 (mf hv')
    have hA := hf u1 u2 v1 v2 h1 h2 hu hv
    have hG := hg (f u1) (f u2) (f v1) (f v2) (mf.monotone h1) (mf.monotone h2)
      (mf.monotone hu) (mf.monotone hv)
    have hQ : 0 ≤ g (f v2) - g (f v1) := sub_nonneg.2 (mg (mf.monotone hv))
    have hd : 0 ≤ v2 - v1 := sub_nonneg.2 hv
    have e1 := mul_le_mul_of_nonneg_right hG hd
    have e2 := mul_le_mul_of_nonneg_left hA hQ
    have key : ((g (f u2) - g (f u1)) * (v2 - v1)) * (f v2 - f v1) ≤
        ((g (f v2) - g (f v1)) * (u2 - u1)) * (f v2 - f v1) := by nlinarith
    exact le_of_mul_le_mul_right key hb
  · subst hv'; simp

theorem CA_affine {f : ℚ → ℚ} (hf : CA f) (c : ℚ) : CA (fun y => f (2 * y + c)) := by
  intro u1 u2 v1 v2 h1 h2 hu hv
  have := hf (2*u1+c) (2*u2+c) (2*v1+c) (2*v2+c) (by linarith) (by linarith) (by linarith) (by linarith)
  nlinarith

theorem CA_id : CA id := by intro u1 u2 v1 v2 _ _ _ _; simp only [id]; nlinarith

theorem CA_iterate {f : ℚ → ℚ} (hf : CA f) (mf : StrictMono f) : ∀ m, CA (f^[m])
  | 0 => by simpa using CA_id
  | m + 1 => by
      rw [Function.iterate_succ]
      exact CA_comp hf (CA_iterate hf mf m) mf (mf.iterate m).monotone


/-! ### The two greedy maps -/

variable (γ : ℚ)

def psiG (y : ℚ) : ℚ := phi (2 * y - γ)
def psiB (y : ℚ) : ℚ := phi (2 * y + 2)

/-- `δ_m(y)`: bad block first minus good step first. -/
def delta (m : ℕ) (y : ℚ) : ℚ := psiG γ (psiB^[m] y) - psiB^[m] (psiG γ y)

theorem psiG_strictMono : StrictMono (psiG γ) := by
  intro x y h; exact phi_strictMono (by linarith)

theorem psiB_strictMono : StrictMono psiB := by
  intro x y h; exact phi_strictMono (by linarith)

theorem psiG_CA : CA (psiG γ) := by
  have := CA_affine phi_CA (-γ)
  intro u1 u2 v1 v2 h1 h2 hu hv
  have h := this u1 u2 v1 v2 h1 h2 hu hv
  simpa [psiG, sub_eq_add_neg] using h

theorem psiB_CA : CA psiB := CA_affine phi_CA 2

theorem psiG_lt (hγ : 0 < γ) (y : ℚ) : psiG γ y < y := by
  unfold psiG phi; split_ifs <;> linarith

theorem psiG_lower (y1 y2 : ℚ) (h : y1 ≤ y2) : 2 / 3 * (y2 - y1) ≤ psiG γ y2 - psiG γ y1 := by
  have := phi_lower (2 * y1 - γ) (2 * y2 - γ) (by linarith)
  unfold psiG; linarith

theorem psiG_high (y : ℚ) (h : γ / 2 ≤ y) : psiG γ y = (2 * y - γ) / 3 := by
  unfold psiG phi; rw [if_pos (by linarith)]

theorem psiG_low (y : ℚ) (h : y < γ / 2) : psiG γ y = 2 * y - γ := by
  unfold psiG phi; rw [if_neg (by linarith)]

theorem psiB_mid (y : ℚ) (h1 : -2 ≤ y) (h2 : y ≤ 2) : y ≤ psiB y ∧ -2 ≤ psiB y ∧ psiB y ≤ 2 := by
  unfold psiB phi; split_ifs <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem psiB_iter_mid (y : ℚ) (h1 : -2 ≤ y) (h2 : y ≤ 2) :
    ∀ m, y ≤ psiB^[m] y ∧ -2 ≤ psiB^[m] y ∧ psiB^[m] y ≤ 2
  | 0 => by simp; exact ⟨h1, h2⟩
  | m + 1 => by
      obtain ⟨a, b, c⟩ := psiB_iter_mid y h1 h2 m
      obtain ⟨d, e, f⟩ := psiB_mid _ b c
      rw [Function.iterate_succ_apply']
      exact ⟨le_trans a d, e, f⟩

theorem psiB_iter_high (y : ℚ) (h : 2 ≤ y) :
    ∀ m, psiB^[m] y = 2 + (2 / 3 : ℚ) ^ m * (y - 2)
  | 0 => by simp
  | m + 1 => by
      rw [Function.iterate_succ_apply', psiB_iter_high y h m]
      have : 0 ≤ (2 / 3 : ℚ) ^ m * (y - 2) := mul_nonneg (by positivity) (by linarith)
      unfold psiB phi; rw [if_pos (by linarith)]; ring

theorem psiB_iter_ge2 (y : ℚ) (h : 2 ≤ y) (m : ℕ) : 2 ≤ psiB^[m] y := by
  rw [psiB_iter_high y h m]
  have : 0 ≤ (2 / 3 : ℚ) ^ m * (y - 2) := mul_nonneg (by positivity) (by linarith)
  linarith

theorem psiB_iter_le (y : ℚ) (h : 2 ≤ y) (m : ℕ) : psiB^[m] y ≤ y := by
  rw [psiB_iter_high y h m]
  have : (2 / 3 : ℚ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith

theorem psiB_iter_low (y : ℚ) (h : y ≤ -2) :
    ∀ m, psiB^[m] y = 2 ^ m * (y + 2) - 2
  | 0 => by simp
  | m + 1 => by
      rw [Function.iterate_succ_apply', psiB_iter_low y h m]
      have : 2 ^ m * (y + 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      unfold psiB phi; rw [if_neg (by linarith)]; ring

theorem psiG_iter_le (hγ : 0 < γ) (z : ℚ) : ∀ n, (psiG γ)^[n] z ≤ z
  | 0 => le_refl _
  | n + 1 => by
      rw [Function.iterate_succ_apply']
      exact le_trans (le_of_lt (psiG_lt γ hγ _)) (psiG_iter_le hγ z n)

/-- Piece lemma: the chord argument. -/
theorem delta_piece (hγ : 0 < γ) (m : ℕ) (y1 y2 : ℚ) (hy : y1 ≤ y2)
    (hc : (y1 ≤ psiB^[m] y1 ∧ y2 ≤ psiB^[m] y2) ∨ γ / 2 ≤ psiB^[m] y1) :
    delta γ m y2 ≤ delta γ m y1 := by
  unfold delta
  have mB := (psiB_strictMono.iterate m).monotone
  have mG := (psiG_strictMono γ).monotone
  have hBm := CA_iterate psiB_CA psiB_strictMono m
  have g1 := le_of_lt (psiG_lt γ hγ y1)
  have g2 := le_of_lt (psiG_lt γ hγ y2)
  have kB := hBm y1 y2 (psiG γ y1) (psiG γ y2) g1 g2 hy (mG hy)
  have hA : psiB^[m] y1 ≤ psiB^[m] y2 := mB hy
  rcases hy.lt_or_eq with hlt | heq
  · have hD : 0 < y2 - y1 := sub_pos.2 hlt
    rcases hc with ⟨c1, c2⟩ | c
    · have kG := psiG_CA γ (psiB^[m] y1) (psiB^[m] y2) y1 y2 c1 c2 hA hy
      have : (psiG γ (psiB^[m] y2) - psiG γ (psiB^[m] y1)) * (y2 - y1) ≤
          (psiB^[m] (psiG γ y2) - psiB^[m] (psiG γ y1)) * (y2 - y1) := by nlinarith
      have := le_of_mul_le_mul_right this hD
      linarith
    · rw [psiG_high γ _ c, psiG_high γ _ (le_trans c hA)]
      have gl := psiG_lower γ y1 y2 hy
      have ha : 0 ≤ psiB^[m] y2 - psiB^[m] y1 := sub_nonneg.2 hA
      have : (2 / 3 * (psiB^[m] y2 - psiB^[m] y1)) * (y2 - y1) ≤
          (psiB^[m] (psiG γ y2) - psiB^[m] (psiG γ y1)) * (y2 - y1) := by nlinarith
      have := le_of_mul_le_mul_right this hD
      linarith
  · subst heq; exact le_refl _

theorem delta_low (hγ : 0 < γ) (m : ℕ) (y1 y2 : ℚ) (h1 : y1 ≤ -2) (h2 : y2 ≤ -2) :
    delta γ m y2 = delta γ m y1 := by
  have key : ∀ y, y ≤ -2 → delta γ m y = 2 ^ m * 2 - 2 - γ + 2 ^ m * γ := by
    intro y hy
    unfold delta
    have hp : (0 : ℚ) < 2 ^ m := by positivity
    have gy : psiG γ y = 2 * y - γ := psiG_low γ y (by linarith)
    rw [psiB_iter_low y hy, gy, psiB_iter_low (2 * y - γ) (by linarith),
      psiG_low γ _ (by nlinarith)]
    ring
  rw [key y1 h1, key y2 h2]

/-- **Lemma (1).** For `0 < γ < 4`, `δ_m` is antitone. -/
theorem delta_antitone (hγ : 0 < γ) (hγ4 : γ < 4) (m : ℕ) : Antitone (delta γ m) := by
  have S1 : ∀ y1 y2, y1 ≤ y2 → y2 ≤ -2 → delta γ m y2 ≤ delta γ m y1 :=
    fun y1 y2 hy h2 => le_of_eq (delta_low γ hγ m y1 y2 (by linarith) h2)
  have S2 : ∀ y1 y2, y1 ≤ y2 → -2 ≤ y1 → y2 ≤ 2 → delta γ m y2 ≤ delta γ m y1 := by
    intro y1 y2 hy h1 h2
    exact delta_piece γ hγ m y1 y2 hy (Or.inl ⟨(psiB_iter_mid y1 h1 (by linarith) m).1,
      (psiB_iter_mid y2 (by linarith) h2 m).1⟩)
  have S3 : ∀ y1 y2, y1 ≤ y2 → 2 ≤ y1 → delta γ m y2 ≤ delta γ m y1 := by
    intro y1 y2 hy h1
    exact delta_piece γ hγ m y1 y2 hy (Or.inr (by linarith [psiB_iter_ge2 y1 h1 m]))
  intro y1 y2 hy
  by_cases a1 : y2 ≤ -2
  · exact S1 y1 y2 hy a1
  by_cases a2 : 2 ≤ y1
  · exact S3 y1 y2 hy a2
  push_neg at a1 a2
  by_cases b1 : y1 ≤ -2
  · by_cases b2 : y2 ≤ 2
    · exact le_trans (S2 (-2) y2 (by linarith) le_rfl b2) (S1 y1 (-2) b1 le_rfl)
    · push_neg at b2
      exact le_trans (S3 2 y2 (by linarith) le_rfl)
        (le_trans (S2 (-2) 2 (by norm_num) le_rfl le_rfl) (S1 y1 (-2) b1 le_rfl))
  · push_neg at b1
    by_cases b2 : y2 ≤ 2
    · exact S2 y1 y2 hy (by linarith) b2
    · push_neg at b2
      exact le_trans (S3 2 y2 (by linarith) le_rfl) (S2 y1 2 (by linarith) (by linarith) le_rfl)


/-! ### Words -/

/-- Apply the letters of `s` in order from `b` (`true` = bad step `psiB`, `false` = good `psiG`). -/
def val (b : ℚ) (s : List Bool) : ℚ :=
  s.foldl (fun y t => if t then psiB y else psiG γ y) b

theorem val_nil (b : ℚ) : val γ b [] = b := rfl

theorem val_cons (b : ℚ) (t : Bool) (s : List Bool) :
    val γ b (t :: s) = val γ (if t then psiB b else psiG γ b) s := rfl

theorem val_append (b : ℚ) (s u : List Bool) : val γ b (s ++ u) = val γ (val γ b s) u := by
  unfold val; rw [List.foldl_append]

theorem val_rep_true (b : ℚ) : ∀ n, val γ b (List.replicate n true) = psiB^[n] b
  | 0 => rfl
  | n + 1 => by
      rw [List.replicate_succ, val_cons, if_pos rfl, val_rep_true _ n,
        Function.iterate_succ_apply]

theorem val_rep_false (b : ℚ) : ∀ n, val γ b (List.replicate n false) = (psiG γ)^[n] b
  | 0 => rfl
  | n + 1 => by
      rw [List.replicate_succ, val_cons, if_neg (by decide), val_rep_false _ n,
        Function.iterate_succ_apply]

theorem val_word (b : ℚ) (a h c : ℕ) :
    val γ b (List.replicate a true ++ List.replicate h false ++ List.replicate c true) =
      psiB^[c] ((psiG γ)^[h] (psiB^[a] b)) := by
  rw [val_append, val_append, val_rep_true, val_rep_false, val_rep_true]

theorem val_mono (s : List Bool) : Monotone (fun b => val γ b s) := by
  induction s with
  | nil => intro x y h; exact h
  | cons t s ih =>
      intro x y h
      simp only [val_cons]
      apply ih
      cases t
      · exact (psiG_strictMono γ).monotone h
      · exact psiB_strictMono.monotone h

/-- Moving a bad block right through a good run (when `δ_a ≥ 0` at the start). -/
theorem move_right (hγ : 0 < γ) (hγ4 : γ < 4) (a : ℕ) :
    ∀ h z, 0 ≤ delta γ a z → psiB^[a] ((psiG γ)^[h] z) ≤ (psiG γ)^[h] (psiB^[a] z)
  | 0, z, _ => le_refl _
  | h + 1, z, hz => by
      have hz' : 0 ≤ delta γ a (psiG γ z) :=
        le_trans hz (delta_antitone γ hγ hγ4 a (le_of_lt (psiG_lt γ hγ z)))
      have ih := move_right hγ hγ4 a h (psiG γ z) hz'
      have step : psiB^[a] (psiG γ z) ≤ psiG γ (psiB^[a] z) := by
        unfold delta at hz; linarith
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      exact le_trans ih (((psiG_strictMono γ).iterate h).monotone step)

/-- **Theorem A** (count form). -/
theorem exists_three_block (hγ : 0 < γ) (hγ4 : γ < 4) :
    ∀ (s : List Bool) (b : ℚ), ∃ a c, a + c = s.count true ∧
      val γ b (List.replicate a true ++ List.replicate (s.count false) false ++
        List.replicate c true) ≤ val γ b s
  | [], b => ⟨0, 0, by simp, by simp [val]⟩
  | true :: s, b => by
      obtain ⟨a, c, hac, hv⟩ := exists_three_block hγ hγ4 s (psiB b)
      refine ⟨a + 1, c, by simp [List.count_cons]; omega, ?_⟩
      rw [val_cons, if_pos rfl]
      rw [val_word] at hv ⊢
      have e : List.count false (true :: s) = List.count false s := by simp [List.count_cons]
      rw [e, Function.iterate_succ_apply]
      exact hv
  | false :: s, b => by
      obtain ⟨a, c, hac, hv⟩ := exists_three_block hγ hγ4 s (psiG γ b)
      have e1 : List.count true (false :: s) = List.count true s := by simp [List.count_cons]
      have e2 : List.count false (false :: s) = List.count false s + 1 := by
        simp [List.count_cons]
      rw [val_cons, if_neg (by decide)]
      rw [val_word] at hv
      set h := List.count false s
      have mc := (psiB_strictMono.iterate c).monotone
      have mh := ((psiG_strictMono γ).iterate h).monotone
      rcases le_total (delta γ a b) 0 with hd | hd
      · refine ⟨a, c, by rw [e1]; exact hac, ?_⟩
        rw [val_word, e2]
        refine le_trans ?_ hv
        apply mc
        rw [Function.iterate_succ_apply']
        rw [← Function.iterate_succ_apply' (psiG γ) h, Function.iterate_succ_apply]
        apply mh
        unfold delta at hd; linarith
      · refine ⟨0, a + c, by rw [e1]; omega, ?_⟩
        rw [val_word, e2]
        refine le_trans ?_ hv
        have hd' : 0 ≤ delta γ a (psiG γ b) :=
          le_trans hd (delta_antitone γ hγ hγ4 a (le_of_lt (psiG_lt γ hγ b)))
        have mr := move_right γ hγ hγ4 a h (psiG γ b) hd'
        rw [Function.iterate_zero_apply, Function.iterate_succ_apply, Nat.add_comm a c,
          Function.iterate_add_apply]
        exact mc mr

/-- **Theorem A.** For `0 < γ < 4` and every start `b`, some word `B^a G^h B^(r-a)` does
at least as well as `s`, where `r`, `h` count the bad and good letters of `s`. -/
theorem theoremA (hγ : 0 < γ) (hγ4 : γ < 4) (s : List Bool) (b : ℚ) :
    ∃ a ≤ s.count true,
      val γ b (List.replicate a true ++ List.replicate (s.count false) false ++
        List.replicate (s.count true - a) true) ≤ val γ b s := by
  obtain ⟨a, c, hac, hv⟩ := exists_three_block γ hγ hγ4 s b
  refine ⟨a, by omega, ?_⟩
  have : s.count true - a = c := by omega
  rw [this]; exact hv


theorem swap_high (hγ : 0 < γ) (hγ4 : γ < 4) (c : ℕ) (z : ℚ) (hz : 2 ≤ z) (hgz : 2 ≤ psiG γ z) :
    psiG γ (psiB^[c] z) ≤ psiB^[c] (psiG γ z) := by
  have hB := psiB_iter_ge2 z hz c
  rw [psiG_high γ _ (by linarith), psiB_iter_high _ hgz c, psiB_iter_high z hz c]
  rw [psiG_high γ z (by linarith)] at hgz ⊢
  have t1 : (2 / 3 : ℚ) ^ c ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have t0 : (0 : ℚ) ≤ (2 / 3 : ℚ) ^ c := by positivity
  nlinarith

/-- Moving a bad block left through a good run that stays at or above `2`. -/
theorem move_left_high (hγ : 0 < γ) (hγ4 : γ < 4) (c : ℕ) :
    ∀ h z, 2 ≤ (psiG γ)^[h] z → (psiG γ)^[h] (psiB^[c] z) ≤ psiB^[c] ((psiG γ)^[h] z)
  | 0, z, _ => le_refl _
  | h + 1, z, hz => by
      rw [Function.iterate_succ_apply] at hz
      have hgz : 2 ≤ psiG γ z := le_trans hz (psiG_iter_le γ hγ _ h)
      have hz2 : 2 ≤ z := le_trans hgz (le_of_lt (psiG_lt γ hγ z))
      have ih := move_left_high hγ hγ4 c h (psiG γ z) hz
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      exact le_trans (((psiG_strictMono γ).iterate h).monotone (swap_high γ hγ hγ4 c z hz2 hgz)) ih

/-- **Theorem B.** If `2 ≤ b`, the word of Theorem A can be chosen so that the bad block
applied last is empty, or the good run ends at or below `-2` (so the first bad block, applied
from `b`, uses `q = 1` throughout, the good run is `G1^* G0^*` in application order, and the
last bad block uses `q = 0`: the 4-phase word `B0^* G0^* G1^* B1^*` read in forward order). -/
theorem theoremB (hγ : 0 < γ) (hγ4 : γ < 4) (s : List Bool) (b : ℚ) (hb : 2 ≤ b) :
    ∃ a ≤ s.count true,
      val γ b (List.replicate a true ++ List.replicate (s.count false) false ++
        List.replicate (s.count true - a) true) ≤ val γ b s ∧
      (s.count true - a = 0 ∨ (psiG γ)^[s.count false] (psiB^[a] b) ≤ -2) := by
  obtain ⟨a, ha, hv⟩ := theoremA γ hγ hγ4 s b
  set r := s.count true
  set h := s.count false
  set c := r - a with hc
  rw [val_word] at hv
  set z := psiB^[a] b with hzdef
  have hz : 2 ≤ z := psiB_iter_ge2 b hb a
  by_cases good : c = 0 ∨ (psiG γ)^[h] z ≤ -2
  · exact ⟨a, ha, by rw [val_word]; exact hv, good⟩
  push_neg at good
  obtain ⟨hc0, hyg⟩ := good
  refine ⟨r, le_refl _, ?_, Or.inl (by omega)⟩
  rw [val_word, Nat.sub_self, Function.iterate_zero_apply]
  have er : r = c + a := by omega
  rw [er, Function.iterate_add_apply]
  refine le_trans ?_ hv
  have mh := ((psiG_strictMono γ).iterate h).monotone
  rcases le_or_gt ((psiG γ)^[h] z) 2 with hy2 | hy2
  · calc (psiG γ)^[h] (psiB^[c] z) ≤ (psiG γ)^[h] z := mh (psiB_iter_le z hz c)
      _ ≤ psiB^[c] ((psiG γ)^[h] z) := (psiB_iter_mid _ (le_of_lt hyg) hy2 c).1
  · exact move_left_high γ hγ hγ4 c h z (le_of_lt hy2)

end CollatzConjecture.QBCritOrder
