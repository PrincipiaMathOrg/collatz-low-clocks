import Collatz.Community.Ledger.ExplicitSurvivalReduction

/-! # Legality converse for run words of the restricted minima map (HV18)

A word `A^a (B^b₁ A^c₁) ⋯ (B^b_k A^c_k)` is `word a r` with `r = [(b₁,c₁),…,(b_k,c_k)]`.
`bcoef r` is the constant term of the affine map of `body r`: a path along `body r`
from `x` to `u` satisfies `2 ^ dcost r * u = 3 ^ tcost r * x + bcoef r`
(forward direction: from `path_append_split`, `path_B_run_eq`, `path_A_run_eq`;
it is not needed in this file).  The converse is proved here for every run list, with no
positivity hypothesis: that single equation already gives an actual `Path`
(`body_family_eq`, `word_family`).  The two-run and three-run statements asked
for by the B12/B13 cards are instances, and the open B12/B13 survival
hypotheses are shown to imply the corresponding residue inequalities.
No survival constant is proved in this file.
-/

set_option maxHeartbeats 1000000

namespace CollatzConjecture.HV18RunCarry

open RestrictedMinima RestrictedMinima.Letter RestrictedMinimaRunBounds
open ExplicitSurvivalReduction

/-- Constant term of the affine map of a run body. -/
def bcoef : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (b, a) :: r => 3 ^ (a + tcost r) * (9 ^ b - 8 ^ b) + 2 ^ (3 * b + a) * bcoef r

/-- A B-run of length `b` from `8^b y - 1` ends at `9^b y - 1`. -/
theorem path_B_run_scaled (b y : ℕ) (hy : 0 < y) :
    Path (List.replicate b B) (8 ^ b * y - 1) (9 ^ b * y - 1) := by
  induction b generalizing y with
  | zero => simpa using Path.nil (y - 1)
  | succ b ih =>
    have hpos : 0 < 8 ^ b * y := Nat.mul_pos (pow_pos (by norm_num) b) hy
    have h1 : 8 ^ (b + 1) * y = 8 * (8 ^ b * y) := by ring
    have h2 : 8 ^ b * (9 * y) = 9 * (8 ^ b * y) := by ring
    have hstep : StepOK B (8 ^ (b + 1) * y - 1) (8 ^ b * (9 * y) - 1) := by
      simp only [StepOK]
      rw [h1, h2]
      omega
    have hrest := ih (9 * y) (by omega)
    have h3 : 9 ^ b * (9 * y) = 9 ^ (b + 1) * y := by ring
    rw [h3] at hrest
    simpa only [List.replicate_succ] using Path.cons hstep hrest

/-- **Legality converse for a run body.** The end point equation alone gives a path. -/
theorem body_family_eq (r : List (ℕ × ℕ)) :
    ∀ x u : ℕ, 2 ^ dcost r * u = 3 ^ tcost r * x + bcoef r → Path (body r) x u := by
  induction r with
  | nil =>
    intro x u h
    have hxu : u = x := by simpa [dcost, tcost, bcoef] using h
    rw [hxu]
    exact Path.nil x
  | cons z r ih =>
    rcases z with ⟨b, c⟩
    intro x u h
    simp only [dcost, tcost, bcoef] at h
    have h89 : (8 : ℕ) ^ b ≤ 9 ^ b := Nat.pow_le_pow_left (by norm_num) b
    have h8 : (2 : ℕ) ^ (3 * b) = 8 ^ b := by rw [pow_mul]; norm_num
    have h9 : (3 : ℕ) ^ (2 * b) = 9 ^ b := by rw [pow_mul]; norm_num
    have e1 : (2 : ℕ) ^ (3 * b + c + dcost r) = 8 ^ b * (2 ^ c * 2 ^ dcost r) := by
      rw [← h8]; ring
    have e2 : (3 : ℕ) ^ (2 * b + c + tcost r) = 9 ^ b * (3 ^ c * 3 ^ tcost r) := by
      rw [← h9]; ring
    have e3 : (3 : ℕ) ^ (c + tcost r) = 3 ^ c * 3 ^ tcost r := pow_add 3 c (tcost r)
    have e4 : (2 : ℕ) ^ (3 * b + c) = 8 ^ b * 2 ^ c := by rw [← h8]; ring
    rw [e1, e2, e3, e4] at h
    obtain ⟨E, hE⟩ : ∃ E, 9 ^ b - 8 ^ b = E := ⟨_, rfl⟩
    rw [hE] at h
    have hQ : 9 ^ b = E + 8 ^ b := by omega
    -- first legality condition: 8^b divides x + 1
    have key1 : 8 ^ b * (2 ^ c * bcoef r) + 3 ^ c * 3 ^ tcost r * 9 ^ b * (x + 1)
        = 8 ^ b * (2 ^ c * 2 ^ dcost r * u + 3 ^ c * 3 ^ tcost r) := by
      rw [hQ] at h ⊢
      linarith [h]
    have hd1 : 8 ^ b ∣ 3 ^ c * 3 ^ tcost r * 9 ^ b * (x + 1) :=
      (Nat.dvd_add_right (dvd_mul_right (8 ^ b) (2 ^ c * bcoef r))).mp ⟨_, key1⟩
    have hcop1 : Nat.Coprime (8 ^ b) (3 ^ c * 3 ^ tcost r * 9 ^ b) := by
      apply Nat.Coprime.mul_right
      · apply Nat.Coprime.mul_right
        · exact Nat.Coprime.pow b c (by decide : Nat.Coprime 8 3)
        · exact Nat.Coprime.pow b (tcost r) (by decide : Nat.Coprime 8 3)
      · exact Nat.Coprime.pow b b (by decide : Nat.Coprime 8 9)
    obtain ⟨y, hy⟩ : 8 ^ b ∣ x + 1 := hcop1.dvd_of_dvd_mul_left hd1
    have hy0 : 0 < y := by
      rcases Nat.eq_zero_or_pos y with h0 | h0
      · rw [h0] at hy; simp at hy
      · exact h0
    -- second legality condition: 2^c divides the value 9^b y - 1 after the B-run
    have key2 : 3 ^ c * 3 ^ tcost r * (9 ^ b * y) + 2 ^ c * bcoef r
        = 2 ^ c * (2 ^ dcost r * u) + 3 ^ c * 3 ^ tcost r := by
      have hP : 0 < 8 ^ b := pow_pos (by norm_num) b
      apply Nat.eq_of_mul_eq_mul_left hP
      rw [hy] at key1
      linarith [key1]
    have hQy : 0 < 9 ^ b * y := Nat.mul_pos (pow_pos (by norm_num) b) hy0
    obtain ⟨v, hv⟩ : ∃ v, 9 ^ b * y = v + 1 := ⟨9 ^ b * y - 1, by omega⟩
    rw [hv] at key2
    have key3 : 2 ^ c * bcoef r + 3 ^ c * 3 ^ tcost r * v = 2 ^ c * (2 ^ dcost r * u) := by
      linarith [key2]
    have hd2 : 2 ^ c ∣ 3 ^ c * 3 ^ tcost r * v :=
      (Nat.dvd_add_right (dvd_mul_right (2 ^ c) (bcoef r))).mp ⟨_, key3⟩
    have hcop2 : Nat.Coprime (2 ^ c) (3 ^ c * 3 ^ tcost r) :=
      Nat.Coprime.mul_right (Nat.Coprime.pow c c (by decide : Nat.Coprime 2 3))
        (Nat.Coprime.pow c (tcost r) (by decide : Nat.Coprime 2 3))
    obtain ⟨z, hz⟩ : 2 ^ c ∣ v := hcop2.dvd_of_dvd_mul_left hd2
    -- the tail satisfies the same equation from 3^c z
    have key4 : 2 ^ dcost r * u = 3 ^ tcost r * (3 ^ c * z) + bcoef r := by
      have hc2 : 0 < 2 ^ c := pow_pos (by norm_num) c
      apply Nat.eq_of_mul_eq_mul_left hc2
      rw [hz] at key3
      linarith [key3]
    have hTail := ih (3 ^ c * z) u key4
    have hx : x = 8 ^ b * y - 1 := by omega
    have hvz : 9 ^ b * y - 1 = 2 ^ c * z := by omega
    have hB := path_B_run_scaled b y hy0
    rw [← hx, hvz] at hB
    have hBA := RestrictedMinimaPotential.path_append hB (path_scaled_A c z)
    have hAll := RestrictedMinimaPotential.path_append hBA hTail
    simpa only [body] using hAll

/-- Divisibility form of `body_family_eq`. -/
theorem body_family (r : List (ℕ × ℕ)) (x : ℕ)
    (h : 2 ^ dcost r ∣ 3 ^ tcost r * x + bcoef r) :
    Path (body r) x ((3 ^ tcost r * x + bcoef r) / 2 ^ dcost r) :=
  body_family_eq r x _ (Nat.mul_div_cancel' h)

/-- **Legality converse for a run word**, equation form. -/
theorem word_family_eq (a : ℕ) (r : List (ℕ × ℕ)) (m u : ℕ)
    (h : 2 ^ dcost r * u = 3 ^ (a + tcost r) * m + bcoef r) :
    Path (word a r) (2 ^ a * m) u := by
  have h' : 2 ^ dcost r * u = 3 ^ tcost r * (3 ^ a * m) + bcoef r := by
    rw [h]; ring
  have hAll := RestrictedMinimaPotential.path_append (path_scaled_A a m)
    (body_family_eq r (3 ^ a * m) u h')
  simpa only [word] using hAll

/-- **Legality converse for a run word**: one divisibility gives an actual path. -/
theorem word_family (a : ℕ) (r : List (ℕ × ℕ)) (m : ℕ)
    (h : 2 ^ dcost r ∣ 3 ^ (a + tcost r) * m + bcoef r) :
    Path (word a r) (2 ^ a * m) ((3 ^ (a + tcost r) * m + bcoef r) / 2 ^ dcost r) :=
  word_family_eq a r m _ (Nat.mul_div_cancel' h)

/-! ### Run count of a valid run word -/

theorem runs_replicate_A_append (n : ℕ) (W : List Letter) :
    runs (List.replicate n A ++ W) = runs W := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ, runs] using ih

theorem runs_replicate_B (b : ℕ) : runs (List.replicate (b + 1) B) = 1 := by
  induction b with
  | zero => simp [runs]
  | succ b ih => simpa [List.replicate_succ, runs] using ih

theorem runs_replicate_B_append_A (b : ℕ) (W : List Letter) :
    runs (List.replicate (b + 1) B ++ A :: W) = 1 + runs W := by
  induction b with
  | zero => simp [runs]
  | succ b ih => simpa [List.replicate_succ, runs] using ih

theorem runs_body (r : List (ℕ × ℕ)) (hv : Valid r) : runs (body r) = r.length := by
  induction r with
  | nil => rfl
  | cons z r ih =>
    rcases z with ⟨b, c⟩
    obtain ⟨hb, hc, hr⟩ := hv
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
    cases c with
    | zero =>
      have hnil : r = [] := by
        by_contra hne
        exact absurd (hc hne) (by omega)
      subst hnil
      simpa [body] using runs_replicate_B b
    | succ c =>
      have h1 : body ((b + 1, c + 1) :: r) =
          List.replicate (b + 1) B ++ A :: (List.replicate c A ++ body r) := by
        simp [body, List.replicate_succ]
      rw [h1, runs_replicate_B_append_A, runs_replicate_A_append, ih hr]
      simp only [List.length_cons]
      omega

theorem runs_word (a : ℕ) (r : List (ℕ × ℕ)) (hv : Valid r) :
    runs (word a r) = r.length := by
  show runs (List.replicate a A ++ body r) = r.length
  rw [runs_replicate_A_append, runs_body r hv]

/-! ### Consequence of a survival hypothesis -/

/-- A survival hypothesis for at most `k` runs with constant `2^c` implies the
residue inequality for every valid run list of length at most `k`.  The
hypothesis is the open statement; nothing is asserted without it. -/
theorem necessary_residue_inequality {k c : ℕ}
    (hS : ∀ (W : List Letter) (w u : ℕ), Path W w u → 0 < w → runs W ≤ k →
      2 ^ (3 * binaryCost W) ≤ 2 ^ c * w ^ 4)
    {a m : ℕ} {r : List (ℕ × ℕ)} (hv : Valid r) (hk : r.length ≤ k) (hm : 0 < m)
    (hd : 2 ^ dcost r ∣ 3 ^ (a + tcost r) * m + bcoef r) :
    2 ^ (3 * dcost r) ≤ 2 ^ (a + c) * m ^ 4 := by
  have hs := hS (word a r) (2 ^ a * m) _ (word_family a r m hd) (by positivity)
    (by rw [runs_word a r hv]; exact hk)
  rw [(word_costs a r).1] at hs
  have hh : 2 ^ (3 * a) * 2 ^ (3 * dcost r) ≤ 2 ^ (3 * a) * (2 ^ (a + c) * m ^ 4) := by
    convert hs using 1 <;> ring
  exact Nat.le_of_mul_le_mul_left hh (by positivity)

/-! ### One, two and three runs in the notation of the B12/B13 cards -/

theorem one_run_coeff (a b e m : ℕ) :
    3 ^ (a + tcost [(b, e)]) * m + bcoef [(b, e)] =
      3 ^ e * (3 ^ (a + 2 * b) * m + (9 ^ b - 8 ^ b)) := by
  simp only [tcost, bcoef]
  ring

theorem one_run_family {a b e m : ℕ}
    (h : 2 ^ (3 * b + e) ∣ 3 ^ (a + 2 * b) * m + (9 ^ b - 8 ^ b)) :
    Path (word a [(b, e)]) (2 ^ a * m)
      (3 ^ e * ((3 ^ (a + 2 * b) * m + (9 ^ b - 8 ^ b)) / 2 ^ (3 * b + e))) := by
  have hq : dcost [(b, e)] = 3 * b + e := by simp only [dcost]; omega
  have hd : 2 ^ dcost [(b, e)] ∣ 3 ^ (a + tcost [(b, e)]) * m + bcoef [(b, e)] := by
    rw [one_run_coeff, hq]; exact Dvd.dvd.mul_left h (3 ^ e)
  have hp := word_family a [(b, e)] m hd
  rw [one_run_coeff, hq, Nat.mul_div_assoc _ h] at hp
  exact hp

theorem two_run_dcost (b c d e : ℕ) :
    dcost [(b, c), (d, e)] = 3 * b + c + 3 * d + e := by
  simp only [dcost]; omega

theorem two_run_coeff (a b c d e m : ℕ) :
    3 ^ (a + tcost [(b, c), (d, e)]) * m + bcoef [(b, c), (d, e)] =
      3 ^ e * (3 ^ (a + 2 * b + c + 2 * d) * m +
        (3 ^ (c + 2 * d) * (9 ^ b - 8 ^ b) + 2 ^ (3 * b + c) * (9 ^ d - 8 ^ d))) := by
  simp only [tcost, bcoef]
  ring

/-- Two-run legality converse (card B12): with `q = 3b+c+3d+e`, `L = 3^(a+2b+c+2d)`,
`C = 3^(c+2d) (9^b-8^b) + 2^(3b+c) (9^d-8^d)`, `2^q ∣ L m + C` gives an actual path. -/
theorem two_run_family {a b c d e m : ℕ}
    (h : 2 ^ (3 * b + c + 3 * d + e) ∣ 3 ^ (a + 2 * b + c + 2 * d) * m +
      (3 ^ (c + 2 * d) * (9 ^ b - 8 ^ b) + 2 ^ (3 * b + c) * (9 ^ d - 8 ^ d))) :
    Path (word a [(b, c), (d, e)]) (2 ^ a * m)
      (3 ^ e * ((3 ^ (a + 2 * b + c + 2 * d) * m +
        (3 ^ (c + 2 * d) * (9 ^ b - 8 ^ b) + 2 ^ (3 * b + c) * (9 ^ d - 8 ^ d))) /
          2 ^ (3 * b + c + 3 * d + e))) := by
  have hd : 2 ^ dcost [(b, c), (d, e)] ∣
      3 ^ (a + tcost [(b, c), (d, e)]) * m + bcoef [(b, c), (d, e)] := by
    rw [two_run_coeff, two_run_dcost]; exact Dvd.dvd.mul_left h (3 ^ e)
  have hp := word_family a [(b, c), (d, e)] m hd
  rw [two_run_coeff, two_run_dcost, Nat.mul_div_assoc _ h] at hp
  exact hp

theorem two_run_valid {b c d e : ℕ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    Valid [(b, c), (d, e)] :=
  ⟨hb, fun _ => hc, hd, fun h => absurd rfl h, trivial⟩

theorem two_run_runs (a : ℕ) {b c d e : ℕ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    runs (word a [(b, c), (d, e)]) = 2 :=
  runs_word a _ (two_run_valid hb hc hd)

theorem two_run_binaryCost (a b c d e : ℕ) :
    binaryCost (word a [(b, c), (d, e)]) = a + (3 * b + c + 3 * d + e) := by
  rw [(word_costs a [(b, c), (d, e)]).1, two_run_dcost]

/-- The B12 hypothesis implies the two-run residue inequality. -/
theorem necessary_two_run_residue_inequality
    (hS : ∀ (W : List Letter) (w u : ℕ), Path W w u → 0 < w → runs W ≤ 2 →
      2 ^ (3 * binaryCost W) ≤ 2 ^ 240 * w ^ 4)
    {a b c d e m : ℕ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hm : 0 < m)
    (h : 2 ^ (3 * b + c + 3 * d + e) ∣ 3 ^ (a + 2 * b + c + 2 * d) * m +
      (3 ^ (c + 2 * d) * (9 ^ b - 8 ^ b) + 2 ^ (3 * b + c) * (9 ^ d - 8 ^ d))) :
    2 ^ (3 * (3 * b + c + 3 * d + e)) ≤ 2 ^ (a + 240) * m ^ 4 := by
  have hdv : 2 ^ dcost [(b, c), (d, e)] ∣
      3 ^ (a + tcost [(b, c), (d, e)]) * m + bcoef [(b, c), (d, e)] := by
    rw [two_run_coeff, two_run_dcost]; exact Dvd.dvd.mul_left h (3 ^ e)
  have hh := necessary_residue_inequality hS (two_run_valid hb hc hd)
    (by simp) hm hdv
  rwa [two_run_dcost] at hh

theorem three_run_dcost (b1 c1 b2 c2 b3 e : ℕ) :
    dcost [(b1, c1), (b2, c2), (b3, e)] = 3 * b1 + c1 + 3 * b2 + c2 + 3 * b3 + e := by
  simp only [dcost]; omega

theorem three_run_coeff (a b1 c1 b2 c2 b3 e m : ℕ) :
    3 ^ (a + tcost [(b1, c1), (b2, c2), (b3, e)]) * m + bcoef [(b1, c1), (b2, c2), (b3, e)] =
      3 ^ e * (3 ^ (a + 2 * b1 + c1 + 2 * b2 + c2 + 2 * b3) * m +
        (3 ^ (c1 + 2 * b2 + c2 + 2 * b3) * (9 ^ b1 - 8 ^ b1) +
          2 ^ (3 * b1 + c1) * 3 ^ (c2 + 2 * b3) * (9 ^ b2 - 8 ^ b2) +
          2 ^ (3 * b1 + c1 + 3 * b2 + c2) * (9 ^ b3 - 8 ^ b3))) := by
  simp only [tcost, bcoef]
  ring

/-- Three-run legality converse (card B13): with `q = 3b₁+c₁+3b₂+c₂+3b₃+e`,
`L = 3^(a+2b₁+c₁+2b₂+c₂+2b₃)` and the three-term `C`, `2^q ∣ L m + C` gives an actual path. -/
theorem three_run_family {a b1 c1 b2 c2 b3 e m : ℕ}
    (h : 2 ^ (3 * b1 + c1 + 3 * b2 + c2 + 3 * b3 + e) ∣
      3 ^ (a + 2 * b1 + c1 + 2 * b2 + c2 + 2 * b3) * m +
        (3 ^ (c1 + 2 * b2 + c2 + 2 * b3) * (9 ^ b1 - 8 ^ b1) +
          2 ^ (3 * b1 + c1) * 3 ^ (c2 + 2 * b3) * (9 ^ b2 - 8 ^ b2) +
          2 ^ (3 * b1 + c1 + 3 * b2 + c2) * (9 ^ b3 - 8 ^ b3))) :
    Path (word a [(b1, c1), (b2, c2), (b3, e)]) (2 ^ a * m)
      (3 ^ e * ((3 ^ (a + 2 * b1 + c1 + 2 * b2 + c2 + 2 * b3) * m +
        (3 ^ (c1 + 2 * b2 + c2 + 2 * b3) * (9 ^ b1 - 8 ^ b1) +
          2 ^ (3 * b1 + c1) * 3 ^ (c2 + 2 * b3) * (9 ^ b2 - 8 ^ b2) +
          2 ^ (3 * b1 + c1 + 3 * b2 + c2) * (9 ^ b3 - 8 ^ b3))) /
            2 ^ (3 * b1 + c1 + 3 * b2 + c2 + 3 * b3 + e))) := by
  have hd : 2 ^ dcost [(b1, c1), (b2, c2), (b3, e)] ∣
      3 ^ (a + tcost [(b1, c1), (b2, c2), (b3, e)]) * m +
        bcoef [(b1, c1), (b2, c2), (b3, e)] := by
    rw [three_run_coeff, three_run_dcost]; exact Dvd.dvd.mul_left h (3 ^ e)
  have hp := word_family a [(b1, c1), (b2, c2), (b3, e)] m hd
  rw [three_run_coeff, three_run_dcost, Nat.mul_div_assoc _ h] at hp
  exact hp

theorem three_run_valid {b1 c1 b2 c2 b3 e : ℕ} (hb1 : 0 < b1) (hc1 : 0 < c1)
    (hb2 : 0 < b2) (hc2 : 0 < c2) (hb3 : 0 < b3) :
    Valid [(b1, c1), (b2, c2), (b3, e)] :=
  ⟨hb1, fun _ => hc1, hb2, fun _ => hc2, hb3, fun h => absurd rfl h, trivial⟩

theorem three_run_runs (a : ℕ) {b1 c1 b2 c2 b3 e : ℕ} (hb1 : 0 < b1) (hc1 : 0 < c1)
    (hb2 : 0 < b2) (hc2 : 0 < c2) (hb3 : 0 < b3) :
    runs (word a [(b1, c1), (b2, c2), (b3, e)]) = 3 :=
  runs_word a _ (three_run_valid hb1 hc1 hb2 hc2 hb3)

theorem three_run_binaryCost (a b1 c1 b2 c2 b3 e : ℕ) :
    binaryCost (word a [(b1, c1), (b2, c2), (b3, e)]) =
      a + (3 * b1 + c1 + 3 * b2 + c2 + 3 * b3 + e) := by
  rw [(word_costs a [(b1, c1), (b2, c2), (b3, e)]).1, three_run_dcost]

/-- The B13 hypothesis implies the three-run residue inequality. -/
theorem necessary_three_run_residue_inequality
    (hS : ∀ (W : List Letter) (w u : ℕ), Path W w u → 0 < w → runs W ≤ 3 →
      2 ^ (3 * binaryCost W) ≤ 2 ^ 480 * w ^ 4)
    {a b1 c1 b2 c2 b3 e m : ℕ} (hb1 : 0 < b1) (hc1 : 0 < c1)
    (hb2 : 0 < b2) (hc2 : 0 < c2) (hb3 : 0 < b3) (hm : 0 < m)
    (h : 2 ^ (3 * b1 + c1 + 3 * b2 + c2 + 3 * b3 + e) ∣
      3 ^ (a + 2 * b1 + c1 + 2 * b2 + c2 + 2 * b3) * m +
        (3 ^ (c1 + 2 * b2 + c2 + 2 * b3) * (9 ^ b1 - 8 ^ b1) +
          2 ^ (3 * b1 + c1) * 3 ^ (c2 + 2 * b3) * (9 ^ b2 - 8 ^ b2) +
          2 ^ (3 * b1 + c1 + 3 * b2 + c2) * (9 ^ b3 - 8 ^ b3))) :
    2 ^ (3 * (3 * b1 + c1 + 3 * b2 + c2 + 3 * b3 + e)) ≤ 2 ^ (a + 480) * m ^ 4 := by
  have hdv : 2 ^ dcost [(b1, c1), (b2, c2), (b3, e)] ∣
      3 ^ (a + tcost [(b1, c1), (b2, c2), (b3, e)]) * m +
        bcoef [(b1, c1), (b2, c2), (b3, e)] := by
    rw [three_run_coeff, three_run_dcost]; exact Dvd.dvd.mul_left h (3 ^ e)
  have hh := necessary_residue_inequality hS (three_run_valid hb1 hc1 hb2 hc2 hb3)
    (by simp) hm hdv
  rwa [three_run_dcost] at hh

#print axioms body_family_eq
#print axioms word_family
#print axioms runs_word
#print axioms necessary_residue_inequality
#print axioms two_run_family
#print axioms necessary_two_run_residue_inequality
#print axioms three_run_family
#print axioms necessary_three_run_residue_inequality

end CollatzConjecture.HV18RunCarry
