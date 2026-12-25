import Collatz.Community.Ledger.Row314DriftZeroLaps

/-! # c=10 sibling drift-zero family (m = L mod 11 = 9), one generic lemma for all 256 cells

Parametrise `L = 20 + 11n` (so `L ≡ 9 mod 11`) and `u = 2187^n * w`.
For `3h+2 = 2^L w` and `B = 82+288h = 96*2^L*w - 110`:
after one entry step and `n+1` laps of 55, the `B` arm is `53747712*u - 55`;
after the 19-step head and `n` laps of 37, the `9B-1` arm is `34012224*u - 37`.
Both depend on `u` only, and for `u ≡ 895 mod 1024` the fixed tails (23 and 16 steps)
meet at `3486784401*R + 3047531285` where `u = 1024R+895`. Hence
`shortcutStep^[L+15] B = shortcutStep^[L+15] (9B-1)`.
The condition `2187^n w ≡ 895 mod 1024` is exactly the note's `3^oB w ≡ 21 mod 1024`
class (n-582d507a5d; at L = 119 it is `w ≡ 381 mod 1024`), i.e. all 256 cells
`(L mod 2816, w mod 1024)` at once. -/

namespace CollatzConjecture.Row314DriftZeroC10
open Function

private theorem btail (R : ℕ) :
    shortcutStep^[23] (55037657088*R+48104202185) = 3486784401*R+3047531285 := by
  have h1 : shortcutStep (55037657088*R+48104202185) = 82556485632*R+72156303278 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (82556485632*R+72156303278) = 41278242816*R+36078151639 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (41278242816*R+36078151639) = 61917364224*R+54117227459 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (61917364224*R+54117227459) = 92876046336*R+81175841189 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (92876046336*R+81175841189) = 139314069504*R+121763761784 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (139314069504*R+121763761784) = 69657034752*R+60881880892 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (69657034752*R+60881880892) = 34828517376*R+30440940446 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (34828517376*R+30440940446) = 17414258688*R+15220470223 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (17414258688*R+15220470223) = 26121388032*R+22830705335 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (26121388032*R+22830705335) = 39182082048*R+34246058003 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (39182082048*R+34246058003) = 58773123072*R+51369087005 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (58773123072*R+51369087005) = 88159684608*R+77053630508 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h13 : shortcutStep (88159684608*R+77053630508) = 44079842304*R+38526815254 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h14 : shortcutStep (44079842304*R+38526815254) = 22039921152*R+19263407627 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h15 : shortcutStep (22039921152*R+19263407627) = 33059881728*R+28895111441 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h16 : shortcutStep (33059881728*R+28895111441) = 49589822592*R+43342667162 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h17 : shortcutStep (49589822592*R+43342667162) = 24794911296*R+21671333581 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h18 : shortcutStep (24794911296*R+21671333581) = 37192366944*R+32507000372 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h19 : shortcutStep (37192366944*R+32507000372) = 18596183472*R+16253500186 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h20 : shortcutStep (18596183472*R+16253500186) = 9298091736*R+8126750093 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h21 : shortcutStep (9298091736*R+8126750093) = 13947137604*R+12190125140 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h22 : shortcutStep (13947137604*R+12190125140) = 6973568802*R+6095062570 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h23 : shortcutStep (6973568802*R+6095062570) = 3486784401*R+3047531285 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23]

private theorem ytail (R : ℕ) :
    shortcutStep^[16] (34828517376*R+30440940443) = 3486784401*R+3047531285 := by
  have h1 : shortcutStep (34828517376*R+30440940443) = 52242776064*R+45661410665 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (52242776064*R+45661410665) = 78364164096*R+68492115998 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (78364164096*R+68492115998) = 39182082048*R+34246057999 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (39182082048*R+34246057999) = 58773123072*R+51369086999 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (58773123072*R+51369086999) = 88159684608*R+77053630499 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (88159684608*R+77053630499) = 132239526912*R+115580445749 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (132239526912*R+115580445749) = 198359290368*R+173370668624 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (198359290368*R+173370668624) = 99179645184*R+86685334312 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (99179645184*R+86685334312) = 49589822592*R+43342667156 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (49589822592*R+43342667156) = 24794911296*R+21671333578 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (24794911296*R+21671333578) = 12397455648*R+10835666789 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (12397455648*R+10835666789) = 18596183472*R+16253500184 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h13 : shortcutStep (18596183472*R+16253500184) = 9298091736*R+8126750092 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h14 : shortcutStep (9298091736*R+8126750092) = 4649045868*R+4063375046 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h15 : shortcutStep (4649045868*R+4063375046) = 2324522934*R+2031687523 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h16 : shortcutStep (2324522934*R+2031687523) = 3486784401*R+3047531285 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]

/-- The caller at `L = 20+11n`. -/
def caller (n w : ℕ) : ℕ := 100663296*2048^n*w-110

theorem fusion (n w : ℕ) (hw : (2187^n*w) % 1024 = 895) :
    shortcutStep^[35+11*n] (caller n w) = shortcutStep^[35+11*n] (9*caller n w-1) := by
  have w1 : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with h0 | h0
    · subst h0; simp at hw
    · exact h0
  obtain ⟨R, hR⟩ : ∃ R, 2187^n*w = 1024*R+895 := ⟨(2187^n*w)/1024, by omega⟩
  have p : 1 ≤ 2048^n*w := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
  have b1 : shortcutStep (caller n w) = 2048^(n+1)*(24576*w)-55 := by
    unfold caller
    rw [show 100663296*2048^n*w = 100663296*(2048^n*w) by ring,
      show 2048^(n+1)*(24576*w) = 50331648*(2048^n*w) by ring]
    generalize 2048^n*w = X at p
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have bside : shortcutStep^[35+11*n] (caller n w) = 3486784401*R+3047531285 := by
    rw [show 35+11*n = 23+(11*(n+1)+1) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one, b1,
      Row314DriftZeroLaps.laps55 _ _ (by omega),
      show 2187^(n+1)*(24576*w) = 53747712*(2187^n*w) by ring, hR,
      show 53747712*(1024*R+895)-55 = 55037657088*R+48104202185 by omega]
    exact btail R
  have y0 : 9*caller n w-1 = 524288*(1728*(2048^n*w))-991 := by
    unfold caller
    rw [show 100663296*2048^n*w = 100663296*(2048^n*w) by ring]
    generalize 2048^n*w = X at p
    omega
  have yside : shortcutStep^[35+11*n] (9*caller n w-1) = 3486784401*R+3047531285 := by
    have pm : 1 ≤ 1728*(2048^n*w) := by omega
    rw [show 35+11*n = 16+(11*n+19) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, y0, Row314DriftZeroLaps.yhead _ pm,
      show 19683*(1728*(2048^n*w)) = 2048^n*(34012224*w) by ring,
      Row314DriftZeroLaps.laps37 _ _ (by omega),
      show 2187^n*(34012224*w) = 34012224*(2187^n*w) by ring, hR,
      show 34012224*(1024*R+895)-37 = 34828517376*R+30440940443 by omega]
    exact ytail R
  rw [bside, yside]

theorem caller_eq {n w h : ℕ} (eq : 3*h+2 = 2^(20+11*n)*w) : caller n w = 82+288*h := by
  have pw : 2^(20+11*n) = 1048576*2048^n := by
    rw [pow_add, pow_mul]; norm_num
  unfold caller
  rw [pw] at eq
  rw [show 100663296*2048^n*w = 96*(1048576*2048^n*w) by ring, ← eq]
  omega

/-- The c=10 family written on `h`: `L = 20+11n`, `2187^n w ≡ 895 mod 1024`. -/
def Cell (h : ℕ) : Prop := ∃ n w, (2187^n*w) % 1024 = 895 ∧ 3*h+2 = 2^(20+11*n)*w

theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  obtain ⟨n, w, hw, eq⟩ := hit
  rw [← caller_eq eq, Row314DriftZeroLaps.labels inv (35+11*n) (caller n w),
    Row314DriftZeroLaps.labels inv (35+11*n) (9*caller n w-1), fusion n w hw]

#print axioms fusion
#print axioms goal
end CollatzConjecture.Row314DriftZeroC10
