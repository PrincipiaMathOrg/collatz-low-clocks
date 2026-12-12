import Collatz.Community.Ledger.ThreeRow314Price

/-! # Drift-zero fusion at the row-314 centre h* = -2/3

For `B = 82+288h` with `h = (2^L w - 2)/3` the two tripling arms `B` and `9B-1` run
through the cycle of `-17` for `L+5` steps (drift 0) and then fuse. On the cell
`L ≡ 17 (mod 88)`, `w ≡ 1 (mod 32)` (here `L = 17+88j`, so `2^(L+5) = 2^22 * 2048^(8j)`)
the fusion clock is exactly `L+10`:
`shortcutStep^[27+88j] B = shortcutStep^[27+88j] (9B-1)` for every `j` and every such `w`.
Hence `P B ↔ P (9B-1)` for every shortcut-invariant `P`, with no rank comparison. -/

namespace CollatzConjecture.Row314DriftZeroFusion
open Function

private theorem lap55 (K : ℕ) (hK : 1 ≤ K) :
    shortcutStep^[11] (2048*K-55) = 2187*K-55 := by
  have h1 : shortcutStep (2048*K-55) = 3072*K-82 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (3072*K-82) = 1536*K-41 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (1536*K-41) = 2304*K-61 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (2304*K-61) = 3456*K-91 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (3456*K-91) = 5184*K-136 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (5184*K-136) = 2592*K-68 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (2592*K-68) = 1296*K-34 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (1296*K-34) = 648*K-17 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (648*K-17) = 972*K-25 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (972*K-25) = 1458*K-37 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (1458*K-37) = 2187*K-55 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem lap37 (K : ℕ) (hK : 1 ≤ K) :
    shortcutStep^[11] (2048*K-37) = 2187*K-37 := by
  have h1 : shortcutStep (2048*K-37) = 3072*K-55 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (3072*K-55) = 4608*K-82 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (4608*K-82) = 2304*K-41 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (2304*K-41) = 3456*K-61 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (3456*K-61) = 5184*K-91 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (5184*K-91) = 7776*K-136 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (7776*K-136) = 3888*K-68 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (3888*K-68) = 1944*K-34 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (1944*K-34) = 972*K-17 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (972*K-17) = 1458*K-25 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (1458*K-25) = 2187*K-37 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem yhead (M : ℕ) (hM : 1 ≤ M) :
    shortcutStep^[19] (524288*M-991) = 19683*M-37 := by
  have h1 : shortcutStep (524288*M-991) = 786432*M-1486 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (786432*M-1486) = 393216*M-743 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (393216*M-743) = 589824*M-1114 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (589824*M-1114) = 294912*M-557 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (294912*M-557) = 442368*M-835 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (442368*M-835) = 663552*M-1252 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (663552*M-1252) = 331776*M-626 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (331776*M-626) = 165888*M-313 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (165888*M-313) = 248832*M-469 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (248832*M-469) = 373248*M-703 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (373248*M-703) = 559872*M-1054 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (559872*M-1054) = 279936*M-527 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h13 : shortcutStep (279936*M-527) = 419904*M-790 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h14 : shortcutStep (419904*M-790) = 209952*M-395 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h15 : shortcutStep (209952*M-395) = 314928*M-592 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h16 : shortcutStep (314928*M-592) = 157464*M-296 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h17 : shortcutStep (157464*M-296) = 78732*M-148 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h18 : shortcutStep (78732*M-148) = 39366*M-74 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h19 : shortcutStep (39366*M-74) = 19683*M-37 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19]

private theorem btail (R : ℕ) :
    shortcutStep^[15] (214990848*R+6718409) = 14348907*R+448400 := by
  have h1 : shortcutStep (214990848*R+6718409) = 322486272*R+10077614 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (322486272*R+10077614) = 161243136*R+5038807 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (161243136*R+5038807) = 241864704*R+7558211 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (241864704*R+7558211) = 362797056*R+11337317 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (362797056*R+11337317) = 544195584*R+17005976 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (544195584*R+17005976) = 272097792*R+8502988 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (272097792*R+8502988) = 136048896*R+4251494 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (136048896*R+4251494) = 68024448*R+2125747 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (68024448*R+2125747) = 102036672*R+3188621 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (102036672*R+3188621) = 153055008*R+4782932 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (153055008*R+4782932) = 76527504*R+2391466 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (76527504*R+2391466) = 38263752*R+1195733 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h13 : shortcutStep (38263752*R+1195733) = 57395628*R+1793600 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h14 : shortcutStep (57395628*R+1793600) = 28697814*R+896800 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h15 : shortcutStep (28697814*R+896800) = 14348907*R+448400 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

private theorem ytail (R : ℕ) :
    shortcutStep^[8] (136048896*R+4251491) = 14348907*R+448400 := by
  have h1 : shortcutStep (136048896*R+4251491) = 204073344*R+6377237 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (204073344*R+6377237) = 306110016*R+9565856 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (306110016*R+9565856) = 153055008*R+4782928 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (153055008*R+4782928) = 76527504*R+2391464 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (76527504*R+2391464) = 38263752*R+1195732 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (38263752*R+1195732) = 19131876*R+597866 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (19131876*R+597866) = 9565938*R+298933 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (9565938*R+298933) = 14348907*R+448400 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8]

private theorem laps55 (n K : ℕ) (hK : 1 ≤ K) :
    shortcutStep^[11*n] (2048^n*K-55) = 2187^n*K-55 := by
  induction n generalizing K with
  | zero => simp
  | succ n ih =>
    have e1 : 11*(n+1) = 11*n+11 := by ring
    have e2 : 2048^(n+1)*K = 2048*(2048^n*K) := by ring
    have e3 : 2187*(2048^n*K) = 2048^n*(2187*K) := by ring
    have e4 : 2187^n*(2187*K) = 2187^(n+1)*K := by ring
    have p : 1 ≤ 2048^n*K := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
    rw [e1, iterate_add_apply, e2, lap55 _ p, e3, ih _ (by omega), e4]

private theorem laps37 (n K : ℕ) (hK : 1 ≤ K) :
    shortcutStep^[11*n] (2048^n*K-37) = 2187^n*K-37 := by
  induction n generalizing K with
  | zero => simp
  | succ n ih =>
    have e1 : 11*(n+1) = 11*n+11 := by ring
    have e2 : 2048^(n+1)*K = 2048*(2048^n*K) := by ring
    have e3 : 2187*(2048^n*K) = 2048^n*(2187*K) := by ring
    have e4 : 2187^n*(2187*K) = 2187^(n+1)*K := by ring
    have p : 1 ≤ 2048^n*K := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
    rw [e1, iterate_add_apply, e2, lap37 _ p, e3, ih _ (by omega), e4]

/-- The caller on the cell: `B = 3*2^22*2048^(8j)*w - 110 = 82+288h`, `h = (2^(17+88j) w - 2)/3`. -/
def caller (j w : ℕ) : ℕ := 12582912*2048^(8*j)*w-110

theorem caller_row {j w : ℕ} (hw : w % 3 = 1) :
    ∃ h, caller j w = 82+288*h ∧ 3*h+2 = 2^(17+88*j)*w := by
  have pw : 2^(17+88*j) = 131072*2048^(8*j) := by
    rw [pow_add, show 88*j = 11*(8*j) by ring, pow_mul]; norm_num
  have m3 : 2048^(8*j) % 3 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
  have w1 : 1 ≤ w := by omega
  have q1 : 1 ≤ 2048^(8*j) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold caller
  rw [pw]
  generalize 2048^(8*j) = P at m3 q1 ⊢
  have hm : (P*w) % 3 = 1 := by rw [Nat.mul_mod, m3, hw]
  have pos : 0 < P*w := Nat.mul_pos (by omega) (by omega)
  have e1 : 12582912*P*w = 12582912*(P*w) := by ring
  have e2 : 131072*P*w = 131072*(P*w) := by ring
  rw [e1, e2]
  generalize P*w = X at hm pos
  exact ⟨(131072*X-2)/3, by omega, by omega⟩

private theorem key_mod (j w : ℕ) (hw : w % 32 = 1) : (2187^(8*j)*w) % 32 = 1 := by
  rw [Nat.mul_mod, pow_mul, Nat.pow_mod]
  norm_num [hw]

theorem fusion (j w : ℕ) (hw : w % 32 = 1) :
    shortcutStep^[27+88*j] (caller j w) = shortcutStep^[27+88*j] (9*caller j w-1) := by
  have w1 : 1 ≤ w := by omega
  have q1 : 1 ≤ 2048^(8*j) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  obtain ⟨R, hR⟩ : ∃ R, 2187^(8*j)*w = 32*R+1 := ⟨(2187^(8*j)*w)/32, by
    have := key_mod j w hw; omega⟩
  -- B arm: 1 step, 8j+1 laps, 15 steps
  have bsplit : 27+88*j = 15+(11*(8*j+1)+1) := by ring
  have b1 : shortcutStep (caller j w) = 2048^(8*j+1)*(3072*w)-55 := by
    have e : 2048^(8*j+1)*(3072*w) = 6291456*(2048^(8*j)*w) := by ring
    have e' : 12582912*2048^(8*j)*w = 12582912*(2048^(8*j)*w) := by ring
    have p : 1 ≤ 2048^(8*j)*w := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
    unfold caller
    rw [e, e']
    generalize 2048^(8*j)*w = X at p
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have bS : 2187^(8*j+1)*(3072*w)-55 = 6718464*(32*R+1)-55 := by
    rw [← hR]; congr 1; ring
  have bT : 6718464*(32*R+1)-55 = 214990848*R+6718409 := by omega
  have bside : shortcutStep^[27+88*j] (caller j w) = 14348907*R+448400 := by
    rw [bsplit, iterate_add_apply, iterate_add_apply, iterate_one, b1,
      laps55 _ _ (by omega), bS, bT]
    exact btail R
  -- Y arm: 19 steps, 8j laps, 8 steps
  have ysplit : 27+88*j = 8+(11*(8*j)+19) := by ring
  have y0 : 9*caller j w-1 = 524288*(216*(2048^(8*j)*w))-991 := by
    have p : 1 ≤ 2048^(8*j)*w := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
    have e' : 12582912*2048^(8*j)*w = 12582912*(2048^(8*j)*w) := by ring
    unfold caller
    rw [e']
    generalize 2048^(8*j)*w = X at p
    omega
  have y1 : 19683*(216*(2048^(8*j)*w))-37 = 2048^(8*j)*(4251528*w)-37 := by
    congr 1; ring
  have yS : 2187^(8*j)*(4251528*w)-37 = 4251528*(32*R+1)-37 := by
    rw [← hR]; congr 1; ring
  have yT : 4251528*(32*R+1)-37 = 136048896*R+4251491 := by omega
  have yside : shortcutStep^[27+88*j] (9*caller j w-1) = 14348907*R+448400 := by
    have p : 1 ≤ 216*(2048^(8*j)*w) := Nat.succ_le_of_lt (Nat.mul_pos (by norm_num) (Nat.mul_pos (by positivity) (by omega)))
    rw [ysplit, iterate_add_apply, iterate_add_apply, y0, yhead _ p, y1,
      laps37 _ _ (by omega), yS, yT]
    exact ytail R
  rw [bside, yside]

/-- Every shortcut-invariant predicate agrees on the two arms of every caller of the cell. -/
theorem agree {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (j w : ℕ) (hw : w % 32 = 1) :
    P (caller j w) ↔ P (9*caller j w-1) := by
  have it : ∀ k n, P n ↔ P (shortcutStep^[k] n) := by
    intro k
    induction k with
    | zero => intro n; simp
    | succ k ih => intro n; rw [iterate_succ_apply']; exact (ih n).trans (inv _)
  rw [it (27+88*j) (caller j w), it (27+88*j) (9*caller j w-1), fusion j w hw]

#print axioms fusion
#print axioms agree
#print axioms caller_row
end CollatzConjecture.Row314DriftZeroFusion
