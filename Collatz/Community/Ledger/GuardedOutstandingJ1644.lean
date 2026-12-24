set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1644.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1644, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1644 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1644.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1644

/-- Shortcut Collatz step. -/
def T (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- `iter k n` is the k-fold shortcut iterate. -/
def iter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => T (iter k n)

theorem iter_succ (k n : Nat) : iter (k + 1) n = T (iter k n) := rfl

theorem iter_add (m k n : Nat) : iter (m + k) n = iter m (iter k n) := by
  induction m with
  | zero => simp [iter]
  | succ m ih =>
      have e : m + 1 + k = (m + k) + 1 := by omega
      rw [e, iter_succ, ih, ← iter_succ]

theorem iter_one_even (t : Nat) : iter (2 * t) 1 = 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
      have h : 2 * (t + 1) = 2 + 2 * t := by omega
      rw [h, iter_add, ih]
      rfl

theorem iter_one_odd (t : Nat) : iter (2 * t + 1) 1 = 2 := by
  have h : 2 * t + 1 = 1 + 2 * t := by omega
  rw [h, iter_add, iter_one_even]
  rfl

theorem iter_one_eq (s : Nat) :
    iter s 1 = if s % 2 = 0 then 1 else 2 := by
  rcases Nat.mod_two_eq_zero_or_one s with h | h
  · have hs : s = 2 * (s / 2) := by omega
    rw [hs, iter_one_even]
    simp [h]
  · have hs : s = 2 * (s / 2) + 1 := by omega
    rw [hs, iter_one_odd]
    simp [h]

/-- Opposite-parity arrivals at 1 never meet at equal clocks. -/
theorem never_meet_of_arrivals {x y a b : Nat}
    (hx : iter a x = 1) (hy : iter b y = 1) (hpar : a % 2 ≠ b % 2) :
    ∀ k, iter k x ≠ iter k y := by
  intro k hk
  have hK : iter (a + b + k) x = iter (a + b + k) y := by
    calc iter (a + b + k) x = iter (a + b) (iter k x) := iter_add (a + b) k x
      _ = iter (a + b) (iter k y) := by rw [hk]
      _ = iter (a + b + k) y := (iter_add (a + b) k y).symm
  have ex : iter (a + b + k) x = iter (b + k) 1 := by
    have e : a + b + k = (b + k) + a := by omega
    rw [e, iter_add, hx]
  have ey : iter (a + b + k) y = iter (a + k) 1 := by
    have e : a + b + k = (a + k) + b := by omega
    rw [e, iter_add, hy]
  rw [ex, ey, iter_one_eq, iter_one_eq] at hK
  have hpar' : (b + k) % 2 ≠ (a + k) % 2 := by omega
  by_cases hb : (b + k) % 2 = 0 <;> by_cases ha : (a + k) % 2 = 0 <;>
    simp [hb, ha] at hK
  · exact hpar' (by rw [hb, ha])
  · exact hpar' (by omega)

/-- Explicit-hinv Q transfer from unequal-clock meeting at 1. -/
theorem q_of_arrivals {P : Nat → Prop} {x y a b : Nat}
    (hinv : ∀ n, P n ↔ P (T n))
    (hx : iter a x = 1) (hy : iter b y = 1) : P x ↔ P y := by
  have key : ∀ (k n : Nat), P n ↔ P (iter k n) := by
    intro k
    induction k with
    | zero => intro n; exact Iff.rfl
    | succ k ih =>
        intro n
        exact (ih n).trans (hinv (iter k n))
  exact (key a x).trans (by rw [hx, ← hy]; exact (key b y).symm)










/-- Cell 0 at j = 1644: u = 0 + 1644*2 = 3288, B = 1893970, arrivals 86/151. -/
theorem cell0_arrivals :
    iter 86 1893970 = 1 ∧ iter 151 17045729 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1893970 ↔ P 17045729 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1893970 ≠ iter k 17045729 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1644: u = 1 + 1644*4 = 6577, B = 3788434, arrivals 141/103. -/
theorem cell1_arrivals :
    iter 141 3788434 = 1 ∧ iter 103 34095905 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3788434 ↔ P 34095905 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 140, value 2. -/
theorem cell1_meet : iter 140 3788434 = iter 140 34095905 := by
  decide +kernel
/-- Cell 2 at j = 1644: u = 7 + 1644*8 = 13159, B = 7579666, arrivals 134/153. -/
theorem cell2_arrivals :
    iter 134 7579666 = 1 ∧ iter 153 68216993 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7579666 ↔ P 68216993 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7579666 ≠ iter k 68216993 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1644: u = 11 + 1644*16 = 26315, B = 15157522, arrivals 89/105. -/
theorem cell3_arrivals :
    iter 89 15157522 = 1 ∧ iter 105 136417697 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15157522 ↔ P 136417697 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 104, value 2. -/
theorem cell3_meet : iter 104 15157522 = iter 104 136417697 := by
  decide +kernel
/-- Cell 4 at j = 1644: u = 19 + 1644*32 = 52627, B = 30313234, arrivals 90/106. -/
theorem cell4_arrivals :
    iter 90 30313234 = 1 ∧ iter 106 272819105 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30313234 ↔ P 272819105 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 105, value 2. -/
theorem cell4_meet : iter 105 30313234 = iter 105 272819105 := by
  decide +kernel
/-- Cell 5 at j = 1644: u = 3 + 1644*64 = 105219, B = 60606226, arrivals 164/75. -/
theorem cell5_arrivals :
    iter 164 60606226 = 1 ∧ iter 75 545456033 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60606226 ↔ P 545456033 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 60606226 ≠ iter k 545456033 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1644: u = 99 + 1644*128 = 210531, B = 121265938, arrivals 165/92. -/
theorem cell6_arrivals :
    iter 165 121265938 = 1 ∧ iter 92 1091393441 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121265938 ↔ P 1091393441 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 121265938 ≠ iter k 1091393441 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1644: u = 35 + 1644*256 = 420899, B = 242437906, arrivals 250/250. -/
theorem cell7_arrivals :
    iter 250 242437906 = 1 ∧ iter 250 2181941153 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 242437906 ↔ P 2181941153 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 24271166. -/
theorem cell7_meet : iter 16 242437906 = iter 16 2181941153 := by
  decide +kernel
/-- Cell 8 at j = 1644: u = 419 + 1644*512 = 842147, B = 485076754, arrivals 94/78. -/
theorem cell8_arrivals :
    iter 94 485076754 = 1 ∧ iter 78 4365690785 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 485076754 ↔ P 4365690785 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 93, value 2. -/
theorem cell8_meet : iter 93 485076754 = iter 93 4365690785 := by
  decide +kernel
/-- Cell 9 at j = 1644: u = 675 + 1644*1024 = 1684131, B = 970059538, arrivals 122/122. -/
theorem cell9_arrivals :
    iter 122 970059538 = 1 ∧ iter 122 8730535841 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 970059538 ↔ P 8730535841 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 33, value 14583773. -/
theorem cell9_meet : iter 33 970059538 = iter 33 8730535841 := by
  decide +kernel
/-- Cell 10 at j = 1644: u = 163 + 1644*2048 = 3367075, B = 1939435282, arrivals 80/112. -/
theorem cell10_arrivals :
    iter 80 1939435282 = 1 ∧ iter 112 17454917537 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1939435282 ↔ P 17454917537 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 111, value 2. -/
theorem cell10_meet : iter 111 1939435282 = iter 111 17454917537 := by
  decide +kernel
/-- Cell 11 at j = 1644: u = 1187 + 1644*4096 = 6735011, B = 3879366418, arrivals 81/81. -/
theorem cell11_arrivals :
    iter 81 3879366418 = 1 ∧ iter 81 34914297761 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3879366418 ↔ P 34914297761 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 56, value 5069. -/
theorem cell11_meet : iter 56 3879366418 = iter 56 34914297761 := by
  decide +kernel
/-- Cell 12 at j = 1644: u = 7331 + 1644*8192 = 13474979, B = 7761587986, arrivals 114/152. -/
theorem cell12_arrivals :
    iter 114 7761587986 = 1 ∧ iter 152 69854291873 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7761587986 ↔ P 69854291873 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 151, value 2. -/
theorem cell12_meet : iter 151 7761587986 = iter 151 69854291873 := by
  decide +kernel
/-- Cell 13 at j = 1644: u = 3235 + 1644*16384 = 26938531, B = 15516593938, arrivals 202/167. -/
theorem cell13_arrivals :
    iter 202 15516593938 = 1 ∧ iter 167 139649345441 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15516593938 ↔ P 139649345441 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 15516593938 ≠ iter k 139649345441 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1644: u = 11427 + 1644*32768 = 53882019, B = 31036043026, arrivals 184/184. -/
theorem cell14_arrivals :
    iter 184 31036043026 = 1 ∧ iter 184 279324387233 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31036043026 ↔ P 279324387233 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 41, value 147632807. -/
theorem cell14_meet : iter 41 31036043026 = iter 41 279324387233 := by
  decide +kernel
/-- Cell 16 at j = 1644: u = 27811 + 1644*131072 = 215510179, B = 124133863186, arrivals 343/343. -/
theorem cell16_arrivals :
    iter 343 124133863186 = 1 ∧ iter 343 1117204768673 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124133863186 ↔ P 1117204768673 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 38, value 524873054. -/
theorem cell16_meet : iter 38 124133863186 = iter 38 1117204768673 := by
  decide +kernel
/-- Cell 17 at j = 1644: u = 224419 + 1644*262144 = 431189155, B = 248364953362, arrivals 103/119. -/
theorem cell17_arrivals :
    iter 103 248364953362 = 1 ∧ iter 119 2235284580257 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 248364953362 ↔ P 2235284580257 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 118, value 2. -/
theorem cell17_meet : iter 118 248364953362 = iter 118 2235284580257 := by
  decide +kernel
/-- Cell 18 at j = 1644: u = 93347 + 1644*524288 = 862022819, B = 496525143826, arrivals 120/172. -/
theorem cell18_arrivals :
    iter 120 496525143826 = 1 ∧ iter 172 4468726294433 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 496525143826 ↔ P 4468726294433 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 171, value 2. -/
theorem cell18_meet : iter 171 496525143826 = iter 171 4468726294433 := by
  decide +kernel
/-- Cell 28 at j = 1644: u = 409824419 + 1644*452984832 = 745116888227, B = 429187327618834, arrivals 266/277. -/
theorem cell28_arrivals :
    iter 266 429187327618834 = 1 ∧ iter 277 3862685948569505 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 429187327618834 ↔ P 3862685948569505 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 429187327618834 ≠ iter k 3862685948569505 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 1644: [0, 2, 5, 6, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1893970 ≠ iter k 17045729 ∧
    iter k 7579666 ≠ iter k 68216993 ∧
    iter k 60606226 ≠ iter k 545456033 ∧
    iter k 121265938 ≠ iter k 1091393441 ∧
    iter k 15516593938 ≠ iter k 139649345441 ∧
    iter k 429187327618834 ≠ iter k 3862685948569505 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1644
