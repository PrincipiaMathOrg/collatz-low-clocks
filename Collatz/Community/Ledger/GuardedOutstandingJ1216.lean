set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1216.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1216, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1216 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1216.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1216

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










/-- Cell 0 at j = 1216: u = 0 + 1216*2 = 2432, B = 1400914, arrivals 92/122. -/
theorem cell0_arrivals :
    iter 92 1400914 = 1 ∧ iter 122 12608225 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1400914 ↔ P 12608225 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 121, value 2. -/
theorem cell0_meet : iter 121 1400914 = iter 121 12608225 := by
  decide +kernel
/-- Cell 1 at j = 1216: u = 1 + 1216*4 = 4865, B = 2802322, arrivals 66/88. -/
theorem cell1_arrivals :
    iter 66 2802322 = 1 ∧ iter 88 25220897 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2802322 ↔ P 25220897 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 87, value 2. -/
theorem cell1_meet : iter 87 2802322 = iter 87 25220897 := by
  decide +kernel
/-- Cell 2 at j = 1216: u = 7 + 1216*8 = 9735, B = 5607442, arrivals 75/159. -/
theorem cell2_arrivals :
    iter 75 5607442 = 1 ∧ iter 159 50466977 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5607442 ↔ P 50466977 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 158, value 2. -/
theorem cell2_meet : iter 158 5607442 = iter 158 50466977 := by
  decide +kernel
/-- Cell 3 at j = 1216: u = 11 + 1216*16 = 19467, B = 11213074, arrivals 90/106. -/
theorem cell3_arrivals :
    iter 90 11213074 = 1 ∧ iter 106 100917665 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11213074 ↔ P 100917665 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 105, value 2. -/
theorem cell3_meet : iter 105 11213074 = iter 105 100917665 := by
  decide +kernel
/-- Cell 4 at j = 1216: u = 19 + 1216*32 = 38931, B = 22424338, arrivals 161/91. -/
theorem cell4_arrivals :
    iter 161 22424338 = 1 ∧ iter 91 201819041 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22424338 ↔ P 201819041 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 160, value 2. -/
theorem cell4_meet : iter 160 22424338 = iter 160 201819041 := by
  decide +kernel
/-- Cell 5 at j = 1216: u = 3 + 1216*64 = 77827, B = 44828434, arrivals 97/97. -/
theorem cell5_arrivals :
    iter 97 44828434 = 1 ∧ iter 97 403455905 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44828434 ↔ P 403455905 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 19, value 5048894. -/
theorem cell5_meet : iter 19 44828434 = iter 19 403455905 := by
  decide +kernel
/-- Cell 6 at j = 1216: u = 99 + 1216*128 = 155747, B = 89710354, arrivals 163/163. -/
theorem cell6_arrivals :
    iter 163 89710354 = 1 ∧ iter 163 807393185 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89710354 ↔ P 807393185 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 28, value 4795364. -/
theorem cell6_meet : iter 28 89710354 = iter 28 807393185 := by
  decide +kernel
/-- Cell 7 at j = 1216: u = 35 + 1216*256 = 311331, B = 179326738, arrivals 118/118. -/
theorem cell7_arrivals :
    iter 118 179326738 = 1 ∧ iter 118 1613940641 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 179326738 ↔ P 1613940641 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 17952923. -/
theorem cell7_meet : iter 16 179326738 = iter 16 1613940641 := by
  decide +kernel
/-- Cell 8 at j = 1216: u = 419 + 1216*512 = 623011, B = 358854418, arrivals 111/111. -/
theorem cell8_arrivals :
    iter 111 358854418 = 1 ∧ iter 111 3229689761 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 358854418 ↔ P 3229689761 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 26944472. -/
theorem cell8_meet : iter 18 358854418 = iter 18 3229689761 := by
  decide +kernel
/-- Cell 9 at j = 1216: u = 675 + 1216*1024 = 1245859, B = 717614866, arrivals 112/112. -/
theorem cell9_arrivals :
    iter 112 717614866 = 1 ∧ iter 112 6458533793 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 717614866 ↔ P 6458533793 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 106, value 20. -/
theorem cell9_meet : iter 106 717614866 = iter 106 6458533793 := by
  decide +kernel
/-- Cell 10 at j = 1216: u = 163 + 1216*2048 = 2490531, B = 1434545938, arrivals 75/186. -/
theorem cell10_arrivals :
    iter 75 1434545938 = 1 ∧ iter 186 12910913441 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1434545938 ↔ P 12910913441 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1434545938 ≠ iter k 12910913441 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1216: u = 1187 + 1216*4096 = 4981923, B = 2869587730, arrivals 130/252. -/
theorem cell11_arrivals :
    iter 130 2869587730 = 1 ∧ iter 252 25826289569 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2869587730 ↔ P 25826289569 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 251, value 2. -/
theorem cell11_meet : iter 251 2869587730 = iter 251 25826289569 := by
  decide +kernel
/-- Cell 12 at j = 1216: u = 7331 + 1216*8192 = 9968803, B = 5742030610, arrivals 169/115. -/
theorem cell12_arrivals :
    iter 169 5742030610 = 1 ∧ iter 115 51678275489 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5742030610 ↔ P 51678275489 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 168, value 2. -/
theorem cell12_meet : iter 168 5742030610 = iter 168 51678275489 := by
  decide +kernel
/-- Cell 13 at j = 1216: u = 3235 + 1216*16384 = 19926179, B = 11477479186, arrivals 100/184. -/
theorem cell13_arrivals :
    iter 100 11477479186 = 1 ∧ iter 184 103297312673 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11477479186 ↔ P 103297312673 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 183, value 2. -/
theorem cell13_meet : iter 183 11477479186 = iter 183 103297312673 := by
  decide +kernel
/-- Cell 14 at j = 1216: u = 11427 + 1216*32768 = 39857315, B = 22957813522, arrivals 209/190. -/
theorem cell14_arrivals :
    iter 209 22957813522 = 1 ∧ iter 190 206620321697 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22957813522 ↔ P 206620321697 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 22957813522 ≠ iter k 206620321697 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1216: u = 27811 + 1216*131072 = 159411363, B = 91820945170, arrivals 103/173. -/
theorem cell16_arrivals :
    iter 103 91820945170 = 1 ∧ iter 173 826388506529 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91820945170 ↔ P 826388506529 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 172, value 2. -/
theorem cell16_meet : iter 172 91820945170 = iter 172 826388506529 := by
  decide +kernel
/-- Cell 17 at j = 1216: u = 224419 + 1216*262144 = 318991523, B = 183739117330, arrivals 109/136. -/
theorem cell17_arrivals :
    iter 109 183739117330 = 1 ∧ iter 136 1653652055969 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 183739117330 ↔ P 1653652055969 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 183739117330 ≠ iter k 1653652055969 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1216: u = 93347 + 1216*524288 = 637627555, B = 367273471762, arrivals 140/232. -/
theorem cell18_arrivals :
    iter 140 367273471762 = 1 ∧ iter 232 3305461245857 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 367273471762 ↔ P 3305461245857 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 231, value 2. -/
theorem cell18_meet : iter 231 367273471762 = iter 231 3305461245857 := by
  decide +kernel
/-- Cell 28 at j = 1216: u = 409824419 + 1216*452984832 = 551239380131, B = 317513882955538, arrivals 194/210. -/
theorem cell28_arrivals :
    iter 194 317513882955538 = 1 ∧ iter 210 2857624946599841 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 317513882955538 ↔ P 2857624946599841 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 209, value 2. -/
theorem cell28_meet : iter 209 317513882955538 = iter 209 2857624946599841 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 1216: [10, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1434545938 ≠ iter k 12910913441 ∧
    iter k 22957813522 ≠ iter k 206620321697 ∧
    iter k 183739117330 ≠ iter k 1653652055969 :=
  ⟨cell10_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1216
