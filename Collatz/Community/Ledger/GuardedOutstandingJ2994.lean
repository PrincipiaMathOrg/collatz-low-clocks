set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2994.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2994, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2994 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2994.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2994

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










/-- Cell 0 at j = 2994: u = 0 + 2994*2 = 5988, B = 3449170, arrivals 144/190. -/
theorem cell0_arrivals :
    iter 144 3449170 = 1 ∧ iter 190 31042529 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3449170 ↔ P 31042529 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 189, value 2. -/
theorem cell0_meet : iter 189 3449170 = iter 189 31042529 := by
  decide +kernel
/-- Cell 1 at j = 2994: u = 1 + 2994*4 = 11977, B = 6898834, arrivals 126/145. -/
theorem cell1_arrivals :
    iter 126 6898834 = 1 ∧ iter 145 62089505 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6898834 ↔ P 62089505 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6898834 ≠ iter k 62089505 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2994: u = 7 + 2994*8 = 23959, B = 13800466, arrivals 100/146. -/
theorem cell2_arrivals :
    iter 100 13800466 = 1 ∧ iter 146 124204193 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13800466 ↔ P 124204193 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 145, value 2. -/
theorem cell2_meet : iter 145 13800466 = iter 145 124204193 := by
  decide +kernel
/-- Cell 3 at j = 2994: u = 11 + 2994*16 = 47915, B = 27599122, arrivals 101/101. -/
theorem cell3_arrivals :
    iter 101 27599122 = 1 ∧ iter 101 248392097 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27599122 ↔ P 248392097 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 45, value 1993877. -/
theorem cell3_meet : iter 45 27599122 = iter 45 248392097 := by
  decide +kernel
/-- Cell 4 at j = 2994: u = 19 + 2994*32 = 95827, B = 55196434, arrivals 102/194. -/
theorem cell4_arrivals :
    iter 102 55196434 = 1 ∧ iter 194 496767905 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55196434 ↔ P 496767905 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 193, value 2. -/
theorem cell4_meet : iter 193 55196434 = iter 193 496767905 := by
  decide +kernel
/-- Cell 5 at j = 2994: u = 3 + 2994*64 = 191619, B = 110372626, arrivals 187/206. -/
theorem cell5_arrivals :
    iter 187 110372626 = 1 ∧ iter 206 993353633 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110372626 ↔ P 993353633 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 110372626 ≠ iter k 993353633 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2994: u = 99 + 2994*128 = 383331, B = 220798738, arrivals 112/112. -/
theorem cell6_arrivals :
    iter 112 220798738 = 1 ∧ iter 112 1987188641 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 220798738 ↔ P 1987188641 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 28, value 3934181. -/
theorem cell6_meet : iter 28 220798738 = iter 28 1987188641 := by
  decide +kernel
/-- Cell 7 at j = 2994: u = 35 + 2994*256 = 766499, B = 441503506, arrivals 113/127. -/
theorem cell7_arrivals :
    iter 113 441503506 = 1 ∧ iter 127 3973531553 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 441503506 ↔ P 3973531553 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 126, value 2. -/
theorem cell7_meet : iter 126 441503506 = iter 126 3973531553 := by
  decide +kernel
/-- Cell 8 at j = 2994: u = 419 + 2994*512 = 1533347, B = 883207954, arrivals 114/114. -/
theorem cell8_arrivals :
    iter 114 883207954 = 1 ∧ iter 114 7948871585 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 883207954 ↔ P 7948871585 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 149209634. -/
theorem cell8_meet : iter 20 883207954 = iter 20 7948871585 := by
  decide +kernel
/-- Cell 9 at j = 2994: u = 675 + 2994*1024 = 3066531, B = 1766321938, arrivals 115/115. -/
theorem cell9_arrivals :
    iter 115 1766321938 = 1 ∧ iter 115 15896897441 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1766321938 ↔ P 15896897441 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 59, value 23366. -/
theorem cell9_meet : iter 59 1766321938 = iter 59 15896897441 := by
  decide +kernel
/-- Cell 10 at j = 2994: u = 163 + 2994*2048 = 6131875, B = 3531960082, arrivals 154/200. -/
theorem cell10_arrivals :
    iter 154 3531960082 = 1 ∧ iter 200 31787640737 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3531960082 ↔ P 31787640737 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 199, value 2. -/
theorem cell10_meet : iter 199 3531960082 = iter 199 31787640737 := by
  decide +kernel
/-- Cell 11 at j = 2994: u = 1187 + 2994*4096 = 12264611, B = 7064416018, arrivals 109/212. -/
theorem cell11_arrivals :
    iter 109 7064416018 = 1 ∧ iter 212 63579744161 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7064416018 ↔ P 63579744161 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7064416018 ≠ iter k 63579744161 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2994: u = 7331 + 2994*8192 = 24534179, B = 14131687186, arrivals 137/156. -/
theorem cell12_arrivals :
    iter 137 14131687186 = 1 ∧ iter 156 127185184673 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14131687186 ↔ P 127185184673 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14131687186 ≠ iter k 127185184673 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2994: u = 3235 + 2994*16384 = 49056931, B = 28256792338, arrivals 165/149. -/
theorem cell13_arrivals :
    iter 165 28256792338 = 1 ∧ iter 149 254311131041 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28256792338 ↔ P 254311131041 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 164, value 2. -/
theorem cell13_meet : iter 164 28256792338 = iter 164 254311131041 := by
  decide +kernel
/-- Cell 14 at j = 2994: u = 11427 + 2994*32768 = 98118819, B = 56516439826, arrivals 150/134. -/
theorem cell14_arrivals :
    iter 150 56516439826 = 1 ∧ iter 134 508647958433 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56516439826 ↔ P 508647958433 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 149, value 2. -/
theorem cell14_meet : iter 149 56516439826 = iter 149 508647958433 := by
  decide +kernel
/-- Cell 16 at j = 2994: u = 27811 + 2994*131072 = 392457379, B = 226055450386, arrivals 198/95. -/
theorem cell16_arrivals :
    iter 198 226055450386 = 1 ∧ iter 95 2034499053473 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 226055450386 ↔ P 2034499053473 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 226055450386 ≠ iter k 2034499053473 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2994: u = 224419 + 2994*262144 = 785083555, B = 452208127762, arrivals 161/142. -/
theorem cell17_arrivals :
    iter 161 452208127762 = 1 ∧ iter 142 4069873149857 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 452208127762 ↔ P 4069873149857 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 452208127762 ≠ iter k 4069873149857 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2994: u = 93347 + 2994*524288 = 1569811619, B = 904211492626, arrivals 265/138. -/
theorem cell18_arrivals :
    iter 265 904211492626 = 1 ∧ iter 138 8137903433633 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 904211492626 ↔ P 8137903433633 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 904211492626 ≠ iter k 8137903433633 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2994: u = 409824419 + 2994*452984832 = 1356646411427, B = 781428332982034, arrivals 289/227. -/
theorem cell28_arrivals :
    iter 289 781428332982034 = 1 ∧ iter 227 7032854996838305 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 781428332982034 ↔ P 7032854996838305 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 288, value 2. -/
theorem cell28_meet : iter 288 781428332982034 = iter 288 7032854996838305 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2994: [1, 5, 11, 12, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6898834 ≠ iter k 62089505 ∧
    iter k 110372626 ≠ iter k 993353633 ∧
    iter k 7064416018 ≠ iter k 63579744161 ∧
    iter k 14131687186 ≠ iter k 127185184673 ∧
    iter k 226055450386 ≠ iter k 2034499053473 ∧
    iter k 452208127762 ≠ iter k 4069873149857 ∧
    iter k 904211492626 ≠ iter k 8137903433633 :=
  ⟨cell1_never_meet k, cell5_never_meet k, cell11_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2994
