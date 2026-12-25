set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1525.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1525, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1525 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1525.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1525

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










/-- Cell 0 at j = 1525: u = 0 + 1525*2 = 3050, B = 1756882, arrivals 105/124. -/
theorem cell0_arrivals :
    iter 105 1756882 = 1 ∧ iter 124 15811937 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1756882 ↔ P 15811937 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1756882 ≠ iter k 15811937 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1525: u = 1 + 1525*4 = 6101, B = 3514258, arrivals 87/117. -/
theorem cell1_arrivals :
    iter 87 3514258 = 1 ∧ iter 117 31628321 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3514258 ↔ P 31628321 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 116, value 2. -/
theorem cell1_meet : iter 116 3514258 = iter 116 31628321 := by
  decide +kernel
/-- Cell 2 at j = 1525: u = 7 + 1525*8 = 12207, B = 7031314, arrivals 88/134. -/
theorem cell2_arrivals :
    iter 88 7031314 = 1 ∧ iter 134 63281825 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7031314 ↔ P 63281825 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 133, value 2. -/
theorem cell2_meet : iter 133 7031314 = iter 133 63281825 := by
  decide +kernel
/-- Cell 3 at j = 1525: u = 11 + 1525*16 = 24411, B = 14060818, arrivals 103/200. -/
theorem cell3_arrivals :
    iter 103 14060818 = 1 ∧ iter 200 126547361 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14060818 ↔ P 126547361 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 14060818 ≠ iter k 126547361 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1525: u = 19 + 1525*32 = 48819, B = 28119826, arrivals 90/136. -/
theorem cell4_arrivals :
    iter 90 28119826 = 1 ∧ iter 136 253078433 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28119826 ↔ P 253078433 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 135, value 2. -/
theorem cell4_meet : iter 135 28119826 = iter 135 253078433 := by
  decide +kernel
/-- Cell 5 at j = 1525: u = 3 + 1525*64 = 97603, B = 56219410, arrivals 129/129. -/
theorem cell5_arrivals :
    iter 129 56219410 = 1 ∧ iter 129 505974689 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56219410 ↔ P 505974689 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 22, value 7123304. -/
theorem cell5_meet : iter 22 56219410 = iter 22 505974689 := by
  decide +kernel
/-- Cell 6 at j = 1525: u = 99 + 1525*128 = 195299, B = 112492306, arrivals 92/92. -/
theorem cell6_arrivals :
    iter 92 112492306 = 1 ∧ iter 92 1012430753 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112492306 ↔ P 1012430753 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 68, value 236. -/
theorem cell6_meet : iter 68 112492306 = iter 68 1012430753 := by
  decide +kernel
/-- Cell 7 at j = 1525: u = 35 + 1525*256 = 390435, B = 224890642, arrivals 242/74. -/
theorem cell7_arrivals :
    iter 242 224890642 = 1 ∧ iter 74 2024015777 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 224890642 ↔ P 2024015777 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 241, value 2. -/
theorem cell7_meet : iter 241 224890642 = iter 241 2024015777 := by
  decide +kernel
/-- Cell 8 at j = 1525: u = 419 + 1525*512 = 781219, B = 449982226, arrivals 124/124. -/
theorem cell8_arrivals :
    iter 124 449982226 = 1 ∧ iter 124 4049840033 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 449982226 ↔ P 4049840033 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 23, value 28507592. -/
theorem cell8_meet : iter 23 449982226 = iter 23 4049840033 := by
  decide +kernel
/-- Cell 9 at j = 1525: u = 675 + 1525*1024 = 1562275, B = 899870482, arrivals 198/198. -/
theorem cell9_arrivals :
    iter 198 899870482 = 1 ∧ iter 198 8098834337 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 899870482 ↔ P 8098834337 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 25, value 42756923. -/
theorem cell9_meet : iter 25 899870482 = iter 25 8098834337 := by
  decide +kernel
/-- Cell 10 at j = 1525: u = 163 + 1525*2048 = 3123363, B = 1799057170, arrivals 77/110. -/
theorem cell10_arrivals :
    iter 77 1799057170 = 1 ∧ iter 110 16191514529 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1799057170 ↔ P 16191514529 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1799057170 ≠ iter k 16191514529 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1525: u = 1187 + 1525*4096 = 6247587, B = 3598610194, arrivals 97/208. -/
theorem cell11_arrivals :
    iter 97 3598610194 = 1 ∧ iter 208 32387491745 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3598610194 ↔ P 32387491745 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3598610194 ≠ iter k 32387491745 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1525: u = 7331 + 1525*8192 = 12500131, B = 7200075538, arrivals 117/144. -/
theorem cell12_arrivals :
    iter 117 7200075538 = 1 ∧ iter 144 64800679841 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7200075538 ↔ P 64800679841 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7200075538 ≠ iter k 64800679841 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1525: u = 3235 + 1525*16384 = 24988835, B = 14393569042, arrivals 137/137. -/
theorem cell13_arrivals :
    iter 137 14393569042 = 1 ∧ iter 137 129542121377 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14393569042 ↔ P 129542121377 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 31, value 32057984. -/
theorem cell13_meet : iter 31 14393569042 = iter 31 129542121377 := by
  decide +kernel
/-- Cell 14 at j = 1525: u = 11427 + 1525*32768 = 49982627, B = 28789993234, arrivals 203/222. -/
theorem cell14_arrivals :
    iter 203 28789993234 = 1 ∧ iter 222 259109939105 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28789993234 ↔ P 259109939105 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 28789993234 ≠ iter k 259109939105 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1525: u = 27811 + 1525*131072 = 199912611, B = 115149664018, arrivals 132/205. -/
theorem cell16_arrivals :
    iter 132 115149664018 = 1 ∧ iter 205 1036346976161 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115149664018 ↔ P 1036346976161 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 115149664018 ≠ iter k 1036346976161 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1525: u = 224419 + 1525*262144 = 399994019, B = 230396555026, arrivals 187/290. -/
theorem cell17_arrivals :
    iter 187 230396555026 = 1 ∧ iter 290 2073568995233 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 230396555026 ↔ P 2073568995233 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 230396555026 ≠ iter k 2073568995233 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1525: u = 93347 + 1525*524288 = 799632547, B = 460588347154, arrivals 150/118. -/
theorem cell18_arrivals :
    iter 150 460588347154 = 1 ∧ iter 118 4145295124385 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 460588347154 ↔ P 4145295124385 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 149, value 2. -/
theorem cell18_meet : iter 149 460588347154 = iter 149 4145295124385 := by
  decide +kernel
/-- Cell 28 at j = 1525: u = 409824419 + 1525*452984832 = 691211693219, B = 398137935294226, arrivals 212/239. -/
theorem cell28_arrivals :
    iter 212 398137935294226 = 1 ∧ iter 239 3583241417648033 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 398137935294226 ↔ P 3583241417648033 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 398137935294226 ≠ iter k 3583241417648033 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 1525: [0, 3, 10, 11, 12, 14, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1756882 ≠ iter k 15811937 ∧
    iter k 14060818 ≠ iter k 126547361 ∧
    iter k 1799057170 ≠ iter k 16191514529 ∧
    iter k 3598610194 ≠ iter k 32387491745 ∧
    iter k 7200075538 ≠ iter k 64800679841 ∧
    iter k 28789993234 ≠ iter k 259109939105 ∧
    iter k 115149664018 ≠ iter k 1036346976161 ∧
    iter k 230396555026 ≠ iter k 2073568995233 ∧
    iter k 398137935294226 ≠ iter k 3583241417648033 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1525
