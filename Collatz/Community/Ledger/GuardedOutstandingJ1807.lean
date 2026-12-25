set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1807.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1807, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1807 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1807.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1807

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










/-- Cell 0 at j = 1807: u = 0 + 1807*2 = 3614, B = 2081746, arrivals 72/194. -/
theorem cell0_arrivals :
    iter 72 2081746 = 1 ∧ iter 194 18735713 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2081746 ↔ P 18735713 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 193, value 2. -/
theorem cell0_meet : iter 193 2081746 = iter 193 18735713 := by
  decide +kernel
/-- Cell 1 at j = 1807: u = 1 + 1807*4 = 7229, B = 4163986, arrivals 138/92. -/
theorem cell1_arrivals :
    iter 138 4163986 = 1 ∧ iter 92 37475873 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4163986 ↔ P 37475873 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 137, value 2. -/
theorem cell1_meet : iter 137 4163986 = iter 137 37475873 := by
  decide +kernel
/-- Cell 2 at j = 1807: u = 7 + 1807*8 = 14463, B = 8330770, arrivals 139/107. -/
theorem cell2_arrivals :
    iter 139 8330770 = 1 ∧ iter 107 74976929 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8330770 ↔ P 74976929 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 138, value 2. -/
theorem cell2_meet : iter 138 8330770 = iter 138 74976929 := by
  decide +kernel
/-- Cell 3 at j = 1807: u = 11 + 1807*16 = 28923, B = 16659730, arrivals 75/75. -/
theorem cell3_arrivals :
    iter 75 16659730 = 1 ∧ iter 75 149937569 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16659730 ↔ P 149937569 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 28, value 98948. -/
theorem cell3_meet : iter 28 16659730 = iter 28 149937569 := by
  decide +kernel
/-- Cell 4 at j = 1807: u = 19 + 1807*32 = 57843, B = 33317650, arrivals 114/125. -/
theorem cell4_arrivals :
    iter 114 33317650 = 1 ∧ iter 125 299858849 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33317650 ↔ P 299858849 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 33317650 ≠ iter k 299858849 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1807: u = 3 + 1807*64 = 115651, B = 66615058, arrivals 99/134. -/
theorem cell5_arrivals :
    iter 99 66615058 = 1 ∧ iter 134 599535521 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66615058 ↔ P 599535521 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 66615058 ≠ iter k 599535521 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1807: u = 99 + 1807*128 = 231395, B = 133283602, arrivals 97/78. -/
theorem cell6_arrivals :
    iter 97 133283602 = 1 ∧ iter 78 1199552417 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133283602 ↔ P 1199552417 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 133283602 ≠ iter k 1199552417 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1807: u = 35 + 1807*256 = 462627, B = 266473234, arrivals 144/144. -/
theorem cell7_arrivals :
    iter 144 266473234 = 1 ∧ iter 144 2398259105 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 266473234 ↔ P 2398259105 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 60024179. -/
theorem cell7_meet : iter 18 266473234 = iter 18 2398259105 := by
  decide +kernel
/-- Cell 8 at j = 1807: u = 419 + 1807*512 = 925603, B = 533147410, arrivals 118/118. -/
theorem cell8_arrivals :
    iter 118 533147410 = 1 ∧ iter 118 4798326689 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 533147410 ↔ P 4798326689 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 45, value 475517. -/
theorem cell8_meet : iter 45 533147410 = iter 45 4798326689 := by
  decide +kernel
/-- Cell 9 at j = 1807: u = 675 + 1807*1024 = 1851043, B = 1066200850, arrivals 146/130. -/
theorem cell9_arrivals :
    iter 146 1066200850 = 1 ∧ iter 130 9595807649 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1066200850 ↔ P 9595807649 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 145, value 2. -/
theorem cell9_meet : iter 145 1066200850 = iter 145 9595807649 := by
  decide +kernel
/-- Cell 10 at j = 1807: u = 163 + 1807*2048 = 3700899, B = 2131717906, arrivals 250/307. -/
theorem cell10_arrivals :
    iter 250 2131717906 = 1 ∧ iter 307 19185461153 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2131717906 ↔ P 19185461153 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2131717906 ≠ iter k 19185461153 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1807: u = 1187 + 1807*4096 = 7402659, B = 4263931666, arrivals 205/205. -/
theorem cell11_arrivals :
    iter 205 4263931666 = 1 ∧ iter 205 38375384993 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4263931666 ↔ P 38375384993 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 37, value 4006469. -/
theorem cell11_meet : iter 37 4263931666 = iter 37 38375384993 := by
  decide +kernel
/-- Cell 12 at j = 1807: u = 7331 + 1807*8192 = 14810275, B = 8530718482, arrivals 117/168. -/
theorem cell12_arrivals :
    iter 117 8530718482 = 1 ∧ iter 168 76776466337 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8530718482 ↔ P 76776466337 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8530718482 ≠ iter k 76776466337 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1807: u = 3235 + 1807*16384 = 29609123, B = 17054854930, arrivals 150/245. -/
theorem cell13_arrivals :
    iter 150 17054854930 = 1 ∧ iter 245 153493694369 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17054854930 ↔ P 153493694369 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 17054854930 ≠ iter k 153493694369 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1807: u = 11427 + 1807*32768 = 59223203, B = 34112565010, arrivals 135/151. -/
theorem cell14_arrivals :
    iter 135 34112565010 = 1 ∧ iter 151 307013085089 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34112565010 ↔ P 307013085089 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 150, value 2. -/
theorem cell14_meet : iter 150 34112565010 = iter 150 307013085089 := by
  decide +kernel
/-- Cell 16 at j = 1807: u = 27811 + 1807*131072 = 236874915, B = 136439951122, arrivals 121/175. -/
theorem cell16_arrivals :
    iter 121 136439951122 = 1 ∧ iter 175 1227959560097 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136439951122 ↔ P 1227959560097 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 174, value 2. -/
theorem cell16_meet : iter 174 136439951122 = iter 174 1227959560097 := by
  decide +kernel
/-- Cell 17 at j = 1807: u = 224419 + 1807*262144 = 473918627, B = 272977129234, arrivals 122/184. -/
theorem cell17_arrivals :
    iter 122 272977129234 = 1 ∧ iter 184 2456794163105 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 272977129234 ↔ P 2456794163105 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 183, value 2. -/
theorem cell17_meet : iter 183 272977129234 = iter 183 2456794163105 := by
  decide +kernel
/-- Cell 18 at j = 1807: u = 93347 + 1807*524288 = 947481763, B = 545749495570, arrivals 250/220. -/
theorem cell18_arrivals :
    iter 250 545749495570 = 1 ∧ iter 220 4911745460129 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 545749495570 ↔ P 4911745460129 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 249, value 2. -/
theorem cell18_meet : iter 249 545749495570 = iter 249 4911745460129 := by
  decide +kernel
/-- Cell 28 at j = 1807: u = 409824419 + 1807*452984832 = 818953415843, B = 471717167525650, arrivals 128/179. -/
theorem cell28_arrivals :
    iter 128 471717167525650 = 1 ∧ iter 179 4245454507730849 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 471717167525650 ↔ P 4245454507730849 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 471717167525650 ≠ iter k 4245454507730849 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 1807: [4, 5, 6, 10, 12, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 33317650 ≠ iter k 299858849 ∧
    iter k 66615058 ≠ iter k 599535521 ∧
    iter k 133283602 ≠ iter k 1199552417 ∧
    iter k 2131717906 ≠ iter k 19185461153 ∧
    iter k 8530718482 ≠ iter k 76776466337 ∧
    iter k 17054854930 ≠ iter k 153493694369 ∧
    iter k 471717167525650 ≠ iter k 4245454507730849 :=
  ⟨cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1807
