set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2266.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2266, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2266 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2266.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2266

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










/-- Cell 0 at j = 2266: u = 0 + 2266*2 = 4532, B = 2610514, arrivals 153/142. -/
theorem cell0_arrivals :
    iter 153 2610514 = 1 ∧ iter 142 23494625 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2610514 ↔ P 23494625 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2610514 ≠ iter k 23494625 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2266: u = 1 + 2266*4 = 9065, B = 5221522, arrivals 124/116. -/
theorem cell1_arrivals :
    iter 124 5221522 = 1 ∧ iter 116 46993697 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5221522 ↔ P 46993697 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 123, value 2. -/
theorem cell1_meet : iter 123 5221522 = iter 123 46993697 := by
  decide +kernel
/-- Cell 2 at j = 2266: u = 7 + 2266*8 = 18135, B = 10445842, arrivals 87/106. -/
theorem cell2_arrivals :
    iter 87 10445842 = 1 ∧ iter 106 94012577 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10445842 ↔ P 94012577 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10445842 ≠ iter k 94012577 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2266: u = 11 + 2266*16 = 36267, B = 20889874, arrivals 107/107. -/
theorem cell3_arrivals :
    iter 107 20889874 = 1 ∧ iter 107 188008865 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20889874 ↔ P 188008865 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 34, value 1413254. -/
theorem cell3_meet : iter 34 20889874 = iter 34 188008865 := by
  decide +kernel
/-- Cell 4 at j = 2266: u = 19 + 2266*32 = 72531, B = 41777938, arrivals 146/135. -/
theorem cell4_arrivals :
    iter 146 41777938 = 1 ∧ iter 135 376001441 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41777938 ↔ P 376001441 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 41777938 ≠ iter k 376001441 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2266: u = 3 + 2266*64 = 145027, B = 83535634, arrivals 109/193. -/
theorem cell5_arrivals :
    iter 109 83535634 = 1 ∧ iter 193 751820705 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83535634 ↔ P 751820705 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 192, value 2. -/
theorem cell5_meet : iter 192 83535634 = iter 192 751820705 := by
  decide +kernel
/-- Cell 6 at j = 2266: u = 99 + 2266*128 = 290147, B = 167124754, arrivals 140/140. -/
theorem cell6_arrivals :
    iter 140 167124754 = 1 ∧ iter 140 1504122785 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 167124754 ↔ P 1504122785 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 30, value 6700097. -/
theorem cell6_meet : iter 30 167124754 = iter 30 1504122785 := by
  decide +kernel
/-- Cell 7 at j = 2266: u = 35 + 2266*256 = 580131, B = 334155538, arrivals 111/111. -/
theorem cell7_arrivals :
    iter 111 334155538 = 1 ∧ iter 111 3007399841 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 334155538 ↔ P 3007399841 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 34, value 22606472. -/
theorem cell7_meet : iter 34 334155538 = iter 34 3007399841 := by
  decide +kernel
/-- Cell 8 at j = 2266: u = 419 + 2266*512 = 1160611, B = 668512018, arrivals 215/112. -/
theorem cell8_arrivals :
    iter 215 668512018 = 1 ∧ iter 112 6016608161 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 668512018 ↔ P 6016608161 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 668512018 ≠ iter k 6016608161 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2266: u = 675 + 2266*1024 = 2321059, B = 1336930066, arrivals 151/254. -/
theorem cell9_arrivals :
    iter 151 1336930066 = 1 ∧ iter 254 12032370593 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1336930066 ↔ P 12032370593 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1336930066 ≠ iter k 12032370593 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2266: u = 163 + 2266*2048 = 4640931, B = 2673176338, arrivals 114/114. -/
theorem cell10_arrivals :
    iter 114 2673176338 = 1 ∧ iter 114 24058587041 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2673176338 ↔ P 24058587041 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 99, value 38. -/
theorem cell10_meet : iter 99 2673176338 = iter 99 24058587041 := by
  decide +kernel
/-- Cell 11 at j = 2266: u = 1187 + 2266*4096 = 9282723, B = 5346848530, arrivals 142/142. -/
theorem cell11_arrivals :
    iter 142 5346848530 = 1 ∧ iter 142 48121636769 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5346848530 ↔ P 48121636769 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 59, value 17187329. -/
theorem cell11_meet : iter 59 5346848530 = iter 59 48121636769 := by
  decide +kernel
/-- Cell 12 at j = 2266: u = 7331 + 2266*8192 = 18570403, B = 10696552210, arrivals 116/173. -/
theorem cell12_arrivals :
    iter 116 10696552210 = 1 ∧ iter 173 96268969889 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10696552210 ↔ P 96268969889 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10696552210 ≠ iter k 96268969889 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2266: u = 3235 + 2266*16384 = 37129379, B = 21386522386, arrivals 144/144. -/
theorem cell13_arrivals :
    iter 144 21386522386 = 1 ∧ iter 144 192478701473 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21386522386 ↔ P 192478701473 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 102, value 1010. -/
theorem cell13_meet : iter 102 21386522386 = iter 102 192478701473 := by
  decide +kernel
/-- Cell 14 at j = 2266: u = 11427 + 2266*32768 = 74263715, B = 42775899922, arrivals 145/148. -/
theorem cell14_arrivals :
    iter 145 42775899922 = 1 ∧ iter 148 384983099297 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42775899922 ↔ P 384983099297 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 42775899922 ≠ iter k 384983099297 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2266: u = 27811 + 2266*131072 = 297036963, B = 171093290770, arrivals 147/147. -/
theorem cell16_arrivals :
    iter 147 171093290770 = 1 ∧ iter 147 1539839616929 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 171093290770 ↔ P 1539839616929 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 88, value 60491. -/
theorem cell16_meet : iter 88 171093290770 = iter 88 1539839616929 := by
  decide +kernel
/-- Cell 17 at j = 2266: u = 224419 + 2266*262144 = 594242723, B = 342283808530, arrivals 151/151. -/
theorem cell17_arrivals :
    iter 151 342283808530 = 1 ∧ iter 151 3080554276769 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 342283808530 ↔ P 3080554276769 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 99, value 387686. -/
theorem cell17_meet : iter 99 342283808530 = iter 99 3080554276769 := by
  decide +kernel
/-- Cell 18 at j = 2266: u = 93347 + 2266*524288 = 1188129955, B = 684362854162, arrivals 236/233. -/
theorem cell18_arrivals :
    iter 236 684362854162 = 1 ∧ iter 233 6159265687457 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 684362854162 ↔ P 6159265687457 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 684362854162 ≠ iter k 6159265687457 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2266: u = 409824419 + 2266*452984832 = 1026873453731, B = 591479109349138, arrivals 127/211. -/
theorem cell28_arrivals :
    iter 127 591479109349138 = 1 ∧ iter 211 5323311984142241 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 591479109349138 ↔ P 5323311984142241 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 210, value 2. -/
theorem cell28_meet : iter 210 591479109349138 = iter 210 5323311984142241 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2266: [0, 2, 4, 8, 9, 12, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2610514 ≠ iter k 23494625 ∧
    iter k 10445842 ≠ iter k 94012577 ∧
    iter k 41777938 ≠ iter k 376001441 ∧
    iter k 668512018 ≠ iter k 6016608161 ∧
    iter k 1336930066 ≠ iter k 12032370593 ∧
    iter k 10696552210 ≠ iter k 96268969889 ∧
    iter k 42775899922 ≠ iter k 384983099297 ∧
    iter k 684362854162 ≠ iter k 6159265687457 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell8_never_meet k, cell9_never_meet k, cell12_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2266
