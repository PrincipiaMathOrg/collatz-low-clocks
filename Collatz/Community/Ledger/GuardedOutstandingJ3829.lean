set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3829.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3829, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3829 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3829.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3829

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










/-- Cell 0 at j = 3829: u = 0 + 3829*2 = 7658, B = 4411090, arrivals 119/119. -/
theorem cell0_arrivals :
    iter 119 4411090 = 1 ∧ iter 119 39699809 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4411090 ↔ P 39699809 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 35, value 5528. -/
theorem cell0_meet : iter 35 4411090 = iter 35 39699809 := by
  decide +kernel
/-- Cell 1 at j = 3829: u = 1 + 3829*4 = 15317, B = 8822674, arrivals 112/166. -/
theorem cell1_arrivals :
    iter 112 8822674 = 1 ∧ iter 166 79404065 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8822674 ↔ P 79404065 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 165, value 2. -/
theorem cell1_meet : iter 165 8822674 = iter 165 79404065 := by
  decide +kernel
/-- Cell 2 at j = 3829: u = 7 + 3829*8 = 30639, B = 17648146, arrivals 140/243. -/
theorem cell2_arrivals :
    iter 140 17648146 = 1 ∧ iter 243 158833313 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17648146 ↔ P 158833313 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17648146 ≠ iter k 158833313 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3829: u = 11 + 3829*16 = 61275, B = 35294482, arrivals 84/160. -/
theorem cell3_arrivals :
    iter 84 35294482 = 1 ∧ iter 160 317650337 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35294482 ↔ P 317650337 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 159, value 2. -/
theorem cell3_meet : iter 159 35294482 = iter 159 317650337 := by
  decide +kernel
/-- Cell 4 at j = 3829: u = 19 + 3829*32 = 122547, B = 70587154, arrivals 207/169. -/
theorem cell4_arrivals :
    iter 207 70587154 = 1 ∧ iter 169 635284385 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70587154 ↔ P 635284385 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 206, value 2. -/
theorem cell4_meet : iter 206 70587154 = iter 206 635284385 := by
  decide +kernel
/-- Cell 5 at j = 3829: u = 3 + 3829*64 = 245059, B = 141154066, arrivals 181/181. -/
theorem cell5_arrivals :
    iter 181 141154066 = 1 ∧ iter 181 1270386593 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141154066 ↔ P 1270386593 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 86, value 48509. -/
theorem cell5_meet : iter 86 141154066 = iter 86 1270386593 := by
  decide +kernel
/-- Cell 6 at j = 3829: u = 99 + 3829*128 = 490211, B = 282361618, arrivals 117/106. -/
theorem cell6_arrivals :
    iter 117 282361618 = 1 ∧ iter 106 2541254561 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 282361618 ↔ P 2541254561 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 282361618 ≠ iter k 2541254561 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3829: u = 35 + 3829*256 = 980259, B = 564629266, arrivals 107/107. -/
theorem cell7_arrivals :
    iter 107 564629266 = 1 ∧ iter 107 5081663393 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 564629266 ↔ P 5081663393 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 92, value 38. -/
theorem cell7_meet : iter 92 564629266 = iter 92 5081663393 := by
  decide +kernel
/-- Cell 8 at j = 3829: u = 419 + 3829*512 = 1960867, B = 1129459474, arrivals 173/173. -/
theorem cell8_arrivals :
    iter 173 1129459474 = 1 ∧ iter 173 10165135265 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1129459474 ↔ P 10165135265 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 23, value 71554313. -/
theorem cell8_meet : iter 23 1129459474 = iter 23 10165135265 := by
  decide +kernel
/-- Cell 9 at j = 3829: u = 675 + 3829*1024 = 3921571, B = 2258824978, arrivals 109/109. -/
theorem cell9_arrivals :
    iter 109 2258824978 = 1 ∧ iter 109 20329424801 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2258824978 ↔ P 20329424801 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 87, value 533. -/
theorem cell9_meet : iter 87 2258824978 = iter 87 20329424801 := by
  decide +kernel
/-- Cell 10 at j = 3829: u = 163 + 3829*2048 = 7841955, B = 4516966162, arrivals 110/110. -/
theorem cell10_arrivals :
    iter 110 4516966162 = 1 ∧ iter 110 40652695457 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4516966162 ↔ P 40652695457 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 95, value 38. -/
theorem cell10_meet : iter 95 4516966162 = iter 95 40652695457 := by
  decide +kernel
/-- Cell 11 at j = 3829: u = 1187 + 3829*4096 = 15684771, B = 9034428178, arrivals 168/176. -/
theorem cell11_arrivals :
    iter 168 9034428178 = 1 ∧ iter 176 81309853601 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9034428178 ↔ P 81309853601 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 175, value 2. -/
theorem cell11_meet : iter 175 9034428178 = iter 175 81309853601 := by
  decide +kernel
/-- Cell 12 at j = 3829: u = 7331 + 3829*8192 = 31374499, B = 18071711506, arrivals 177/188. -/
theorem cell12_arrivals :
    iter 177 18071711506 = 1 ∧ iter 188 162645403553 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18071711506 ↔ P 162645403553 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18071711506 ≠ iter k 162645403553 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3829: u = 3235 + 3829*16384 = 62737571, B = 36136840978, arrivals 124/124. -/
theorem cell13_arrivals :
    iter 124 36136840978 = 1 ∧ iter 124 325231568801 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36136840978 ↔ P 325231568801 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 30, value 53657030. -/
theorem cell13_meet : iter 30 36136840978 = iter 30 325231568801 := by
  decide +kernel
/-- Cell 14 at j = 3829: u = 11427 + 3829*32768 = 125480099, B = 72276537106, arrivals 117/179. -/
theorem cell14_arrivals :
    iter 117 72276537106 = 1 ∧ iter 179 650488833953 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72276537106 ↔ P 650488833953 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 178, value 2. -/
theorem cell14_meet : iter 178 72276537106 = iter 178 650488833953 := by
  decide +kernel
/-- Cell 16 at j = 3829: u = 27811 + 3829*131072 = 501902499, B = 289095839506, arrivals 119/154. -/
theorem cell16_arrivals :
    iter 119 289095839506 = 1 ∧ iter 154 2601862555553 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 289095839506 ↔ P 2601862555553 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 289095839506 ≠ iter k 2601862555553 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3829: u = 224419 + 3829*262144 = 1003973795, B = 578288906002, arrivals 128/285. -/
theorem cell17_arrivals :
    iter 128 578288906002 = 1 ∧ iter 285 5204600154017 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 578288906002 ↔ P 5204600154017 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 578288906002 ≠ iter k 5204600154017 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3829: u = 93347 + 3829*524288 = 2007592099, B = 1156373049106, arrivals 118/202. -/
theorem cell18_arrivals :
    iter 118 1156373049106 = 1 ∧ iter 202 10407357441953 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1156373049106 ↔ P 10407357441953 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 201, value 2. -/
theorem cell18_meet : iter 201 1156373049106 = iter 201 10407357441953 := by
  decide +kernel
/-- Cell 28 at j = 3829: u = 409824419 + 3829*452984832 = 1734888746147, B = 999295917780754, arrivals 264/264. -/
theorem cell28_arrivals :
    iter 264 999295917780754 = 1 ∧ iter 264 8993663260026785 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 999295917780754 ↔ P 8993663260026785 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 41, value 58684798982. -/
theorem cell28_meet : iter 41 999295917780754 = iter 41 8993663260026785 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3829: [2, 6, 12, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 17648146 ≠ iter k 158833313 ∧
    iter k 282361618 ≠ iter k 2541254561 ∧
    iter k 18071711506 ≠ iter k 162645403553 ∧
    iter k 289095839506 ≠ iter k 2601862555553 ∧
    iter k 578288906002 ≠ iter k 5204600154017 :=
  ⟨cell2_never_meet k, cell6_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3829
