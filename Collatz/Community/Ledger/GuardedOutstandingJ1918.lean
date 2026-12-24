set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1918.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1918, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1918 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1918.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1918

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










/-- Cell 0 at j = 1918: u = 0 + 1918*2 = 3836, B = 2209618, arrivals 118/118. -/
theorem cell0_arrivals :
    iter 118 2209618 = 1 ∧ iter 118 19886561 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2209618 ↔ P 19886561 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 20, value 373295. -/
theorem cell0_meet : iter 20 2209618 = iter 20 19886561 := by
  decide +kernel
/-- Cell 1 at j = 1918: u = 1 + 1918*4 = 7673, B = 4419730, arrivals 119/138. -/
theorem cell1_arrivals :
    iter 119 4419730 = 1 ∧ iter 138 39777569 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4419730 ↔ P 39777569 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4419730 ≠ iter k 39777569 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1918: u = 7 + 1918*8 = 15351, B = 8842258, arrivals 82/204. -/
theorem cell2_arrivals :
    iter 82 8842258 = 1 ∧ iter 204 79580321 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8842258 ↔ P 79580321 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 203, value 2. -/
theorem cell2_meet : iter 203 8842258 = iter 203 79580321 := by
  decide +kernel
/-- Cell 3 at j = 1918: u = 11 + 1918*16 = 30699, B = 17682706, arrivals 102/186. -/
theorem cell3_arrivals :
    iter 102 17682706 = 1 ∧ iter 186 159144353 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17682706 ↔ P 159144353 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 185, value 2. -/
theorem cell3_meet : iter 185 17682706 = iter 185 159144353 := by
  decide +kernel
/-- Cell 4 at j = 1918: u = 19 + 1918*32 = 61395, B = 35363602, arrivals 160/187. -/
theorem cell4_arrivals :
    iter 160 35363602 = 1 ∧ iter 187 318272417 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35363602 ↔ P 318272417 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 35363602 ≠ iter k 318272417 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1918: u = 3 + 1918*64 = 122755, B = 70706962, arrivals 188/161. -/
theorem cell5_arrivals :
    iter 188 70706962 = 1 ∧ iter 161 636362657 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70706962 ↔ P 636362657 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 70706962 ≠ iter k 636362657 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1918: u = 99 + 1918*128 = 245603, B = 141467410, arrivals 105/105. -/
theorem cell6_arrivals :
    iter 105 141467410 = 1 ∧ iter 105 1273206689 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141467410 ↔ P 1273206689 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 42, value 9084620. -/
theorem cell6_meet : iter 42 141467410 = iter 42 1273206689 := by
  decide +kernel
/-- Cell 7 at j = 1918: u = 35 + 1918*256 = 491043, B = 282840850, arrivals 87/125. -/
theorem cell7_arrivals :
    iter 87 282840850 = 1 ∧ iter 125 2545567649 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 282840850 ↔ P 2545567649 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 124, value 2. -/
theorem cell7_meet : iter 124 282840850 = iter 124 2545567649 := by
  decide +kernel
/-- Cell 8 at j = 1918: u = 419 + 1918*512 = 982435, B = 565882642, arrivals 107/107. -/
theorem cell8_arrivals :
    iter 107 565882642 = 1 ∧ iter 107 5092943777 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 565882642 ↔ P 5092943777 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 63733682. -/
theorem cell8_meet : iter 19 565882642 = iter 19 5092943777 := by
  decide +kernel
/-- Cell 9 at j = 1918: u = 675 + 1918*1024 = 1964707, B = 1131671314, arrivals 165/108. -/
theorem cell9_arrivals :
    iter 165 1131671314 = 1 ∧ iter 108 10185041825 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1131671314 ↔ P 10185041825 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1131671314 ≠ iter k 10185041825 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1918: u = 163 + 1918*2048 = 3928227, B = 2262658834, arrivals 139/212. -/
theorem cell10_arrivals :
    iter 139 2262658834 = 1 ∧ iter 212 20363929505 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2262658834 ↔ P 20363929505 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2262658834 ≠ iter k 20363929505 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1918: u = 1187 + 1918*4096 = 7857315, B = 4525813522, arrivals 148/189. -/
theorem cell11_arrivals :
    iter 148 4525813522 = 1 ∧ iter 189 40732321697 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4525813522 ↔ P 40732321697 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4525813522 ≠ iter k 40732321697 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1918: u = 7331 + 1918*8192 = 15719587, B = 9054482194, arrivals 111/214. -/
theorem cell12_arrivals :
    iter 111 9054482194 = 1 ∧ iter 214 81490339745 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9054482194 ↔ P 81490339745 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9054482194 ≠ iter k 81490339745 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1918: u = 3235 + 1918*16384 = 31427747, B = 18102382354, arrivals 139/196. -/
theorem cell13_arrivals :
    iter 139 18102382354 = 1 ∧ iter 196 162921441185 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18102382354 ↔ P 162921441185 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 18102382354 ≠ iter k 162921441185 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1918: u = 11427 + 1918*32768 = 62860451, B = 36207619858, arrivals 208/208. -/
theorem cell14_arrivals :
    iter 208 36207619858 = 1 ∧ iter 208 325868578721 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36207619858 ↔ P 325868578721 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 56, value 3831725. -/
theorem cell14_meet : iter 56 36207619858 = iter 56 325868578721 := by
  decide +kernel
/-- Cell 16 at j = 1918: u = 27811 + 1918*131072 = 251423907, B = 144820170514, arrivals 142/142. -/
theorem cell16_arrivals :
    iter 142 144820170514 = 1 ∧ iter 142 1303381534625 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144820170514 ↔ P 1303381534625 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 85, value 1228835. -/
theorem cell16_meet : iter 85 144820170514 = iter 85 1303381534625 := by
  decide +kernel
/-- Cell 17 at j = 1918: u = 224419 + 1918*262144 = 503016611, B = 289737568018, arrivals 116/181. -/
theorem cell17_arrivals :
    iter 116 289737568018 = 1 ∧ iter 181 2607638112161 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 289737568018 ↔ P 2607638112161 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 289737568018 ≠ iter k 2607638112161 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1918: u = 93347 + 1918*524288 = 1005677731, B = 579270373138, arrivals 136/136. -/
theorem cell18_arrivals :
    iter 136 579270373138 = 1 ∧ iter 136 5213433358241 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 579270373138 ↔ P 5213433358241 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 54, value 27245384. -/
theorem cell18_meet : iter 54 579270373138 = iter 54 5213433358241 := by
  decide +kernel
/-- Cell 28 at j = 1918: u = 409824419 + 1918*452984832 = 869234732195, B = 500679205744402, arrivals 233/217. -/
theorem cell28_arrivals :
    iter 233 500679205744402 = 1 ∧ iter 217 4506112851699617 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 500679205744402 ↔ P 4506112851699617 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 232, value 2. -/
theorem cell28_meet : iter 232 500679205744402 = iter 232 4506112851699617 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 1918: [1, 4, 5, 9, 10, 11, 12, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4419730 ≠ iter k 39777569 ∧
    iter k 35363602 ≠ iter k 318272417 ∧
    iter k 70706962 ≠ iter k 636362657 ∧
    iter k 1131671314 ≠ iter k 10185041825 ∧
    iter k 2262658834 ≠ iter k 20363929505 ∧
    iter k 4525813522 ≠ iter k 40732321697 ∧
    iter k 9054482194 ≠ iter k 81490339745 ∧
    iter k 18102382354 ≠ iter k 162921441185 ∧
    iter k 289737568018 ≠ iter k 2607638112161 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1918
