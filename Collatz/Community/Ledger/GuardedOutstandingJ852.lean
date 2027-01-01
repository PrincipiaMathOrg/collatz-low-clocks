set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 852.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 852, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 852 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 852.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ852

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










/-- Cell 0 at j = 852: u = 0 + 852*2 = 1704, B = 981586, arrivals 55/120. -/
theorem cell0_arrivals :
    iter 55 981586 = 1 ∧ iter 120 8834273 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 981586 ↔ P 8834273 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 981586 ≠ iter k 8834273 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 852: u = 1 + 852*4 = 3409, B = 1963666, arrivals 121/121. -/
theorem cell1_arrivals :
    iter 121 1963666 = 1 ∧ iter 121 17672993 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1963666 ↔ P 17672993 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 75, value 5690. -/
theorem cell1_meet : iter 75 1963666 = iter 75 17672993 := by
  decide +kernel
/-- Cell 2 at j = 852: u = 7 + 852*8 = 6823, B = 3930130, arrivals 84/84. -/
theorem cell2_arrivals :
    iter 84 3930130 = 1 ∧ iter 84 35371169 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3930130 ↔ P 35371169 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 32, value 354512. -/
theorem cell2_meet : iter 32 3930130 = iter 32 35371169 := by
  decide +kernel
/-- Cell 3 at j = 852: u = 11 + 852*16 = 13643, B = 7858450, arrivals 207/207. -/
theorem cell3_arrivals :
    iter 207 7858450 = 1 ∧ iter 207 70726049 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7858450 ↔ P 70726049 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 122, value 1235. -/
theorem cell3_meet : iter 122 7858450 = iter 122 70726049 := by
  decide +kernel
/-- Cell 4 at j = 852: u = 19 + 852*32 = 27283, B = 15715090, arrivals 59/200. -/
theorem cell4_arrivals :
    iter 59 15715090 = 1 ∧ iter 200 141435809 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15715090 ↔ P 141435809 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 15715090 ≠ iter k 141435809 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 852: u = 3 + 852*64 = 54531, B = 31409938, arrivals 190/71. -/
theorem cell5_arrivals :
    iter 190 31409938 = 1 ∧ iter 71 282689441 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31409938 ↔ P 282689441 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 31409938 ≠ iter k 282689441 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 852: u = 99 + 852*128 = 109155, B = 62873362, arrivals 126/137. -/
theorem cell6_arrivals :
    iter 126 62873362 = 1 ∧ iter 137 565860257 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62873362 ↔ P 565860257 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 62873362 ≠ iter k 565860257 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 852: u = 35 + 852*256 = 218147, B = 125652754, arrivals 73/73. -/
theorem cell7_arrivals :
    iter 73 125652754 = 1 ∧ iter 73 1130874785 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125652754 ↔ P 1130874785 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 12579464. -/
theorem cell7_meet : iter 16 125652754 = iter 16 1130874785 := by
  decide +kernel
/-- Cell 8 at j = 852: u = 419 + 852*512 = 436643, B = 251506450, arrivals 193/193. -/
theorem cell8_arrivals :
    iter 193 251506450 = 1 ∧ iter 193 2263558049 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 251506450 ↔ P 2263558049 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 35, value 945281. -/
theorem cell8_meet : iter 35 251506450 = iter 35 2263558049 := by
  decide +kernel
/-- Cell 9 at j = 852: u = 675 + 852*1024 = 873123, B = 502918930, arrivals 148/110. -/
theorem cell9_arrivals :
    iter 148 502918930 = 1 ∧ iter 110 4526270369 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 502918930 ↔ P 4526270369 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 147, value 2. -/
theorem cell9_meet : iter 147 502918930 = iter 147 4526270369 := by
  decide +kernel
/-- Cell 10 at j = 852: u = 163 + 852*2048 = 1745059, B = 1005154066, arrivals 195/168. -/
theorem cell10_arrivals :
    iter 195 1005154066 = 1 ∧ iter 168 9046386593 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1005154066 ↔ P 9046386593 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1005154066 ≠ iter k 9046386593 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 852: u = 1187 + 852*4096 = 3490979, B = 2010803986, arrivals 112/139. -/
theorem cell11_arrivals :
    iter 112 2010803986 = 1 ∧ iter 139 18097235873 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2010803986 ↔ P 18097235873 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2010803986 ≠ iter k 18097235873 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 852: u = 7331 + 852*8192 = 6986915, B = 4024463122, arrivals 170/143. -/
theorem cell12_arrivals :
    iter 170 4024463122 = 1 ∧ iter 143 36220168097 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4024463122 ↔ P 36220168097 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4024463122 ≠ iter k 36220168097 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 852: u = 3235 + 852*16384 = 13962403, B = 8042344210, arrivals 144/144. -/
theorem cell13_arrivals :
    iter 144 8042344210 = 1 ∧ iter 144 72381097889 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8042344210 ↔ P 72381097889 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 68, value 454430. -/
theorem cell13_meet : iter 68 8042344210 = iter 68 72381097889 := by
  decide +kernel
/-- Cell 14 at j = 852: u = 11427 + 852*32768 = 27929763, B = 16087543570, arrivals 172/180. -/
theorem cell14_arrivals :
    iter 172 16087543570 = 1 ∧ iter 180 144787892129 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16087543570 ↔ P 144787892129 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 179, value 2. -/
theorem cell14_meet : iter 179 16087543570 = iter 179 144787892129 := by
  decide +kernel
/-- Cell 16 at j = 852: u = 27811 + 852*131072 = 111701155, B = 64339865362, arrivals 174/174. -/
theorem cell16_arrivals :
    iter 174 64339865362 = 1 ∧ iter 174 579058788257 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64339865362 ↔ P 579058788257 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 89, value 24874391. -/
theorem cell16_meet : iter 89 64339865362 = iter 89 579058788257 := by
  decide +kernel
/-- Cell 17 at j = 852: u = 224419 + 852*262144 = 223571107, B = 128776957714, arrivals 156/221. -/
theorem cell17_arrivals :
    iter 156 128776957714 = 1 ∧ iter 221 1158992619425 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128776957714 ↔ P 1158992619425 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 128776957714 ≠ iter k 1158992619425 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 852: u = 93347 + 852*524288 = 446786723, B = 257349152530, arrivals 176/146. -/
theorem cell18_arrivals :
    iter 176 257349152530 = 1 ∧ iter 146 2316142372769 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 257349152530 ↔ P 2316142372769 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 175, value 2. -/
theorem cell18_meet : iter 175 257349152530 = iter 175 2316142372769 := by
  decide +kernel
/-- Cell 28 at j = 852: u = 409824419 + 852*452984832 = 386352901283, B = 222539271139090, arrivals 227/227. -/
theorem cell28_arrivals :
    iter 227 222539271139090 = 1 ∧ iter 227 2002853440251809 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 222539271139090 ↔ P 2002853440251809 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 42, value 176429798381. -/
theorem cell28_meet : iter 42 222539271139090 = iter 42 2002853440251809 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 852: [0, 4, 5, 6, 10, 11, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 981586 ≠ iter k 8834273 ∧
    iter k 15715090 ≠ iter k 141435809 ∧
    iter k 31409938 ≠ iter k 282689441 ∧
    iter k 62873362 ≠ iter k 565860257 ∧
    iter k 1005154066 ≠ iter k 9046386593 ∧
    iter k 2010803986 ≠ iter k 18097235873 ∧
    iter k 4024463122 ≠ iter k 36220168097 ∧
    iter k 128776957714 ≠ iter k 1158992619425 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ852
