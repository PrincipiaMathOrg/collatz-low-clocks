set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3455.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3455, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3455 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3455.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3455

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










/-- Cell 0 at j = 3455: u = 0 + 3455*2 = 6910, B = 3980242, arrivals 122/103. -/
theorem cell0_arrivals :
    iter 122 3980242 = 1 ∧ iter 103 35822177 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3980242 ↔ P 35822177 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3980242 ≠ iter k 35822177 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3455: u = 1 + 3455*4 = 13821, B = 7960978, arrivals 115/115. -/
theorem cell1_arrivals :
    iter 115 7960978 = 1 ∧ iter 115 71648801 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7960978 ↔ P 71648801 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 39, value 454430. -/
theorem cell1_meet : iter 39 7960978 = iter 39 71648801 := by
  decide +kernel
/-- Cell 2 at j = 3455: u = 7 + 3455*8 = 27647, B = 15924754, arrivals 170/170. -/
theorem cell2_arrivals :
    iter 170 15924754 = 1 ∧ iter 170 143322785 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15924754 ↔ P 143322785 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 36, value 29927. -/
theorem cell2_meet : iter 36 15924754 = iter 36 143322785 := by
  decide +kernel
/-- Cell 3 at j = 3455: u = 11 + 3455*16 = 55291, B = 31847698, arrivals 144/114. -/
theorem cell3_arrivals :
    iter 144 31847698 = 1 ∧ iter 114 286629281 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31847698 ↔ P 286629281 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 143, value 2. -/
theorem cell3_meet : iter 143 31847698 = iter 143 286629281 := by
  decide +kernel
/-- Cell 4 at j = 3455: u = 19 + 3455*32 = 110579, B = 63693586, arrivals 126/115. -/
theorem cell4_arrivals :
    iter 126 63693586 = 1 ∧ iter 115 573242273 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63693586 ↔ P 573242273 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 63693586 ≠ iter k 573242273 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3455: u = 3 + 3455*64 = 221123, B = 127366930, arrivals 173/116. -/
theorem cell5_arrivals :
    iter 173 127366930 = 1 ∧ iter 116 1146302369 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127366930 ↔ P 1146302369 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 127366930 ≠ iter k 1146302369 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3455: u = 99 + 3455*128 = 442339, B = 254787346, arrivals 117/147. -/
theorem cell6_arrivals :
    iter 117 254787346 = 1 ∧ iter 147 2293086113 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 254787346 ↔ P 2293086113 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 146, value 2. -/
theorem cell6_meet : iter 146 254787346 = iter 146 2293086113 := by
  decide +kernel
/-- Cell 7 at j = 3455: u = 35 + 3455*256 = 884515, B = 509480722, arrivals 148/148. -/
theorem cell7_arrivals :
    iter 148 509480722 = 1 ∧ iter 148 4585326497 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 509480722 ↔ P 4585326497 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 114762602. -/
theorem cell7_meet : iter 18 509480722 = iter 18 4585326497 := by
  decide +kernel
/-- Cell 8 at j = 3455: u = 419 + 3455*512 = 1769379, B = 1019162386, arrivals 176/119. -/
theorem cell8_arrivals :
    iter 176 1019162386 = 1 ∧ iter 119 9172461473 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1019162386 ↔ P 9172461473 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1019162386 ≠ iter k 9172461473 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3455: u = 675 + 3455*1024 = 3538595, B = 2038230802, arrivals 123/120. -/
theorem cell9_arrivals :
    iter 123 2038230802 = 1 ∧ iter 120 18344077217 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2038230802 ↔ P 18344077217 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2038230802 ≠ iter k 18344077217 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3455: u = 163 + 3455*2048 = 7076003, B = 4075777810, arrivals 113/235. -/
theorem cell10_arrivals :
    iter 113 4075777810 = 1 ∧ iter 235 36682000289 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4075777810 ↔ P 36682000289 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 234, value 2. -/
theorem cell10_meet : iter 234 4075777810 = iter 234 36682000289 := by
  decide +kernel
/-- Cell 11 at j = 3455: u = 1187 + 3455*4096 = 14152867, B = 8152051474, arrivals 122/174. -/
theorem cell11_arrivals :
    iter 122 8152051474 = 1 ∧ iter 174 73368463265 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8152051474 ↔ P 73368463265 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 173, value 2. -/
theorem cell11_meet : iter 173 8152051474 = iter 173 73368463265 := by
  decide +kernel
/-- Cell 12 at j = 3455: u = 7331 + 3455*8192 = 28310691, B = 16306958098, arrivals 161/275. -/
theorem cell12_arrivals :
    iter 161 16306958098 = 1 ∧ iter 275 146762622881 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16306958098 ↔ P 146762622881 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 274, value 2. -/
theorem cell12_meet : iter 274 16306958098 = iter 274 146762622881 := by
  decide +kernel
/-- Cell 13 at j = 3455: u = 3235 + 3455*16384 = 56609955, B = 32607334162, arrivals 162/154. -/
theorem cell13_arrivals :
    iter 162 32607334162 = 1 ∧ iter 154 293466007457 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32607334162 ↔ P 293466007457 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 161, value 2. -/
theorem cell13_meet : iter 161 32607334162 = iter 161 293466007457 := by
  decide +kernel
/-- Cell 14 at j = 3455: u = 11427 + 3455*32768 = 113224867, B = 65217523474, arrivals 155/155. -/
theorem cell14_arrivals :
    iter 155 65217523474 = 1 ∧ iter 155 586957711265 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65217523474 ↔ P 586957711265 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 59, value 7764455. -/
theorem cell14_meet : iter 59 65217523474 = iter 59 586957711265 := by
  decide +kernel
/-- Cell 16 at j = 3455: u = 27811 + 3455*131072 = 452881571, B = 260859784978, arrivals 165/127. -/
theorem cell16_arrivals :
    iter 165 260859784978 = 1 ∧ iter 127 2347738064801 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 260859784978 ↔ P 2347738064801 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 164, value 2. -/
theorem cell16_meet : iter 164 260859784978 = iter 164 2347738064801 := by
  decide +kernel
/-- Cell 17 at j = 3455: u = 224419 + 3455*262144 = 905931939, B = 521816796946, arrivals 185/128. -/
theorem cell17_arrivals :
    iter 185 521816796946 = 1 ∧ iter 128 4696351172513 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 521816796946 ↔ P 4696351172513 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 521816796946 ≠ iter k 4696351172513 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3455: u = 93347 + 3455*524288 = 1811508387, B = 1043428830994, arrivals 129/186. -/
theorem cell18_arrivals :
    iter 129 1043428830994 = 1 ∧ iter 186 9390859478945 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1043428830994 ↔ P 9390859478945 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1043428830994 ≠ iter k 9390859478945 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3455: u = 409824419 + 3455*452984832 = 1565472418979, B = 901712113331986, arrivals 172/172. -/
theorem cell28_arrivals :
    iter 172 901712113331986 = 1 ∧ iter 172 8115409019987873 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 901712113331986 ↔ P 8115409019987873 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 87, value 7871654. -/
theorem cell28_meet : iter 87 901712113331986 = iter 87 8115409019987873 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3455: [0, 4, 5, 8, 9, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3980242 ≠ iter k 35822177 ∧
    iter k 63693586 ≠ iter k 573242273 ∧
    iter k 127366930 ≠ iter k 1146302369 ∧
    iter k 1019162386 ≠ iter k 9172461473 ∧
    iter k 2038230802 ≠ iter k 18344077217 ∧
    iter k 521816796946 ≠ iter k 4696351172513 ∧
    iter k 1043428830994 ≠ iter k 9390859478945 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell9_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3455
