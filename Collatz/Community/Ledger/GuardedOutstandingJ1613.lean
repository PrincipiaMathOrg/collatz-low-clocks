set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1613.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1613, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1613 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1613.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1613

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










/-- Cell 0 at j = 1613: u = 0 + 1613*2 = 3226, B = 1858258, arrivals 94/124. -/
theorem cell0_arrivals :
    iter 94 1858258 = 1 ∧ iter 124 16724321 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1858258 ↔ P 16724321 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 123, value 2. -/
theorem cell0_meet : iter 123 1858258 = iter 123 16724321 := by
  decide +kernel
/-- Cell 1 at j = 1613: u = 1 + 1613*4 = 6453, B = 3717010, arrivals 57/179. -/
theorem cell1_arrivals :
    iter 57 3717010 = 1 ∧ iter 179 33453089 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3717010 ↔ P 33453089 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 178, value 2. -/
theorem cell1_meet : iter 178 3717010 = iter 178 33453089 := by
  decide +kernel
/-- Cell 2 at j = 1613: u = 7 + 1613*8 = 12911, B = 7436818, arrivals 96/96. -/
theorem cell2_arrivals :
    iter 96 7436818 = 1 ∧ iter 96 66931361 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7436818 ↔ P 66931361 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 74, value 533. -/
theorem cell2_meet : iter 74 7436818 = iter 74 66931361 := by
  decide +kernel
/-- Cell 3 at j = 1613: u = 11 + 1613*16 = 25819, B = 14871826, arrivals 154/154. -/
theorem cell3_arrivals :
    iter 154 14871826 = 1 ∧ iter 154 133846433 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14871826 ↔ P 133846433 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 80, value 12116. -/
theorem cell3_meet : iter 80 14871826 = iter 80 133846433 := by
  decide +kernel
/-- Cell 4 at j = 1613: u = 19 + 1613*32 = 51635, B = 29741842, arrivals 136/136. -/
theorem cell4_arrivals :
    iter 136 29741842 = 1 ∧ iter 136 267676577 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29741842 ↔ P 267676577 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 32, value 298091. -/
theorem cell4_meet : iter 32 29741842 = iter 32 267676577 := by
  decide +kernel
/-- Cell 5 at j = 1613: u = 3 + 1613*64 = 103235, B = 59463442, arrivals 183/183. -/
theorem cell5_arrivals :
    iter 183 59463442 = 1 ∧ iter 183 535170977 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59463442 ↔ P 535170977 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 101, value 331418. -/
theorem cell5_meet : iter 101 59463442 = iter 101 535170977 := by
  decide +kernel
/-- Cell 6 at j = 1613: u = 99 + 1613*128 = 206563, B = 118980370, arrivals 203/184. -/
theorem cell6_arrivals :
    iter 203 118980370 = 1 ∧ iter 184 1070823329 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118980370 ↔ P 1070823329 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 118980370 ≠ iter k 1070823329 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1613: u = 35 + 1613*256 = 412963, B = 237866770, arrivals 185/139. -/
theorem cell7_arrivals :
    iter 185 237866770 = 1 ∧ iter 139 2140800929 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 237866770 ↔ P 2140800929 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 184, value 2. -/
theorem cell7_meet : iter 184 237866770 = iter 184 2140800929 := by
  decide +kernel
/-- Cell 8 at j = 1613: u = 419 + 1613*512 = 826275, B = 475934482, arrivals 140/129. -/
theorem cell8_arrivals :
    iter 140 475934482 = 1 ∧ iter 129 4283410337 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 475934482 ↔ P 4283410337 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 475934482 ≠ iter k 4283410337 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1613: u = 675 + 1613*1024 = 1652387, B = 951774994, arrivals 141/206. -/
theorem cell9_arrivals :
    iter 141 951774994 = 1 ∧ iter 206 8565974945 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 951774994 ↔ P 8565974945 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 951774994 ≠ iter k 8565974945 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1613: u = 163 + 1613*2048 = 3303587, B = 1902866194, arrivals 134/134. -/
theorem cell10_arrivals :
    iter 134 1902866194 = 1 ∧ iter 134 17125795745 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1902866194 ↔ P 17125795745 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 36, value 32183426. -/
theorem cell10_meet : iter 36 1902866194 = iter 36 17125795745 := by
  decide +kernel
/-- Cell 11 at j = 1613: u = 1187 + 1613*4096 = 6608035, B = 3806228242, arrivals 105/162. -/
theorem cell11_arrivals :
    iter 105 3806228242 = 1 ∧ iter 162 34256054177 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3806228242 ↔ P 34256054177 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3806228242 ≠ iter k 34256054177 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1613: u = 7331 + 1613*8192 = 13221027, B = 7615311634, arrivals 209/136. -/
theorem cell12_arrivals :
    iter 209 7615311634 = 1 ∧ iter 136 68537804705 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7615311634 ↔ P 68537804705 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7615311634 ≠ iter k 68537804705 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1613: u = 3235 + 1613*16384 = 26430627, B = 15224041234, arrivals 107/134. -/
theorem cell13_arrivals :
    iter 107 15224041234 = 1 ∧ iter 134 137016371105 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15224041234 ↔ P 137016371105 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 15224041234 ≠ iter k 137016371105 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1613: u = 11427 + 1613*32768 = 52866211, B = 30450937618, arrivals 192/135. -/
theorem cell14_arrivals :
    iter 192 30450937618 = 1 ∧ iter 135 274058438561 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30450937618 ↔ P 274058438561 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 30450937618 ≠ iter k 274058438561 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1613: u = 27811 + 1613*131072 = 211446947, B = 121793441554, arrivals 110/110. -/
theorem cell16_arrivals :
    iter 110 121793441554 = 1 ∧ iter 110 1096140973985 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121793441554 ↔ P 1096140973985 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 80, value 5042. -/
theorem cell16_meet : iter 80 121793441554 = iter 80 1096140973985 := by
  decide +kernel
/-- Cell 17 at j = 1613: u = 224419 + 1613*262144 = 423062691, B = 243684110098, arrivals 141/141. -/
theorem cell17_arrivals :
    iter 141 243684110098 = 1 ∧ iter 141 2193156990881 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 243684110098 ↔ P 2193156990881 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 49, value 13583918. -/
theorem cell17_meet : iter 49 243684110098 = iter 49 2193156990881 := by
  decide +kernel
/-- Cell 18 at j = 1613: u = 93347 + 1613*524288 = 845769891, B = 487163457298, arrivals 196/196. -/
theorem cell18_arrivals :
    iter 196 487163457298 = 1 ∧ iter 196 4384471115681 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 487163457298 ↔ P 4384471115681 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 107, value 523766. -/
theorem cell18_meet : iter 107 487163457298 = iter 107 4384471115681 := by
  decide +kernel
/-- Cell 28 at j = 1613: u = 409824419 + 1613*452984832 = 731074358435, B = 421098830458642, arrivals 201/201. -/
theorem cell28_arrivals :
    iter 201 421098830458642 = 1 ∧ iter 201 3789889474127777 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 421098830458642 ↔ P 3789889474127777 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 183, value 101. -/
theorem cell28_meet : iter 183 421098830458642 = iter 183 3789889474127777 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1613: [6, 8, 9, 11, 12, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 118980370 ≠ iter k 1070823329 ∧
    iter k 475934482 ≠ iter k 4283410337 ∧
    iter k 951774994 ≠ iter k 8565974945 ∧
    iter k 3806228242 ≠ iter k 34256054177 ∧
    iter k 7615311634 ≠ iter k 68537804705 ∧
    iter k 15224041234 ≠ iter k 137016371105 ∧
    iter k 30450937618 ≠ iter k 274058438561 :=
  ⟨cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ1613
