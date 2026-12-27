set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2947.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2947, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2947 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2947.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2947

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










/-- Cell 0 at j = 2947: u = 0 + 2947*2 = 5894, B = 3395026, arrivals 90/109. -/
theorem cell0_arrivals :
    iter 90 3395026 = 1 ∧ iter 109 30555233 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3395026 ↔ P 30555233 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3395026 ≠ iter k 30555233 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2947: u = 1 + 2947*4 = 11789, B = 6790546, arrivals 107/145. -/
theorem cell1_arrivals :
    iter 107 6790546 = 1 ∧ iter 145 61114913 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6790546 ↔ P 61114913 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 144, value 2. -/
theorem cell1_meet : iter 144 6790546 = iter 144 61114913 := by
  decide +kernel
/-- Cell 2 at j = 2947: u = 7 + 2947*8 = 23583, B = 13583890, arrivals 165/165. -/
theorem cell2_arrivals :
    iter 165 13583890 = 1 ∧ iter 165 122255009 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13583890 ↔ P 122255009 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 39, value 775394. -/
theorem cell2_meet : iter 39 13583890 = iter 39 122255009 := by
  decide +kernel
/-- Cell 3 at j = 2947: u = 11 + 2947*16 = 47163, B = 27165970, arrivals 147/147. -/
theorem cell3_arrivals :
    iter 147 27165970 = 1 ∧ iter 147 244493729 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27165970 ↔ P 244493729 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 58, value 19406. -/
theorem cell3_meet : iter 58 27165970 = iter 58 244493729 := by
  decide +kernel
/-- Cell 4 at j = 2947: u = 19 + 2947*32 = 94323, B = 54330130, arrivals 148/148. -/
theorem cell4_arrivals :
    iter 148 54330130 = 1 ∧ iter 148 488971169 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54330130 ↔ P 488971169 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 85, value 4151. -/
theorem cell4_meet : iter 85 54330130 = iter 85 488971169 := by
  decide +kernel
/-- Cell 5 at j = 2947: u = 3 + 2947*64 = 188611, B = 108640018, arrivals 111/252. -/
theorem cell5_arrivals :
    iter 111 108640018 = 1 ∧ iter 252 977760161 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108640018 ↔ P 977760161 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 108640018 ≠ iter k 977760161 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2947: u = 99 + 2947*128 = 377315, B = 217333522, arrivals 169/150. -/
theorem cell6_arrivals :
    iter 169 217333522 = 1 ∧ iter 150 1956001697 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 217333522 ↔ P 1956001697 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 217333522 ≠ iter k 1956001697 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2947: u = 35 + 2947*256 = 754467, B = 434573074, arrivals 189/97. -/
theorem cell7_arrivals :
    iter 189 434573074 = 1 ∧ iter 97 3911157665 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 434573074 ↔ P 3911157665 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 188, value 2. -/
theorem cell7_meet : iter 188 434573074 = iter 188 3911157665 := by
  decide +kernel
/-- Cell 8 at j = 2947: u = 419 + 2947*512 = 1509283, B = 869347090, arrivals 152/179. -/
theorem cell8_arrivals :
    iter 152 869347090 = 1 ∧ iter 179 7824123809 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 869347090 ↔ P 7824123809 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 869347090 ≠ iter k 7824123809 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2947: u = 675 + 2947*1024 = 3018403, B = 1738600210, arrivals 153/210. -/
theorem cell9_arrivals :
    iter 153 1738600210 = 1 ∧ iter 210 15647401889 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1738600210 ↔ P 15647401889 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1738600210 ≠ iter k 15647401889 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2947: u = 163 + 2947*2048 = 6035619, B = 3476516626, arrivals 100/154. -/
theorem cell10_arrivals :
    iter 100 3476516626 = 1 ∧ iter 154 31288649633 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3476516626 ↔ P 31288649633 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 153, value 2. -/
theorem cell10_meet : iter 153 3476516626 = iter 153 31288649633 := by
  decide +kernel
/-- Cell 11 at j = 2947: u = 1187 + 2947*4096 = 12072099, B = 6953529106, arrivals 193/212. -/
theorem cell11_arrivals :
    iter 193 6953529106 = 1 ∧ iter 212 62581761953 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6953529106 ↔ P 62581761953 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6953529106 ≠ iter k 62581761953 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2947: u = 7331 + 2947*8192 = 24149155, B = 13909913362, arrivals 175/183. -/
theorem cell12_arrivals :
    iter 175 13909913362 = 1 ∧ iter 183 125189220257 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13909913362 ↔ P 125189220257 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 182, value 2. -/
theorem cell12_meet : iter 182 13909913362 = iter 182 125189220257 := by
  decide +kernel
/-- Cell 13 at j = 2947: u = 3235 + 2947*16384 = 48286883, B = 27813244690, arrivals 222/157. -/
theorem cell13_arrivals :
    iter 222 27813244690 = 1 ∧ iter 157 250319202209 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27813244690 ↔ P 250319202209 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 27813244690 ≠ iter k 250319202209 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2947: u = 11427 + 2947*32768 = 96578723, B = 55629344530, arrivals 120/169. -/
theorem cell14_arrivals :
    iter 120 55629344530 = 1 ∧ iter 169 500664100769 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55629344530 ↔ P 500664100769 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 55629344530 ≠ iter k 500664100769 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2947: u = 27811 + 2947*131072 = 386296995, B = 222507069202, arrivals 187/263. -/
theorem cell16_arrivals :
    iter 187 222507069202 = 1 ∧ iter 263 2002563622817 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 222507069202 ↔ P 2002563622817 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 262, value 2. -/
theorem cell16_meet : iter 262 222507069202 = iter 262 2002563622817 := by
  decide +kernel
/-- Cell 17 at j = 2947: u = 224419 + 2947*262144 = 772762787, B = 445111365394, arrivals 126/240. -/
theorem cell17_arrivals :
    iter 126 445111365394 = 1 ∧ iter 240 4006002288545 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 445111365394 ↔ P 4006002288545 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 239, value 2. -/
theorem cell17_meet : iter 239 445111365394 = iter 239 4006002288545 := by
  decide +kernel
/-- Cell 18 at j = 2947: u = 93347 + 2947*524288 = 1545170083, B = 890017967890, arrivals 108/265. -/
theorem cell18_arrivals :
    iter 108 890017967890 = 1 ∧ iter 265 8010161711009 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 890017967890 ↔ P 8010161711009 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 890017967890 ≠ iter k 8010161711009 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2947: u = 409824419 + 2947*452984832 = 1335356124323, B = 769165127610130, arrivals 346/316. -/
theorem cell28_arrivals :
    iter 346 769165127610130 = 1 ∧ iter 316 6922486148491169 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 769165127610130 ↔ P 6922486148491169 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 345, value 2. -/
theorem cell28_meet : iter 345 769165127610130 = iter 345 6922486148491169 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 2947: [0, 5, 6, 8, 9, 11, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3395026 ≠ iter k 30555233 ∧
    iter k 108640018 ≠ iter k 977760161 ∧
    iter k 217333522 ≠ iter k 1956001697 ∧
    iter k 869347090 ≠ iter k 7824123809 ∧
    iter k 1738600210 ≠ iter k 15647401889 ∧
    iter k 6953529106 ≠ iter k 62581761953 ∧
    iter k 27813244690 ≠ iter k 250319202209 ∧
    iter k 55629344530 ≠ iter k 500664100769 ∧
    iter k 890017967890 ≠ iter k 8010161711009 :=
  ⟨cell0_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2947
