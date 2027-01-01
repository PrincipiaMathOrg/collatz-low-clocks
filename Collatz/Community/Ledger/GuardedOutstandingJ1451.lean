set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1451.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1451, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1451 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1451.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1451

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










/-- Cell 0 at j = 1451: u = 0 + 1451*2 = 2902, B = 1671634, arrivals 116/124. -/
theorem cell0_arrivals :
    iter 116 1671634 = 1 ∧ iter 124 15044705 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1671634 ↔ P 15044705 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 123, value 2. -/
theorem cell0_meet : iter 123 1671634 = iter 123 15044705 := by
  decide +kernel
/-- Cell 1 at j = 1451: u = 1 + 1451*4 = 5805, B = 3343762, arrivals 136/125. -/
theorem cell1_arrivals :
    iter 136 3343762 = 1 ∧ iter 125 30093857 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3343762 ↔ P 30093857 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3343762 ≠ iter k 30093857 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1451: u = 7 + 1451*8 = 11615, B = 6690322, arrivals 110/110. -/
theorem cell2_arrivals :
    iter 110 6690322 = 1 ∧ iter 110 60212897 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6690322 ↔ P 60212897 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 81, value 911. -/
theorem cell2_meet : iter 81 6690322 = iter 81 60212897 := by
  decide +kernel
/-- Cell 3 at j = 1451: u = 11 + 1451*16 = 23227, B = 13378834, arrivals 81/127. -/
theorem cell3_arrivals :
    iter 81 13378834 = 1 ∧ iter 127 120409505 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13378834 ↔ P 120409505 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 126, value 2. -/
theorem cell3_meet : iter 126 13378834 = iter 126 120409505 := by
  decide +kernel
/-- Cell 4 at j = 1451: u = 19 + 1451*32 = 46451, B = 26755858, arrivals 250/204. -/
theorem cell4_arrivals :
    iter 250 26755858 = 1 ∧ iter 204 240802721 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26755858 ↔ P 240802721 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 249, value 2. -/
theorem cell4_meet : iter 249 26755858 = iter 249 240802721 := by
  decide +kernel
/-- Cell 5 at j = 1451: u = 3 + 1451*64 = 92867, B = 53491474, arrivals 270/129. -/
theorem cell5_arrivals :
    iter 270 53491474 = 1 ∧ iter 129 481423265 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53491474 ↔ P 481423265 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 53491474 ≠ iter k 481423265 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1451: u = 99 + 1451*128 = 185827, B = 107036434, arrivals 160/130. -/
theorem cell6_arrivals :
    iter 160 107036434 = 1 ∧ iter 130 963327905 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107036434 ↔ P 963327905 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 159, value 2. -/
theorem cell6_meet : iter 159 107036434 = iter 159 963327905 := by
  decide +kernel
/-- Cell 7 at j = 1451: u = 35 + 1451*256 = 371491, B = 213978898, arrivals 131/131. -/
theorem cell7_arrivals :
    iter 131 213978898 = 1 ∧ iter 131 1925810081 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 213978898 ↔ P 1925810081 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 20, value 108449138. -/
theorem cell7_meet : iter 20 213978898 = iter 20 1925810081 := by
  decide +kernel
/-- Cell 8 at j = 1451: u = 419 + 1451*512 = 743331, B = 428158738, arrivals 189/132. -/
theorem cell8_arrivals :
    iter 189 428158738 = 1 ∧ iter 132 3853428641 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 428158738 ↔ P 3853428641 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 428158738 ≠ iter k 3853428641 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1451: u = 675 + 1451*1024 = 1486499, B = 856223506, arrivals 247/190. -/
theorem cell9_arrivals :
    iter 247 856223506 = 1 ∧ iter 190 7706011553 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 856223506 ↔ P 7706011553 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 856223506 ≠ iter k 7706011553 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1451: u = 163 + 1451*2048 = 2971811, B = 1711763218, arrivals 172/172. -/
theorem cell10_arrivals :
    iter 172 1711763218 = 1 ∧ iter 172 15405868961 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1711763218 ↔ P 15405868961 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 150, value 533. -/
theorem cell10_meet : iter 150 1711763218 = iter 150 15405868961 := by
  decide +kernel
/-- Cell 11 at j = 1451: u = 1187 + 1451*4096 = 5944483, B = 3424022290, arrivals 103/249. -/
theorem cell11_arrivals :
    iter 103 3424022290 = 1 ∧ iter 249 30816200609 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3424022290 ↔ P 30816200609 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 248, value 2. -/
theorem cell11_meet : iter 248 3424022290 = iter 248 30816200609 := by
  decide +kernel
/-- Cell 12 at j = 1451: u = 7331 + 1451*8192 = 11893923, B = 6850899730, arrivals 136/166. -/
theorem cell12_arrivals :
    iter 136 6850899730 = 1 ∧ iter 166 61658097569 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6850899730 ↔ P 61658097569 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 165, value 2. -/
theorem cell12_meet : iter 165 6850899730 = iter 165 61658097569 := by
  decide +kernel
/-- Cell 13 at j = 1451: u = 3235 + 1451*16384 = 23776419, B = 13695217426, arrivals 224/110. -/
theorem cell13_arrivals :
    iter 224 13695217426 = 1 ∧ iter 110 123256956833 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13695217426 ↔ P 123256956833 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 223, value 2. -/
theorem cell13_meet : iter 223 13695217426 = iter 223 123256956833 := by
  decide +kernel
/-- Cell 14 at j = 1451: u = 11427 + 1451*32768 = 47557795, B = 27393290002, arrivals 122/195. -/
theorem cell14_arrivals :
    iter 122 27393290002 = 1 ∧ iter 195 246539610017 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27393290002 ↔ P 246539610017 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 27393290002 ≠ iter k 246539610017 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1451: u = 27811 + 1451*131072 = 190213283, B = 109562851090, arrivals 178/159. -/
theorem cell16_arrivals :
    iter 178 109562851090 = 1 ∧ iter 159 986065659809 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109562851090 ↔ P 986065659809 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 109562851090 ≠ iter k 986065659809 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1451: u = 224419 + 1451*262144 = 380595363, B = 219222929170, arrivals 198/160. -/
theorem cell17_arrivals :
    iter 198 219222929170 = 1 ∧ iter 160 1973006362529 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 219222929170 ↔ P 1973006362529 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 197, value 2. -/
theorem cell17_meet : iter 197 219222929170 = iter 197 1973006362529 := by
  decide +kernel
/-- Cell 18 at j = 1451: u = 93347 + 1451*524288 = 760835235, B = 438241095442, arrivals 126/180. -/
theorem cell18_arrivals :
    iter 126 438241095442 = 1 ∧ iter 180 3944169858977 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 438241095442 ↔ P 3944169858977 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 179, value 2. -/
theorem cell18_meet : iter 179 438241095442 = iter 179 3944169858977 := by
  decide +kernel
/-- Cell 28 at j = 1451: u = 409824419 + 1451*452984832 = 657690815651, B = 378829909815058, arrivals 307/307. -/
theorem cell28_arrivals :
    iter 307 378829909815058 = 1 ∧ iter 307 3409469188335521 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 378829909815058 ↔ P 3409469188335521 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 39, value 88988883914. -/
theorem cell28_meet : iter 39 378829909815058 = iter 39 3409469188335521 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1451: [1, 5, 8, 9, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3343762 ≠ iter k 30093857 ∧
    iter k 53491474 ≠ iter k 481423265 ∧
    iter k 428158738 ≠ iter k 3853428641 ∧
    iter k 856223506 ≠ iter k 7706011553 ∧
    iter k 27393290002 ≠ iter k 246539610017 ∧
    iter k 109562851090 ≠ iter k 986065659809 :=
  ⟨cell1_never_meet k, cell5_never_meet k, cell8_never_meet k, cell9_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1451
