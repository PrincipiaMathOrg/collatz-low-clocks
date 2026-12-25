set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2621.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2621, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2621 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2621.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2621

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










/-- Cell 0 at j = 2621: u = 0 + 2621*2 = 5242, B = 3019474, arrivals 109/174. -/
theorem cell0_arrivals :
    iter 109 3019474 = 1 ∧ iter 174 27175265 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3019474 ↔ P 27175265 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3019474 ≠ iter k 27175265 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2621: u = 1 + 2621*4 = 10485, B = 6039442, arrivals 121/148. -/
theorem cell1_arrivals :
    iter 121 6039442 = 1 ∧ iter 148 54354977 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6039442 ↔ P 54354977 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6039442 ≠ iter k 54354977 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2621: u = 7 + 2621*8 = 20975, B = 12081682, arrivals 103/168. -/
theorem cell2_arrivals :
    iter 103 12081682 = 1 ∧ iter 168 108735137 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12081682 ↔ P 108735137 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12081682 ≠ iter k 108735137 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2621: u = 11 + 2621*16 = 41947, B = 24161554, arrivals 104/142. -/
theorem cell3_arrivals :
    iter 104 24161554 = 1 ∧ iter 142 217453985 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24161554 ↔ P 217453985 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 141, value 2. -/
theorem cell3_meet : iter 141 24161554 = iter 141 217453985 := by
  decide +kernel
/-- Cell 4 at j = 2621: u = 19 + 2621*32 = 83891, B = 48321298, arrivals 143/143. -/
theorem cell4_arrivals :
    iter 143 48321298 = 1 ∧ iter 143 434891681 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48321298 ↔ P 434891681 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 28, value 860987. -/
theorem cell4_meet : iter 28 48321298 = iter 28 434891681 := by
  decide +kernel
/-- Cell 5 at j = 2621: u = 3 + 2621*64 = 167747, B = 96622354, arrivals 98/98. -/
theorem cell5_arrivals :
    iter 98 96622354 = 1 ∧ iter 98 869601185 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96622354 ↔ P 869601185 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 28, value 15494510. -/
theorem cell5_meet : iter 28 96622354 = iter 28 869601185 := by
  decide +kernel
/-- Cell 6 at j = 2621: u = 99 + 2621*128 = 335587, B = 193298194, arrivals 145/107. -/
theorem cell6_arrivals :
    iter 145 193298194 = 1 ∧ iter 107 1739683745 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 193298194 ↔ P 1739683745 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 144, value 2. -/
theorem cell6_meet : iter 144 193298194 = iter 144 1739683745 := by
  decide +kernel
/-- Cell 7 at j = 2621: u = 35 + 2621*256 = 671011, B = 386502418, arrivals 116/119. -/
theorem cell7_arrivals :
    iter 116 386502418 = 1 ∧ iter 119 3478521761 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 386502418 ↔ P 3478521761 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 386502418 ≠ iter k 3478521761 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2621: u = 419 + 2621*512 = 1342371, B = 773205778, arrivals 147/109. -/
theorem cell8_arrivals :
    iter 147 773205778 = 1 ∧ iter 109 6958852001 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 773205778 ↔ P 6958852001 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 146, value 2. -/
theorem cell8_meet : iter 146 773205778 = iter 146 6958852001 := by
  decide +kernel
/-- Cell 9 at j = 2621: u = 675 + 2621*1024 = 2684579, B = 1546317586, arrivals 175/175. -/
theorem cell9_arrivals :
    iter 175 1546317586 = 1 ∧ iter 175 13916858273 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1546317586 ↔ P 13916858273 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 33, value 2583020. -/
theorem cell9_meet : iter 33 1546317586 = iter 33 13916858273 := by
  decide +kernel
/-- Cell 10 at j = 2621: u = 163 + 2621*2048 = 5367971, B = 3091951378, arrivals 176/214. -/
theorem cell10_arrivals :
    iter 176 3091951378 = 1 ∧ iter 214 27827562401 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3091951378 ↔ P 27827562401 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 213, value 2. -/
theorem cell10_meet : iter 213 3091951378 = iter 213 27827562401 := by
  decide +kernel
/-- Cell 11 at j = 2621: u = 1187 + 2621*4096 = 10736803, B = 6184398610, arrivals 185/185. -/
theorem cell11_arrivals :
    iter 185 6184398610 = 1 ∧ iter 185 55659587489 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6184398610 ↔ P 55659587489 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 51, value 62829389. -/
theorem cell11_meet : iter 51 6184398610 = iter 51 55659587489 := by
  decide +kernel
/-- Cell 12 at j = 2621: u = 7331 + 2621*8192 = 21478563, B = 12371652370, arrivals 216/178. -/
theorem cell12_arrivals :
    iter 216 12371652370 = 1 ∧ iter 178 111344871329 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12371652370 ↔ P 111344871329 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 215, value 2. -/
theorem cell12_meet : iter 215 12371652370 = iter 215 111344871329 := by
  decide +kernel
/-- Cell 13 at j = 2621: u = 3235 + 2621*16384 = 42945699, B = 24736722706, arrivals 160/160. -/
theorem cell13_arrivals :
    iter 160 24736722706 = 1 ∧ iter 160 222630504353 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24736722706 ↔ P 222630504353 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 49, value 4136771. -/
theorem cell13_meet : iter 49 24736722706 = iter 49 222630504353 := by
  decide +kernel
/-- Cell 14 at j = 2621: u = 11427 + 2621*32768 = 85896355, B = 49476300562, arrivals 240/180. -/
theorem cell14_arrivals :
    iter 240 49476300562 = 1 ∧ iter 180 445286705057 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49476300562 ↔ P 445286705057 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 239, value 2. -/
theorem cell14_meet : iter 239 49476300562 = iter 239 445286705057 := by
  decide +kernel
/-- Cell 16 at j = 2621: u = 27811 + 2621*131072 = 343567523, B = 197894893330, arrivals 155/201. -/
theorem cell16_arrivals :
    iter 155 197894893330 = 1 ∧ iter 201 1781054039969 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 197894893330 ↔ P 1781054039969 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 200, value 2. -/
theorem cell16_meet : iter 200 197894893330 = iter 200 1781054039969 := by
  decide +kernel
/-- Cell 17 at j = 2621: u = 224419 + 2621*262144 = 687303843, B = 395887013650, arrivals 156/183. -/
theorem cell17_arrivals :
    iter 156 395887013650 = 1 ∧ iter 183 3562983122849 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 395887013650 ↔ P 3562983122849 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 395887013650 ≠ iter k 3562983122849 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2621: u = 93347 + 2621*524288 = 1374252195, B = 791569264402, arrivals 203/306. -/
theorem cell18_arrivals :
    iter 203 791569264402 = 1 ∧ iter 306 7124123379617 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 791569264402 ↔ P 7124123379617 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 791569264402 ≠ iter k 7124123379617 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2621: u = 409824419 + 2621*452984832 = 1187683069091, B = 684105447796498, arrivals 235/235. -/
theorem cell28_arrivals :
    iter 235 684105447796498 = 1 ∧ iter 235 6156949030168481 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 684105447796498 ↔ P 6156949030168481 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 128, value 20709290. -/
theorem cell28_meet : iter 128 684105447796498 = iter 128 6156949030168481 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2621: [0, 1, 2, 7, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3019474 ≠ iter k 27175265 ∧
    iter k 6039442 ≠ iter k 54354977 ∧
    iter k 12081682 ≠ iter k 108735137 ∧
    iter k 386502418 ≠ iter k 3478521761 ∧
    iter k 395887013650 ≠ iter k 3562983122849 ∧
    iter k 791569264402 ≠ iter k 7124123379617 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell7_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2621
