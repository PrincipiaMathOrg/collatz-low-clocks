set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 490.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 490, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 490 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 490.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ490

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










/-- Cell 0 at j = 490: u = 0 + 490*2 = 980, B = 564562, arrivals 116/162. -/
theorem cell0_arrivals :
    iter 116 564562 = 1 ∧ iter 162 5081057 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 564562 ↔ P 5081057 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 161, value 2. -/
theorem cell0_meet : iter 161 564562 = iter 161 5081057 := by
  decide +kernel
/-- Cell 1 at j = 490: u = 1 + 490*4 = 1961, B = 1129618, arrivals 106/106. -/
theorem cell1_arrivals :
    iter 106 1129618 = 1 ∧ iter 106 10166561 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1129618 ↔ P 10166561 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 55, value 2153. -/
theorem cell1_meet : iter 55 1129618 = iter 55 10166561 := by
  decide +kernel
/-- Cell 2 at j = 490: u = 7 + 490*8 = 3927, B = 2262034, arrivals 91/145. -/
theorem cell2_arrivals :
    iter 91 2262034 = 1 ∧ iter 145 20358305 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2262034 ↔ P 20358305 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 144, value 2. -/
theorem cell2_meet : iter 144 2262034 = iter 144 20358305 := by
  decide +kernel
/-- Cell 3 at j = 490: u = 11 + 490*16 = 7851, B = 4522258, arrivals 92/119. -/
theorem cell3_arrivals :
    iter 92 4522258 = 1 ∧ iter 119 40700321 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4522258 ↔ P 40700321 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 4522258 ≠ iter k 40700321 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 490: u = 19 + 490*32 = 15699, B = 9042706, arrivals 47/223. -/
theorem cell4_arrivals :
    iter 47 9042706 = 1 ∧ iter 223 81384353 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9042706 ↔ P 81384353 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 222, value 2. -/
theorem cell4_meet : iter 222 9042706 = iter 222 81384353 := by
  decide +kernel
/-- Cell 5 at j = 490: u = 3 + 490*64 = 31363, B = 18065170, arrivals 64/140. -/
theorem cell5_arrivals :
    iter 64 18065170 = 1 ∧ iter 140 162586529 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18065170 ↔ P 162586529 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 139, value 2. -/
theorem cell5_meet : iter 139 18065170 = iter 139 162586529 := by
  decide +kernel
/-- Cell 6 at j = 490: u = 99 + 490*128 = 62819, B = 36183826, arrivals 149/111. -/
theorem cell6_arrivals :
    iter 149 36183826 = 1 ∧ iter 111 325654433 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36183826 ↔ P 325654433 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 148, value 2. -/
theorem cell6_meet : iter 148 36183826 = iter 148 325654433 := by
  decide +kernel
/-- Cell 7 at j = 490: u = 35 + 490*256 = 125475, B = 72273682, arrivals 131/85. -/
theorem cell7_arrivals :
    iter 131 72273682 = 1 ∧ iter 85 650463137 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72273682 ↔ P 650463137 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 130, value 2. -/
theorem cell7_meet : iter 130 72273682 = iter 130 650463137 := by
  decide +kernel
/-- Cell 8 at j = 490: u = 419 + 490*512 = 251299, B = 144748306, arrivals 97/97. -/
theorem cell8_arrivals :
    iter 97 144748306 = 1 ∧ iter 97 1302734753 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144748306 ↔ P 1302734753 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 36680789. -/
theorem cell8_meet : iter 21 144748306 = iter 21 1302734753 := by
  decide +kernel
/-- Cell 9 at j = 490: u = 675 + 490*1024 = 502435, B = 289402642, arrivals 152/171. -/
theorem cell9_arrivals :
    iter 152 289402642 = 1 ∧ iter 171 2604623777 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 289402642 ↔ P 2604623777 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 289402642 ≠ iter k 2604623777 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 490: u = 163 + 490*2048 = 1003683, B = 578121490, arrivals 126/210. -/
theorem cell10_arrivals :
    iter 126 578121490 = 1 ∧ iter 210 5203093409 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 578121490 ↔ P 5203093409 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 209, value 2. -/
theorem cell10_meet : iter 209 578121490 = iter 209 5203093409 := by
  decide +kernel
/-- Cell 11 at j = 490: u = 1187 + 490*4096 = 2008227, B = 1156738834, arrivals 116/116. -/
theorem cell11_arrivals :
    iter 116 1156738834 = 1 ∧ iter 116 10410649505 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1156738834 ↔ P 10410649505 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 42, value 8253596. -/
theorem cell11_meet : iter 42 1156738834 = iter 42 10410649505 := by
  decide +kernel
/-- Cell 12 at j = 490: u = 7331 + 490*8192 = 4021411, B = 2316332818, arrivals 147/174. -/
theorem cell12_arrivals :
    iter 147 2316332818 = 1 ∧ iter 174 20846995361 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2316332818 ↔ P 20846995361 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2316332818 ≠ iter k 20846995361 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 490: u = 3235 + 490*16384 = 8031395, B = 4626083602, arrivals 110/186. -/
theorem cell13_arrivals :
    iter 110 4626083602 = 1 ∧ iter 186 41634752417 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4626083602 ↔ P 41634752417 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 185, value 2. -/
theorem cell13_meet : iter 185 4626083602 = iter 185 41634752417 := by
  decide +kernel
/-- Cell 14 at j = 490: u = 11427 + 490*32768 = 16067747, B = 9255022354, arrivals 157/157. -/
theorem cell14_arrivals :
    iter 157 9255022354 = 1 ∧ iter 157 83295201185 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9255022354 ↔ P 83295201185 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 72, value 23826926. -/
theorem cell14_meet : iter 72 9255022354 = iter 72 83295201185 := by
  decide +kernel
/-- Cell 16 at j = 490: u = 27811 + 490*131072 = 64253091, B = 37009780498, arrivals 140/197. -/
theorem cell16_arrivals :
    iter 140 37009780498 = 1 ∧ iter 197 333088024481 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37009780498 ↔ P 333088024481 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 37009780498 ≠ iter k 333088024481 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 490: u = 224419 + 490*262144 = 128674979, B = 74116787986, arrivals 179/179. -/
theorem cell17_arrivals :
    iter 179 74116787986 = 1 ∧ iter 179 667051091873 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74116787986 ↔ P 667051091873 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 113, value 47. -/
theorem cell17_meet : iter 113 74116787986 = iter 113 667051091873 := by
  decide +kernel
/-- Cell 18 at j = 490: u = 93347 + 490*524288 = 256994467, B = 148028813074, arrivals 207/188. -/
theorem cell18_arrivals :
    iter 207 148028813074 = 1 ∧ iter 188 1332259317665 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148028813074 ↔ P 1332259317665 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 148028813074 ≠ iter k 1332259317665 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 490: u = 409824419 + 490*452984832 = 222372392099, B = 128086497849106, arrivals 250/250. -/
theorem cell28_arrivals :
    iter 250 128086497849106 = 1 ∧ iter 250 1152778480641953 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128086497849106 ↔ P 1152778480641953 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 133, value 794997062. -/
theorem cell28_meet : iter 133 128086497849106 = iter 133 1152778480641953 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 490: [3, 9, 12, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4522258 ≠ iter k 40700321 ∧
    iter k 289402642 ≠ iter k 2604623777 ∧
    iter k 2316332818 ≠ iter k 20846995361 ∧
    iter k 37009780498 ≠ iter k 333088024481 ∧
    iter k 148028813074 ≠ iter k 1332259317665 :=
  ⟨cell3_never_meet k, cell9_never_meet k, cell12_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ490
