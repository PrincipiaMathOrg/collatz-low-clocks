set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1549.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1549, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1549 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1549.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1549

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










/-- Cell 0 at j = 1549: u = 0 + 1549*2 = 3098, B = 1784530, arrivals 86/86. -/
theorem cell0_arrivals :
    iter 86 1784530 = 1 ∧ iter 86 16060769 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1784530 ↔ P 16060769 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 33, value 80486. -/
theorem cell0_meet : iter 33 1784530 = iter 33 16060769 := by
  decide +kernel
/-- Cell 1 at j = 1549: u = 1 + 1549*4 = 6197, B = 3569554, arrivals 68/190. -/
theorem cell1_arrivals :
    iter 68 3569554 = 1 ∧ iter 190 32125985 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3569554 ↔ P 32125985 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 189, value 2. -/
theorem cell1_meet : iter 189 3569554 = iter 189 32125985 := by
  decide +kernel
/-- Cell 2 at j = 1549: u = 7 + 1549*8 = 12399, B = 7141906, arrivals 115/69. -/
theorem cell2_arrivals :
    iter 115 7141906 = 1 ∧ iter 69 64277153 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7141906 ↔ P 64277153 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 114, value 2. -/
theorem cell2_meet : iter 114 7141906 = iter 114 64277153 := by
  decide +kernel
/-- Cell 3 at j = 1549: u = 11 + 1549*16 = 24795, B = 14282002, arrivals 116/100. -/
theorem cell3_arrivals :
    iter 116 14282002 = 1 ∧ iter 100 128538017 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14282002 ↔ P 128538017 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 115, value 2. -/
theorem cell3_meet : iter 115 14282002 = iter 115 128538017 := by
  decide +kernel
/-- Cell 4 at j = 1549: u = 19 + 1549*32 = 49587, B = 28562194, arrivals 155/117. -/
theorem cell4_arrivals :
    iter 155 28562194 = 1 ∧ iter 117 257059745 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28562194 ↔ P 257059745 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 154, value 2. -/
theorem cell4_meet : iter 154 28562194 = iter 154 257059745 := by
  decide +kernel
/-- Cell 5 at j = 1549: u = 3 + 1549*64 = 99139, B = 57104146, arrivals 118/86. -/
theorem cell5_arrivals :
    iter 118 57104146 = 1 ∧ iter 86 513937313 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57104146 ↔ P 513937313 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 117, value 2. -/
theorem cell5_meet : iter 117 57104146 = iter 117 513937313 := by
  decide +kernel
/-- Cell 6 at j = 1549: u = 99 + 1549*128 = 198371, B = 114261778, arrivals 73/176. -/
theorem cell6_arrivals :
    iter 73 114261778 = 1 ∧ iter 176 1028356001 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114261778 ↔ P 1028356001 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 114261778 ≠ iter k 1028356001 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1549: u = 35 + 1549*256 = 396579, B = 228429586, arrivals 112/139. -/
theorem cell7_arrivals :
    iter 112 228429586 = 1 ∧ iter 139 2055866273 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 228429586 ↔ P 2055866273 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 228429586 ≠ iter k 2055866273 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1549: u = 419 + 1549*512 = 793507, B = 457060114, arrivals 75/178. -/
theorem cell8_arrivals :
    iter 75 457060114 = 1 ∧ iter 178 4113541025 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 457060114 ↔ P 4113541025 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 457060114 ≠ iter k 4113541025 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1549: u = 675 + 1549*1024 = 1586851, B = 914026258, arrivals 160/179. -/
theorem cell9_arrivals :
    iter 160 914026258 = 1 ∧ iter 179 8226236321 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 914026258 ↔ P 8226236321 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 914026258 ≠ iter k 8226236321 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1549: u = 163 + 1549*2048 = 3172515, B = 1827368722, arrivals 96/172. -/
theorem cell10_arrivals :
    iter 96 1827368722 = 1 ∧ iter 172 16446318497 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1827368722 ↔ P 16446318497 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 171, value 2. -/
theorem cell10_meet : iter 171 1827368722 = iter 171 16446318497 := by
  decide +kernel
/-- Cell 11 at j = 1549: u = 1187 + 1549*4096 = 6345891, B = 3655233298, arrivals 192/124. -/
theorem cell11_arrivals :
    iter 192 3655233298 = 1 ∧ iter 124 32897099681 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3655233298 ↔ P 32897099681 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 191, value 2. -/
theorem cell11_meet : iter 191 3655233298 = iter 191 32897099681 := by
  decide +kernel
/-- Cell 12 at j = 1549: u = 7331 + 1549*8192 = 12696739, B = 7313321746, arrivals 182/163. -/
theorem cell12_arrivals :
    iter 182 7313321746 = 1 ∧ iter 163 65819895713 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7313321746 ↔ P 65819895713 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7313321746 ≠ iter k 65819895713 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1549: u = 3235 + 1549*16384 = 25382051, B = 14620061458, arrivals 145/248. -/
theorem cell13_arrivals :
    iter 145 14620061458 = 1 ∧ iter 248 131580553121 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14620061458 ↔ P 131580553121 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 14620061458 ≠ iter k 131580553121 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1549: u = 11427 + 1549*32768 = 50769059, B = 29242978066, arrivals 203/111. -/
theorem cell14_arrivals :
    iter 203 29242978066 = 1 ∧ iter 111 263186802593 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29242978066 ↔ P 263186802593 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 202, value 2. -/
theorem cell14_meet : iter 202 29242978066 = iter 202 263186802593 := by
  decide +kernel
/-- Cell 16 at j = 1549: u = 27811 + 1549*131072 = 203058339, B = 116961603346, arrivals 129/102. -/
theorem cell16_arrivals :
    iter 129 116961603346 = 1 ∧ iter 102 1052654430113 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116961603346 ↔ P 1052654430113 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 116961603346 ≠ iter k 1052654430113 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1549: u = 224419 + 1549*262144 = 406285475, B = 234020433682, arrivals 198/187. -/
theorem cell17_arrivals :
    iter 198 234020433682 = 1 ∧ iter 187 2106183903137 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 234020433682 ↔ P 2106183903137 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 234020433682 ≠ iter k 2106183903137 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1549: u = 93347 + 1549*524288 = 812215459, B = 467836104466, arrivals 131/131. -/
theorem cell18_arrivals :
    iter 131 467836104466 = 1 ∧ iter 131 4210524940193 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 467836104466 ↔ P 4210524940193 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 67, value 5874410. -/
theorem cell18_meet : iter 67 467836104466 = iter 67 4210524940193 := by
  decide +kernel
/-- Cell 28 at j = 1549: u = 409824419 + 1549*452984832 = 702083329187, B = 404399997611794, arrivals 174/174. -/
theorem cell28_arrivals :
    iter 174 404399997611794 = 1 ∧ iter 174 3639599978506145 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 404399997611794 ↔ P 3639599978506145 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 67, value 5077870094. -/
theorem cell28_meet : iter 67 404399997611794 = iter 67 3639599978506145 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1549: [6, 7, 8, 9, 12, 13, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 114261778 ≠ iter k 1028356001 ∧
    iter k 228429586 ≠ iter k 2055866273 ∧
    iter k 457060114 ≠ iter k 4113541025 ∧
    iter k 914026258 ≠ iter k 8226236321 ∧
    iter k 7313321746 ≠ iter k 65819895713 ∧
    iter k 14620061458 ≠ iter k 131580553121 ∧
    iter k 116961603346 ≠ iter k 1052654430113 ∧
    iter k 234020433682 ≠ iter k 2106183903137 :=
  ⟨cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1549
