set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2510.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2510, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2510 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2510.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2510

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










/-- Cell 0 at j = 2510: u = 0 + 2510*2 = 5020, B = 2891602, arrivals 101/158. -/
theorem cell0_arrivals :
    iter 101 2891602 = 1 ∧ iter 158 26024417 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2891602 ↔ P 26024417 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2891602 ≠ iter k 26024417 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2510: u = 1 + 2510*4 = 10041, B = 5783698, arrivals 159/140. -/
theorem cell1_arrivals :
    iter 159 5783698 = 1 ∧ iter 140 52053281 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5783698 ↔ P 52053281 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5783698 ≠ iter k 52053281 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2510: u = 7 + 2510*8 = 20087, B = 11570194, arrivals 149/168. -/
theorem cell2_arrivals :
    iter 149 11570194 = 1 ∧ iter 168 104131745 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11570194 ↔ P 104131745 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11570194 ≠ iter k 104131745 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2510: u = 11 + 2510*16 = 40171, B = 23138578, arrivals 142/161. -/
theorem cell3_arrivals :
    iter 142 23138578 = 1 ∧ iter 161 208247201 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23138578 ↔ P 208247201 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 23138578 ≠ iter k 208247201 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2510: u = 19 + 2510*32 = 80339, B = 46275346, arrivals 105/151. -/
theorem cell4_arrivals :
    iter 105 46275346 = 1 ∧ iter 151 416478113 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46275346 ↔ P 416478113 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 150, value 2. -/
theorem cell4_meet : iter 150 46275346 = iter 150 416478113 := by
  decide +kernel
/-- Cell 5 at j = 2510: u = 3 + 2510*64 = 160643, B = 92530450, arrivals 144/163. -/
theorem cell5_arrivals :
    iter 144 92530450 = 1 ∧ iter 163 832774049 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92530450 ↔ P 832774049 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 92530450 ≠ iter k 832774049 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2510: u = 99 + 2510*128 = 321379, B = 185114386, arrivals 183/172. -/
theorem cell6_arrivals :
    iter 183 185114386 = 1 ∧ iter 172 1666029473 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 185114386 ↔ P 1666029473 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 185114386 ≠ iter k 1666029473 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2510: u = 35 + 2510*256 = 642595, B = 370134802, arrivals 165/165. -/
theorem cell7_arrivals :
    iter 165 370134802 = 1 ∧ iter 165 3331213217 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 370134802 ↔ P 3331213217 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 55, value 8705. -/
theorem cell7_meet : iter 55 370134802 = iter 55 3331213217 := by
  decide +kernel
/-- Cell 8 at j = 2510: u = 419 + 2510*512 = 1285539, B = 740470546, arrivals 185/185. -/
theorem cell8_arrivals :
    iter 185 740470546 = 1 ∧ iter 185 6664234913 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 740470546 ↔ P 6664234913 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 83396999. -/
theorem cell8_meet : iter 19 740470546 = iter 19 6664234913 := by
  decide +kernel
/-- Cell 9 at j = 2510: u = 675 + 2510*1024 = 2570915, B = 1480847122, arrivals 251/175. -/
theorem cell9_arrivals :
    iter 251 1480847122 = 1 ∧ iter 175 13327624097 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1480847122 ↔ P 13327624097 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 250, value 2. -/
theorem cell9_meet : iter 250 1480847122 = iter 250 13327624097 := by
  decide +kernel
/-- Cell 10 at j = 2510: u = 163 + 2510*2048 = 5140643, B = 2961010450, arrivals 149/195. -/
theorem cell10_arrivals :
    iter 149 2961010450 = 1 ∧ iter 195 26649094049 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2961010450 ↔ P 26649094049 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 194, value 2. -/
theorem cell10_meet : iter 194 2961010450 = iter 194 26649094049 := by
  decide +kernel
/-- Cell 11 at j = 2510: u = 1187 + 2510*4096 = 10282147, B = 5922516754, arrivals 150/169. -/
theorem cell11_arrivals :
    iter 150 5922516754 = 1 ∧ iter 169 53302650785 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5922516754 ↔ P 53302650785 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5922516754 ≠ iter k 53302650785 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2510: u = 7331 + 2510*8192 = 20569251, B = 11847888658, arrivals 159/178. -/
theorem cell12_arrivals :
    iter 159 11847888658 = 1 ∧ iter 178 106630997921 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11847888658 ↔ P 106630997921 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11847888658 ≠ iter k 106630997921 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2510: u = 3235 + 2510*16384 = 41127075, B = 23689195282, arrivals 255/179. -/
theorem cell13_arrivals :
    iter 255 23689195282 = 1 ∧ iter 179 213202757537 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23689195282 ↔ P 213202757537 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 254, value 2. -/
theorem cell13_meet : iter 254 23689195282 = iter 254 213202757537 := by
  decide +kernel
/-- Cell 14 at j = 2510: u = 11427 + 2510*32768 = 82259107, B = 47381245714, arrivals 172/172. -/
theorem cell14_arrivals :
    iter 172 47381245714 = 1 ∧ iter 172 426431211425 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47381245714 ↔ P 426431211425 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 166, value 20. -/
theorem cell14_meet : iter 166 47381245714 = iter 166 426431211425 := by
  decide +kernel
/-- Cell 16 at j = 2510: u = 27811 + 2510*131072 = 329018531, B = 189514673938, arrivals 250/174. -/
theorem cell16_arrivals :
    iter 250 189514673938 = 1 ∧ iter 174 1705632065441 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 189514673938 ↔ P 1705632065441 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 249, value 2. -/
theorem cell16_meet : iter 249 189514673938 = iter 249 1705632065441 := by
  decide +kernel
/-- Cell 17 at j = 2510: u = 224419 + 2510*262144 = 658205859, B = 379126574866, arrivals 164/156. -/
theorem cell17_arrivals :
    iter 164 379126574866 = 1 ∧ iter 156 3412139173793 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 379126574866 ↔ P 3412139173793 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 163, value 2. -/
theorem cell17_meet : iter 163 379126574866 = iter 163 3412139173793 := by
  decide +kernel
/-- Cell 18 at j = 2510: u = 93347 + 2510*524288 = 1316056227, B = 758048386834, arrivals 176/119. -/
theorem cell18_arrivals :
    iter 176 758048386834 = 1 ∧ iter 119 6822435481505 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 758048386834 ↔ P 6822435481505 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 758048386834 ≠ iter k 6822435481505 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2510: u = 409824419 + 2510*452984832 = 1137401752739, B = 655143409577746, arrivals 227/227. -/
theorem cell28_arrivals :
    iter 227 655143409577746 = 1 ∧ iter 227 5896290686199713 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 655143409577746 ↔ P 5896290686199713 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 164, value 37271. -/
theorem cell28_meet : iter 164 655143409577746 = iter 164 5896290686199713 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 2510: [0, 1, 2, 3, 5, 6, 11, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2891602 ≠ iter k 26024417 ∧
    iter k 5783698 ≠ iter k 52053281 ∧
    iter k 11570194 ≠ iter k 104131745 ∧
    iter k 23138578 ≠ iter k 208247201 ∧
    iter k 92530450 ≠ iter k 832774049 ∧
    iter k 185114386 ≠ iter k 1666029473 ∧
    iter k 5922516754 ≠ iter k 53302650785 ∧
    iter k 11847888658 ≠ iter k 106630997921 ∧
    iter k 758048386834 ≠ iter k 6822435481505 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell11_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2510
