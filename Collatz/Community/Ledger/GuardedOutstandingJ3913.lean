set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3913.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3913, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3913 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3913.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3913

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










/-- Cell 0 at j = 3913: u = 0 + 3913*2 = 7826, B = 4507858, arrivals 257/76. -/
theorem cell0_arrivals :
    iter 257 4507858 = 1 ∧ iter 76 40570721 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4507858 ↔ P 40570721 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4507858 ≠ iter k 40570721 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3913: u = 1 + 3913*4 = 15653, B = 9016210, arrivals 101/109. -/
theorem cell1_arrivals :
    iter 101 9016210 = 1 ∧ iter 109 81145889 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9016210 ↔ P 81145889 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 108, value 2. -/
theorem cell1_meet : iter 108 9016210 = iter 108 81145889 := by
  decide +kernel
/-- Cell 2 at j = 3913: u = 7 + 3913*8 = 31311, B = 18035218, arrivals 78/167. -/
theorem cell2_arrivals :
    iter 78 18035218 = 1 ∧ iter 167 162316961 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18035218 ↔ P 162316961 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18035218 ≠ iter k 162316961 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3913: u = 11 + 3913*16 = 62619, B = 36068626, arrivals 187/195. -/
theorem cell3_arrivals :
    iter 187 36068626 = 1 ∧ iter 195 324617633 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36068626 ↔ P 324617633 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 194, value 2. -/
theorem cell3_meet : iter 194 36068626 = iter 194 324617633 := by
  decide +kernel
/-- Cell 4 at j = 3913: u = 19 + 3913*32 = 125235, B = 72135442, arrivals 177/177. -/
theorem cell4_arrivals :
    iter 177 72135442 = 1 ∧ iter 177 649218977 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72135442 ↔ P 649218977 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 55, value 412229. -/
theorem cell4_meet : iter 55 72135442 = iter 55 649218977 := by
  decide +kernel
/-- Cell 5 at j = 3913: u = 3 + 3913*64 = 250435, B = 144250642, arrivals 189/81. -/
theorem cell5_arrivals :
    iter 189 144250642 = 1 ∧ iter 81 1298255777 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144250642 ↔ P 1298255777 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 188, value 2. -/
theorem cell5_meet : iter 188 144250642 = iter 188 1298255777 := by
  decide +kernel
/-- Cell 6 at j = 3913: u = 99 + 3913*128 = 500963, B = 288554770, arrivals 190/190. -/
theorem cell6_arrivals :
    iter 190 288554770 = 1 ∧ iter 190 2596992929 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 288554770 ↔ P 2596992929 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 20, value 48748601. -/
theorem cell6_meet : iter 20 288554770 = iter 20 2596992929 := by
  decide +kernel
/-- Cell 7 at j = 3913: u = 35 + 3913*256 = 1001763, B = 577015570, arrivals 191/191. -/
theorem cell7_arrivals :
    iter 191 577015570 = 1 ∧ iter 191 5193140129 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 577015570 ↔ P 5193140129 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 86650067. -/
theorem cell7_meet : iter 17 577015570 = iter 17 5193140129 := by
  decide +kernel
/-- Cell 8 at j = 3913: u = 419 + 3913*512 = 2003875, B = 1154232082, arrivals 154/154. -/
theorem cell8_arrivals :
    iter 154 1154232082 = 1 ∧ iter 154 10388088737 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1154232082 ↔ P 10388088737 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 64998866. -/
theorem cell8_meet : iter 20 1154232082 = iter 20 10388088737 := by
  decide +kernel
/-- Cell 9 at j = 3913: u = 675 + 3913*1024 = 4007587, B = 2308370194, arrivals 147/147. -/
theorem cell9_arrivals :
    iter 147 2308370194 = 1 ∧ iter 147 20775331745 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2308370194 ↔ P 20775331745 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 64996220. -/
theorem cell9_meet : iter 21 2308370194 = iter 21 20775331745 := by
  decide +kernel
/-- Cell 10 at j = 3913: u = 163 + 3913*2048 = 8013987, B = 4616056594, arrivals 221/221. -/
theorem cell10_arrivals :
    iter 221 4616056594 = 1 ∧ iter 221 41544509345 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4616056594 ↔ P 41544509345 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 55, value 26379047. -/
theorem cell10_meet : iter 55 4616056594 = iter 55 41544509345 := by
  decide +kernel
/-- Cell 11 at j = 3913: u = 1187 + 3913*4096 = 16028835, B = 9232609042, arrivals 149/176. -/
theorem cell11_arrivals :
    iter 149 9232609042 = 1 ∧ iter 176 83093481377 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9232609042 ↔ P 83093481377 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9232609042 ≠ iter k 83093481377 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3913: u = 7331 + 3913*8192 = 32062627, B = 18468073234, arrivals 150/177. -/
theorem cell12_arrivals :
    iter 150 18468073234 = 1 ∧ iter 177 166212659105 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18468073234 ↔ P 166212659105 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18468073234 ≠ iter k 166212659105 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3913: u = 3235 + 3913*16384 = 64113827, B = 36929564434, arrivals 197/197. -/
theorem cell13_arrivals :
    iter 197 36929564434 = 1 ∧ iter 197 332366079905 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36929564434 ↔ P 332366079905 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 126, value 1086635. -/
theorem cell13_meet : iter 126 36929564434 = iter 126 332366079905 := by
  decide +kernel
/-- Cell 14 at j = 3913: u = 11427 + 3913*32768 = 128232611, B = 73861984018, arrivals 160/282. -/
theorem cell14_arrivals :
    iter 160 73861984018 = 1 ∧ iter 282 664757856161 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73861984018 ↔ P 664757856161 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 281, value 2. -/
theorem cell14_meet : iter 281 73861984018 = iter 281 664757856161 := by
  decide +kernel
/-- Cell 16 at j = 3913: u = 27811 + 3913*131072 = 512912547, B = 295437627154, arrivals 181/181. -/
theorem cell16_arrivals :
    iter 181 295437627154 = 1 ∧ iter 181 2658938644385 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 295437627154 ↔ P 2658938644385 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 38, value 46266437. -/
theorem cell16_meet : iter 38 295437627154 = iter 38 2658938644385 := by
  decide +kernel
/-- Cell 17 at j = 3913: u = 224419 + 3913*262144 = 1025993891, B = 590972481298, arrivals 201/201. -/
theorem cell17_arrivals :
    iter 201 590972481298 = 1 ∧ iter 201 5318752331681 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 590972481298 ↔ P 5318752331681 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 52, value 12353681. -/
theorem cell17_meet : iter 52 590972481298 = iter 52 5318752331681 := by
  decide +kernel
/-- Cell 18 at j = 3913: u = 93347 + 3913*524288 = 2051632291, B = 1181740199698, arrivals 183/229. -/
theorem cell18_arrivals :
    iter 183 1181740199698 = 1 ∧ iter 229 10635661797281 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1181740199698 ↔ P 10635661797281 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 228, value 2. -/
theorem cell18_meet : iter 228 1181740199698 = iter 228 10635661797281 := by
  decide +kernel
/-- Cell 28 at j = 3913: u = 409824419 + 3913*452984832 = 1772939472035, B = 1021213135892242, arrivals 215/215. -/
theorem cell28_arrivals :
    iter 215 1021213135892242 = 1 ∧ iter 215 9190918223030177 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1021213135892242 ↔ P 9190918223030177 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 40, value 1079494429583. -/
theorem cell28_meet : iter 40 1021213135892242 = iter 40 9190918223030177 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3913: [0, 2, 11, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4507858 ≠ iter k 40570721 ∧
    iter k 18035218 ≠ iter k 162316961 ∧
    iter k 9232609042 ≠ iter k 83093481377 ∧
    iter k 18468073234 ≠ iter k 166212659105 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell11_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ3913
