set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2758.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2758, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2758 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2758.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2758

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










/-- Cell 0 at j = 2758: u = 0 + 2758*2 = 5516, B = 3177298, arrivals 128/128. -/
theorem cell0_arrivals :
    iter 128 3177298 = 1 ∧ iter 128 28595681 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3177298 ↔ P 28595681 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 68, value 182. -/
theorem cell0_meet : iter 68 3177298 = iter 68 28595681 := by
  decide +kernel
/-- Cell 1 at j = 2758: u = 1 + 2758*4 = 11033, B = 6355090, arrivals 156/156. -/
theorem cell1_arrivals :
    iter 156 6355090 = 1 ∧ iter 156 57195809 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6355090 ↔ P 57195809 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 23, value 1207838. -/
theorem cell1_meet : iter 23 6355090 = iter 23 57195809 := by
  decide +kernel
/-- Cell 2 at j = 2758: u = 7 + 2758*8 = 22071, B = 12712978, arrivals 122/157. -/
theorem cell2_arrivals :
    iter 122 12712978 = 1 ∧ iter 157 114416801 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12712978 ↔ P 114416801 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12712978 ≠ iter k 114416801 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2758: u = 11 + 2758*16 = 44139, B = 25424146, arrivals 123/177. -/
theorem cell3_arrivals :
    iter 123 25424146 = 1 ∧ iter 177 228817313 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25424146 ↔ P 228817313 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 176, value 2. -/
theorem cell3_meet : iter 176 25424146 = iter 176 228817313 := by
  decide +kernel
/-- Cell 4 at j = 2758: u = 19 + 2758*32 = 88275, B = 50846482, arrivals 75/132. -/
theorem cell4_arrivals :
    iter 75 50846482 = 1 ∧ iter 132 457618337 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50846482 ↔ P 457618337 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 50846482 ≠ iter k 457618337 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2758: u = 3 + 2758*64 = 176515, B = 101672722, arrivals 179/103. -/
theorem cell5_arrivals :
    iter 179 101672722 = 1 ∧ iter 103 915054497 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101672722 ↔ P 915054497 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 178, value 2. -/
theorem cell5_meet : iter 178 101672722 = iter 178 915054497 := by
  decide +kernel
/-- Cell 6 at j = 2758: u = 99 + 2758*128 = 353123, B = 203398930, arrivals 115/115. -/
theorem cell6_arrivals :
    iter 115 203398930 = 1 ∧ iter 115 1830590369 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 203398930 ↔ P 1830590369 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 82, value 13808. -/
theorem cell6_meet : iter 82 203398930 = iter 82 1830590369 := by
  decide +kernel
/-- Cell 7 at j = 2758: u = 35 + 2758*256 = 706083, B = 406703890, arrivals 181/78. -/
theorem cell7_arrivals :
    iter 181 406703890 = 1 ∧ iter 78 3660335009 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 406703890 ↔ P 3660335009 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 406703890 ≠ iter k 3660335009 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2758: u = 419 + 2758*512 = 1412515, B = 813608722, arrivals 182/79. -/
theorem cell8_arrivals :
    iter 182 813608722 = 1 ∧ iter 79 7322478497 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 813608722 ↔ P 7322478497 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 813608722 ≠ iter k 7322478497 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2758: u = 675 + 2758*1024 = 2824867, B = 1627123474, arrivals 118/129. -/
theorem cell9_arrivals :
    iter 118 1627123474 = 1 ∧ iter 129 14644111265 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1627123474 ↔ P 14644111265 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1627123474 ≠ iter k 14644111265 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2758: u = 163 + 2758*2048 = 5648547, B = 3253563154, arrivals 184/230. -/
theorem cell10_arrivals :
    iter 184 3253563154 = 1 ∧ iter 230 29282068385 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3253563154 ↔ P 29282068385 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 229, value 2. -/
theorem cell10_meet : iter 229 3253563154 = iter 229 29282068385 := by
  decide +kernel
/-- Cell 11 at j = 2758: u = 1187 + 2758*4096 = 11297955, B = 6507622162, arrivals 166/166. -/
theorem cell11_arrivals :
    iter 166 6507622162 = 1 ∧ iter 166 58568599457 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6507622162 ↔ P 58568599457 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 40, value 6879017. -/
theorem cell11_meet : iter 40 6507622162 = iter 40 58568599457 := by
  decide +kernel
/-- Cell 12 at j = 2758: u = 7331 + 2758*8192 = 22600867, B = 13018099474, arrivals 113/197. -/
theorem cell12_arrivals :
    iter 113 13018099474 = 1 ∧ iter 197 117162895265 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13018099474 ↔ P 117162895265 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 196, value 2. -/
theorem cell12_meet : iter 196 13018099474 = iter 196 117162895265 := by
  decide +kernel
/-- Cell 13 at j = 2758: u = 3235 + 2758*16384 = 45190307, B = 26029616914, arrivals 187/187. -/
theorem cell13_arrivals :
    iter 187 26029616914 = 1 ∧ iter 187 234266552225 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26029616914 ↔ P 234266552225 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 44, value 5159090. -/
theorem cell13_meet : iter 44 26029616914 = iter 44 234266552225 := by
  decide +kernel
/-- Cell 14 at j = 2758: u = 11427 + 2758*32768 = 90385571, B = 52062088978, arrivals 188/131. -/
theorem cell14_arrivals :
    iter 188 52062088978 = 1 ∧ iter 131 468558800801 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52062088978 ↔ P 468558800801 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 52062088978 ≠ iter k 468558800801 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2758: u = 27811 + 2758*131072 = 361524387, B = 208238046994, arrivals 163/171. -/
theorem cell16_arrivals :
    iter 163 208238046994 = 1 ∧ iter 171 1874142422945 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 208238046994 ↔ P 1874142422945 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 170, value 2. -/
theorem cell16_meet : iter 170 208238046994 = iter 170 1874142422945 := by
  decide +kernel
/-- Cell 17 at j = 2758: u = 224419 + 2758*262144 = 723217571, B = 416573320978, arrivals 102/248. -/
theorem cell17_arrivals :
    iter 102 416573320978 = 1 ∧ iter 248 3749159888801 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 416573320978 ↔ P 3749159888801 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 247, value 2. -/
theorem cell17_meet : iter 247 416573320978 = iter 247 3749159888801 := by
  decide +kernel
/-- Cell 18 at j = 2758: u = 93347 + 2758*524288 = 1446079651, B = 832941879058, arrivals 200/154. -/
theorem cell18_arrivals :
    iter 200 832941879058 = 1 ∧ iter 154 7496476911521 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 832941879058 ↔ P 7496476911521 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 199, value 2. -/
theorem cell18_meet : iter 199 832941879058 = iter 199 7496476911521 := by
  decide +kernel
/-- Cell 28 at j = 2758: u = 409824419 + 2758*452984832 = 1249741991075, B = 719851386859282, arrivals 216/243. -/
theorem cell28_arrivals :
    iter 216 719851386859282 = 1 ∧ iter 243 6478662481733537 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 719851386859282 ↔ P 6478662481733537 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 719851386859282 ≠ iter k 6478662481733537 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 2758: [2, 4, 7, 8, 9, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 12712978 ≠ iter k 114416801 ∧
    iter k 50846482 ≠ iter k 457618337 ∧
    iter k 406703890 ≠ iter k 3660335009 ∧
    iter k 813608722 ≠ iter k 7322478497 ∧
    iter k 1627123474 ≠ iter k 14644111265 ∧
    iter k 52062088978 ≠ iter k 468558800801 ∧
    iter k 719851386859282 ≠ iter k 6478662481733537 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2758
