set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 868.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 868, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 868 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 868.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ868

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










/-- Cell 0 at j = 868: u = 0 + 868*2 = 1736, B = 1000018, arrivals 93/166. -/
theorem cell0_arrivals :
    iter 93 1000018 = 1 ∧ iter 166 9000161 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1000018 ↔ P 9000161 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1000018 ≠ iter k 9000161 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 868: u = 1 + 868*4 = 3473, B = 2000530, arrivals 64/129. -/
theorem cell1_arrivals :
    iter 64 2000530 = 1 ∧ iter 129 18004769 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2000530 ↔ P 18004769 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2000530 ≠ iter k 18004769 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 868: u = 7 + 868*8 = 6951, B = 4003858, arrivals 95/111. -/
theorem cell2_arrivals :
    iter 95 4003858 = 1 ∧ iter 111 36034721 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4003858 ↔ P 36034721 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 110, value 2. -/
theorem cell2_meet : iter 110 4003858 = iter 110 36034721 := by
  decide +kernel
/-- Cell 3 at j = 868: u = 11 + 868*16 = 13899, B = 8005906, arrivals 169/134. -/
theorem cell3_arrivals :
    iter 169 8005906 = 1 ∧ iter 134 72053153 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8005906 ↔ P 72053153 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 8005906 ≠ iter k 72053153 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 868: u = 19 + 868*32 = 27795, B = 16010002, arrivals 170/170. -/
theorem cell4_arrivals :
    iter 170 16010002 = 1 ∧ iter 170 144090017 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16010002 ↔ P 144090017 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 38, value 203087. -/
theorem cell4_meet : iter 38 16010002 = iter 38 144090017 := by
  decide +kernel
/-- Cell 5 at j = 868: u = 3 + 868*64 = 55555, B = 31999762, arrivals 182/114. -/
theorem cell5_arrivals :
    iter 182 31999762 = 1 ∧ iter 114 287997857 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31999762 ↔ P 287997857 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 181, value 2. -/
theorem cell5_meet : iter 181 31999762 = iter 181 287997857 := by
  decide +kernel
/-- Cell 6 at j = 868: u = 99 + 868*128 = 111203, B = 64053010, arrivals 115/172. -/
theorem cell6_arrivals :
    iter 115 64053010 = 1 ∧ iter 172 576477089 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64053010 ↔ P 576477089 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 64053010 ≠ iter k 576477089 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 868: u = 35 + 868*256 = 222243, B = 128012050, arrivals 100/100. -/
theorem cell7_arrivals :
    iter 100 128012050 = 1 ∧ iter 100 1152108449 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128012050 ↔ P 1152108449 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 12815660. -/
theorem cell7_meet : iter 16 128012050 = iter 16 1152108449 := by
  decide +kernel
/-- Cell 8 at j = 868: u = 419 + 868*512 = 444835, B = 256225042, arrivals 74/74. -/
theorem cell8_arrivals :
    iter 74 256225042 = 1 ∧ iter 74 2306025377 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 256225042 ↔ P 2306025377 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 25, value 4058138. -/
theorem cell8_meet : iter 25 256225042 = iter 25 2306025377 := by
  decide +kernel
/-- Cell 9 at j = 868: u = 675 + 868*1024 = 889507, B = 512356114, arrivals 118/156. -/
theorem cell9_arrivals :
    iter 118 512356114 = 1 ∧ iter 156 4611205025 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 512356114 ↔ P 4611205025 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 155, value 2. -/
theorem cell9_meet : iter 155 512356114 = iter 155 4611205025 := by
  decide +kernel
/-- Cell 10 at j = 868: u = 163 + 868*2048 = 1777827, B = 1024028434, arrivals 87/260. -/
theorem cell10_arrivals :
    iter 87 1024028434 = 1 ∧ iter 260 9216255905 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1024028434 ↔ P 9216255905 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1024028434 ≠ iter k 9216255905 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 868: u = 1187 + 868*4096 = 3556515, B = 2048552722, arrivals 139/139. -/
theorem cell11_arrivals :
    iter 139 2048552722 = 1 ∧ iter 139 18436974497 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2048552722 ↔ P 18436974497 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 50, value 4624877. -/
theorem cell11_meet : iter 50 2048552722 = iter 50 18436974497 := by
  decide +kernel
/-- Cell 12 at j = 868: u = 7331 + 868*8192 = 7117987, B = 4099960594, arrivals 121/121. -/
theorem cell12_arrivals :
    iter 121 4099960594 = 1 ∧ iter 121 36899645345 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4099960594 ↔ P 36899645345 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 67, value 51482. -/
theorem cell12_meet : iter 67 4099960594 = iter 67 36899645345 := by
  decide +kernel
/-- Cell 13 at j = 868: u = 3235 + 868*16384 = 14224547, B = 8193339154, arrivals 179/90. -/
theorem cell13_arrivals :
    iter 179 8193339154 = 1 ∧ iter 90 73740052385 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8193339154 ↔ P 73740052385 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 8193339154 ≠ iter k 73740052385 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 868: u = 11427 + 868*32768 = 28454051, B = 16389533458, arrivals 153/180. -/
theorem cell14_arrivals :
    iter 153 16389533458 = 1 ∧ iter 180 147505801121 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16389533458 ↔ P 147505801121 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 16389533458 ≠ iter k 147505801121 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 868: u = 27811 + 868*131072 = 113798307, B = 65547824914, arrivals 174/98. -/
theorem cell16_arrivals :
    iter 174 65547824914 = 1 ∧ iter 98 589930424225 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65547824914 ↔ P 589930424225 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 173, value 2. -/
theorem cell16_meet : iter 173 65547824914 = iter 173 589930424225 := by
  decide +kernel
/-- Cell 17 at j = 868: u = 224419 + 868*262144 = 227765411, B = 131192876818, arrivals 221/221. -/
theorem cell17_arrivals :
    iter 221 131192876818 = 1 ∧ iter 221 1180735891361 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131192876818 ↔ P 1180735891361 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 91, value 52184. -/
theorem cell17_meet : iter 91 131192876818 = iter 91 1180735891361 := by
  decide +kernel
/-- Cell 18 at j = 868: u = 93347 + 868*524288 = 455175331, B = 262180990738, arrivals 95/130. -/
theorem cell18_arrivals :
    iter 95 262180990738 = 1 ∧ iter 130 2359628916641 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 262180990738 ↔ P 2359628916641 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 262180990738 ≠ iter k 2359628916641 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 868: u = 409824419 + 868*452984832 = 393600658595, B = 226713979350802, arrivals 170/170. -/
theorem cell28_arrivals :
    iter 170 226713979350802 = 1 ∧ iter 170 2040425814157217 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 226713979350802 ↔ P 2040425814157217 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 93, value 834950. -/
theorem cell28_meet : iter 93 226713979350802 = iter 93 2040425814157217 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 868: [0, 1, 3, 6, 10, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1000018 ≠ iter k 9000161 ∧
    iter k 2000530 ≠ iter k 18004769 ∧
    iter k 8005906 ≠ iter k 72053153 ∧
    iter k 64053010 ≠ iter k 576477089 ∧
    iter k 1024028434 ≠ iter k 9216255905 ∧
    iter k 8193339154 ≠ iter k 73740052385 ∧
    iter k 16389533458 ≠ iter k 147505801121 ∧
    iter k 262180990738 ≠ iter k 2359628916641 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell6_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ868
