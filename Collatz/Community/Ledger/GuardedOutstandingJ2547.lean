set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2547.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2547, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2547 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2547.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2547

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










/-- Cell 0 at j = 2547: u = 0 + 2547*2 = 5094, B = 2934226, arrivals 101/85. -/
theorem cell0_arrivals :
    iter 101 2934226 = 1 ∧ iter 85 26408033 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2934226 ↔ P 26408033 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 100, value 2. -/
theorem cell0_meet : iter 100 2934226 = iter 100 26408033 := by
  decide +kernel
/-- Cell 1 at j = 2547: u = 1 + 2547*4 = 10189, B = 5868946, arrivals 64/132. -/
theorem cell1_arrivals :
    iter 64 5868946 = 1 ∧ iter 132 52820513 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5868946 ↔ P 52820513 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 131, value 2. -/
theorem cell1_meet : iter 131 5868946 = iter 131 52820513 := by
  decide +kernel
/-- Cell 2 at j = 2547: u = 7 + 2547*8 = 20383, B = 11740690, arrivals 65/103. -/
theorem cell2_arrivals :
    iter 65 11740690 = 1 ∧ iter 103 105666209 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11740690 ↔ P 105666209 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 102, value 2. -/
theorem cell2_meet : iter 102 11740690 = iter 102 105666209 := by
  decide +kernel
/-- Cell 3 at j = 2547: u = 11 + 2547*16 = 40763, B = 23479570, arrivals 104/104. -/
theorem cell3_arrivals :
    iter 104 23479570 = 1 ∧ iter 104 211316129 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23479570 ↔ P 211316129 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 53, value 59636. -/
theorem cell3_meet : iter 53 23479570 = iter 53 211316129 := by
  decide +kernel
/-- Cell 4 at j = 2547: u = 19 + 2547*32 = 81523, B = 46957330, arrivals 105/357. -/
theorem cell4_arrivals :
    iter 105 46957330 = 1 ∧ iter 357 422615969 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46957330 ↔ P 422615969 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 356, value 2. -/
theorem cell4_meet : iter 356 46957330 = iter 356 422615969 := by
  decide +kernel
/-- Cell 5 at j = 2547: u = 3 + 2547*64 = 163011, B = 93894418, arrivals 106/190. -/
theorem cell5_arrivals :
    iter 106 93894418 = 1 ∧ iter 190 845049761 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93894418 ↔ P 845049761 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 189, value 2. -/
theorem cell5_meet : iter 189 93894418 = iter 189 845049761 := by
  decide +kernel
/-- Cell 6 at j = 2547: u = 99 + 2547*128 = 326115, B = 187842322, arrivals 256/107. -/
theorem cell6_arrivals :
    iter 256 187842322 = 1 ∧ iter 107 1690580897 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 187842322 ↔ P 1690580897 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 187842322 ≠ iter k 1690580897 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2547: u = 35 + 2547*256 = 652067, B = 375590674, arrivals 230/230. -/
theorem cell7_arrivals :
    iter 230 375590674 = 1 ∧ iter 230 3380316065 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 375590674 ↔ P 3380316065 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 126904988. -/
theorem cell7_meet : iter 19 375590674 = iter 19 3380316065 := by
  decide +kernel
/-- Cell 8 at j = 2547: u = 419 + 2547*512 = 1304483, B = 751382290, arrivals 212/166. -/
theorem cell8_arrivals :
    iter 212 751382290 = 1 ∧ iter 166 6762440609 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 751382290 ↔ P 6762440609 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 211, value 2. -/
theorem cell8_meet : iter 211 751382290 = iter 211 6762440609 := by
  decide +kernel
/-- Cell 9 at j = 2547: u = 675 + 2547*1024 = 2608803, B = 1502670610, arrivals 110/137. -/
theorem cell9_arrivals :
    iter 110 1502670610 = 1 ∧ iter 137 13524035489 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1502670610 ↔ P 13524035489 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1502670610 ≠ iter k 13524035489 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2547: u = 163 + 2547*2048 = 5216419, B = 3004657426, arrivals 168/111. -/
theorem cell10_arrivals :
    iter 168 3004657426 = 1 ∧ iter 111 27041916833 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3004657426 ↔ P 27041916833 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3004657426 ≠ iter k 27041916833 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2547: u = 1187 + 2547*4096 = 10433699, B = 6009810706, arrivals 142/142. -/
theorem cell11_arrivals :
    iter 142 6009810706 = 1 ∧ iter 142 54088296353 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6009810706 ↔ P 54088296353 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 104, value 5744. -/
theorem cell11_meet : iter 104 6009810706 = iter 104 54088296353 := by
  decide +kernel
/-- Cell 12 at j = 2547: u = 7331 + 2547*8192 = 20872355, B = 12022476562, arrivals 170/170. -/
theorem cell12_arrivals :
    iter 170 12022476562 = 1 ∧ iter 170 108202289057 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12022476562 ↔ P 108202289057 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 82, value 3359. -/
theorem cell12_meet : iter 82 12022476562 = iter 82 108202289057 := by
  decide +kernel
/-- Cell 13 at j = 2547: u = 3235 + 2547*16384 = 41733283, B = 24038371090, arrivals 114/255. -/
theorem cell13_arrivals :
    iter 114 24038371090 = 1 ∧ iter 255 216345339809 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24038371090 ↔ P 216345339809 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 24038371090 ≠ iter k 216345339809 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2547: u = 11427 + 2547*32768 = 83471523, B = 48079597330, arrivals 115/172. -/
theorem cell14_arrivals :
    iter 115 48079597330 = 1 ∧ iter 172 432716375969 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48079597330 ↔ P 432716375969 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 48079597330 ≠ iter k 432716375969 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2547: u = 27811 + 2547*131072 = 333868195, B = 192308080402, arrivals 117/201. -/
theorem cell16_arrivals :
    iter 117 192308080402 = 1 ∧ iter 201 1730772723617 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 192308080402 ↔ P 1730772723617 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 200, value 2. -/
theorem cell16_meet : iter 200 192308080402 = iter 200 1730772723617 := by
  decide +kernel
/-- Cell 17 at j = 2547: u = 224419 + 2547*262144 = 667905187, B = 384713387794, arrivals 221/221. -/
theorem cell17_arrivals :
    iter 221 384713387794 = 1 ∧ iter 221 3462420490145 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 384713387794 ↔ P 3462420490145 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 50, value 96504515. -/
theorem cell17_meet : iter 50 384713387794 = iter 50 3462420490145 := by
  decide +kernel
/-- Cell 18 at j = 2547: u = 93347 + 2547*524288 = 1335454883, B = 769222012690, arrivals 119/260. -/
theorem cell18_arrivals :
    iter 119 769222012690 = 1 ∧ iter 260 6922998114209 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 769222012690 ↔ P 6922998114209 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 769222012690 ≠ iter k 6922998114209 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2547: u = 409824419 + 2547*452984832 = 1154162191523, B = 664797422317330, arrivals 227/227. -/
theorem cell28_arrivals :
    iter 227 664797422317330 = 1 ∧ iter 227 5983176800855969 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 664797422317330 ↔ P 5983176800855969 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 64, value 66780513686. -/
theorem cell28_meet : iter 64 664797422317330 = iter 64 5983176800855969 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2547: [6, 9, 10, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 187842322 ≠ iter k 1690580897 ∧
    iter k 1502670610 ≠ iter k 13524035489 ∧
    iter k 3004657426 ≠ iter k 27041916833 ∧
    iter k 24038371090 ≠ iter k 216345339809 ∧
    iter k 48079597330 ≠ iter k 432716375969 ∧
    iter k 769222012690 ≠ iter k 6922998114209 :=
  ⟨cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2547
