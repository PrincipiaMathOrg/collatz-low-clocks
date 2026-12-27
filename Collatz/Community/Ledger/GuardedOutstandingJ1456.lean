set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1456.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1456, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1456 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1456.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1456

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










/-- Cell 0 at j = 1456: u = 0 + 1456*2 = 2912, B = 1677394, arrivals 78/78. -/
theorem cell0_arrivals :
    iter 78 1677394 = 1 ∧ iter 78 15096545 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1677394 ↔ P 15096545 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 45, value 13466. -/
theorem cell0_meet : iter 45 1677394 = iter 45 15096545 := by
  decide +kernel
/-- Cell 1 at j = 1456: u = 1 + 1456*4 = 5825, B = 3355282, arrivals 98/106. -/
theorem cell1_arrivals :
    iter 98 3355282 = 1 ∧ iter 106 30197537 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3355282 ↔ P 30197537 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 105, value 2. -/
theorem cell1_meet : iter 105 3355282 = iter 105 30197537 := by
  decide +kernel
/-- Cell 2 at j = 1456: u = 7 + 1456*8 = 11655, B = 6713362, arrivals 145/145. -/
theorem cell2_arrivals :
    iter 145 6713362 = 1 ∧ iter 145 60420257 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6713362 ↔ P 60420257 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 57, value 28775. -/
theorem cell2_meet : iter 57 6713362 = iter 57 60420257 := by
  decide +kernel
/-- Cell 3 at j = 1456: u = 11 + 1456*16 = 23307, B = 13424914, arrivals 108/165. -/
theorem cell3_arrivals :
    iter 108 13424914 = 1 ∧ iter 165 120824225 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13424914 ↔ P 120824225 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 13424914 ≠ iter k 120824225 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1456: u = 19 + 1456*32 = 46611, B = 26848018, arrivals 82/109. -/
theorem cell4_arrivals :
    iter 82 26848018 = 1 ∧ iter 109 241632161 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26848018 ↔ P 241632161 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 26848018 ≠ iter k 241632161 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1456: u = 3 + 1456*64 = 93187, B = 53675794, arrivals 224/83. -/
theorem cell5_arrivals :
    iter 224 53675794 = 1 ∧ iter 83 483082145 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53675794 ↔ P 483082145 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 53675794 ≠ iter k 483082145 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1456: u = 99 + 1456*128 = 186467, B = 107405074, arrivals 103/103. -/
theorem cell6_arrivals :
    iter 103 107405074 = 1 ∧ iter 103 966645665 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107405074 ↔ P 966645665 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 34, value 269120. -/
theorem cell6_meet : iter 34 107405074 = iter 34 966645665 := by
  decide +kernel
/-- Cell 7 at j = 1456: u = 35 + 1456*256 = 372771, B = 214716178, arrivals 180/180. -/
theorem cell7_arrivals :
    iter 180 214716178 = 1 ∧ iter 180 1932445601 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 214716178 ↔ P 1932445601 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 21495863. -/
theorem cell7_meet : iter 16 214716178 = iter 16 1932445601 := by
  decide +kernel
/-- Cell 8 at j = 1456: u = 419 + 1456*512 = 745891, B = 429633298, arrivals 113/113. -/
theorem cell8_arrivals :
    iter 113 429633298 = 1 ∧ iter 113 3866699681 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 429633298 ↔ P 3866699681 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 32258882. -/
theorem cell8_meet : iter 18 429633298 = iter 18 3866699681 := by
  decide +kernel
/-- Cell 9 at j = 1456: u = 675 + 1456*1024 = 1491619, B = 859172626, arrivals 114/190. -/
theorem cell9_arrivals :
    iter 114 859172626 = 1 ∧ iter 190 7732553633 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 859172626 ↔ P 7732553633 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 189, value 2. -/
theorem cell9_meet : iter 189 859172626 = iter 189 7732553633 := by
  decide +kernel
/-- Cell 10 at j = 1456: u = 163 + 1456*2048 = 2982051, B = 1717661458, arrivals 153/313. -/
theorem cell10_arrivals :
    iter 153 1717661458 = 1 ∧ iter 313 15458953121 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1717661458 ↔ P 15458953121 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 312, value 2. -/
theorem cell10_meet : iter 312 1717661458 = iter 312 15458953121 := by
  decide +kernel
/-- Cell 11 at j = 1456: u = 1187 + 1456*4096 = 5964963, B = 3435818770, arrivals 154/184. -/
theorem cell11_arrivals :
    iter 154 3435818770 = 1 ∧ iter 184 30922368929 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3435818770 ↔ P 30922368929 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 183, value 2. -/
theorem cell11_meet : iter 183 3435818770 = iter 183 30922368929 := by
  decide +kernel
/-- Cell 12 at j = 1456: u = 7331 + 1456*8192 = 11934883, B = 6874492690, arrivals 109/231. -/
theorem cell12_arrivals :
    iter 109 6874492690 = 1 ∧ iter 231 61870434209 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6874492690 ↔ P 61870434209 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 230, value 2. -/
theorem cell12_meet : iter 230 6874492690 = iter 230 61870434209 := by
  decide +kernel
/-- Cell 13 at j = 1456: u = 3235 + 1456*16384 = 23858339, B = 13742403346, arrivals 213/213. -/
theorem cell13_arrivals :
    iter 213 13742403346 = 1 ∧ iter 213 123681630113 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13742403346 ↔ P 123681630113 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 60, value 198785918. -/
theorem cell13_meet : iter 60 13742403346 = iter 60 123681630113 := by
  decide +kernel
/-- Cell 14 at j = 1456: u = 11427 + 1456*32768 = 47721635, B = 27487661842, arrivals 157/157. -/
theorem cell14_arrivals :
    iter 157 27487661842 = 1 ∧ iter 157 247388956577 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27487661842 ↔ P 247388956577 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 33, value 137748863. -/
theorem cell14_meet : iter 33 27487661842 = iter 33 247388956577 := by
  decide +kernel
/-- Cell 16 at j = 1456: u = 27811 + 1456*131072 = 190868643, B = 109940338450, arrivals 159/159. -/
theorem cell16_arrivals :
    iter 159 109940338450 = 1 ∧ iter 159 989463046049 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109940338450 ↔ P 989463046049 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 132, value 209. -/
theorem cell16_meet : iter 132 109940338450 = iter 132 989463046049 := by
  decide +kernel
/-- Cell 17 at j = 1456: u = 224419 + 1456*262144 = 381906083, B = 219977903890, arrivals 152/160. -/
theorem cell17_arrivals :
    iter 152 219977903890 = 1 ∧ iter 160 1979801135009 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 219977903890 ↔ P 1979801135009 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 159, value 2. -/
theorem cell17_meet : iter 159 219977903890 = iter 159 1979801135009 := by
  decide +kernel
/-- Cell 18 at j = 1456: u = 93347 + 1456*524288 = 763456675, B = 439751044882, arrivals 161/161. -/
theorem cell18_arrivals :
    iter 161 439751044882 = 1 ∧ iter 161 3957759403937 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 439751044882 ↔ P 3957759403937 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 73, value 258833. -/
theorem cell18_meet : iter 73 439751044882 = iter 73 3957759403937 := by
  decide +kernel
/-- Cell 28 at j = 1456: u = 409824419 + 1456*452984832 = 659955739811, B = 380134506131218, arrivals 307/307. -/
theorem cell28_arrivals :
    iter 307 380134506131218 = 1 ∧ iter 307 3421210555180961 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 380134506131218 ↔ P 3421210555180961 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 81, value 17202847655. -/
theorem cell28_meet : iter 81 380134506131218 = iter 81 3421210555180961 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 1456: [3, 4, 5]. -/
theorem never_meet_cells (k : Nat) :
    iter k 13424914 ≠ iter k 120824225 ∧
    iter k 26848018 ≠ iter k 241632161 ∧
    iter k 53675794 ≠ iter k 483082145 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell5_never_meet k⟩

end GuardedOutstandingJ1456
