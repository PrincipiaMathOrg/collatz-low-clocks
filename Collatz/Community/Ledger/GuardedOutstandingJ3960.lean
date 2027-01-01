set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3960.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3960, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3960 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3960.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3960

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










/-- Cell 0 at j = 3960: u = 0 + 3960*2 = 7920, B = 4562002, arrivals 146/146. -/
theorem cell0_arrivals :
    iter 146 4562002 = 1 ∧ iter 146 41058017 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4562002 ↔ P 41058017 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 20, value 770708. -/
theorem cell0_meet : iter 20 4562002 = iter 20 41058017 := by
  decide +kernel
/-- Cell 1 at j = 3960: u = 1 + 3960*4 = 15841, B = 9124498, arrivals 147/147. -/
theorem cell1_arrivals :
    iter 147 9124498 = 1 ∧ iter 147 82120481 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9124498 ↔ P 82120481 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 29, value 731612. -/
theorem cell1_meet : iter 29 9124498 = iter 29 82120481 := by
  decide +kernel
/-- Cell 2 at j = 3960: u = 7 + 3960*8 = 31687, B = 18251794, arrivals 59/259. -/
theorem cell2_arrivals :
    iter 59 18251794 = 1 ∧ iter 259 164266145 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18251794 ↔ P 164266145 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 258, value 2. -/
theorem cell2_meet : iter 258 18251794 = iter 258 164266145 := by
  decide +kernel
/-- Cell 3 at j = 3960: u = 11 + 3960*16 = 63371, B = 36501778, arrivals 111/111. -/
theorem cell3_arrivals :
    iter 111 36501778 = 1 ∧ iter 111 328516001 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36501778 ↔ P 328516001 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 31, value 6585167. -/
theorem cell3_meet : iter 31 36501778 = iter 31 328516001 := by
  decide +kernel
/-- Cell 4 at j = 3960: u = 19 + 3960*32 = 126739, B = 73001746, arrivals 123/96. -/
theorem cell4_arrivals :
    iter 123 73001746 = 1 ∧ iter 96 657015713 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73001746 ↔ P 657015713 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 73001746 ≠ iter k 657015713 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3960: u = 3 + 3960*64 = 253443, B = 145983250, arrivals 97/97. -/
theorem cell5_arrivals :
    iter 97 145983250 = 1 ∧ iter 97 1313849249 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145983250 ↔ P 1313849249 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 27, value 5202245. -/
theorem cell5_meet : iter 27 145983250 = iter 27 1313849249 := by
  decide +kernel
/-- Cell 6 at j = 3960: u = 99 + 3960*128 = 506979, B = 292019986, arrivals 190/190. -/
theorem cell6_arrivals :
    iter 190 292019986 = 1 ∧ iter 190 2628179873 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 292019986 ↔ P 2628179873 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 100, value 4466. -/
theorem cell6_meet : iter 100 292019986 = iter 100 2628179873 := by
  decide +kernel
/-- Cell 7 at j = 3960: u = 35 + 3960*256 = 1013795, B = 583946002, arrivals 134/134. -/
theorem cell7_arrivals :
    iter 134 583946002 = 1 ∧ iter 134 5255514017 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 583946002 ↔ P 5255514017 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 58460537. -/
theorem cell7_meet : iter 16 583946002 = iter 16 5255514017 := by
  decide +kernel
/-- Cell 8 at j = 3960: u = 419 + 3960*512 = 2027939, B = 1168092946, arrivals 100/100. -/
theorem cell8_arrivals :
    iter 100 1168092946 = 1 ∧ iter 100 10512836513 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1168092946 ↔ P 10512836513 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 87705893. -/
theorem cell8_meet : iter 18 1168092946 = iter 18 10512836513 := by
  decide +kernel
/-- Cell 9 at j = 3960: u = 675 + 3960*1024 = 4055715, B = 2336091922, arrivals 155/155. -/
theorem cell9_arrivals :
    iter 155 2336091922 = 1 ∧ iter 155 21024827297 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2336091922 ↔ P 21024827297 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 89, value 47. -/
theorem cell9_meet : iter 89 2336091922 = iter 89 21024827297 := by
  decide +kernel
/-- Cell 10 at j = 3960: u = 163 + 3960*2048 = 8110243, B = 4671500050, arrivals 156/221. -/
theorem cell10_arrivals :
    iter 156 4671500050 = 1 ∧ iter 221 42043500449 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4671500050 ↔ P 42043500449 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4671500050 ≠ iter k 42043500449 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3960: u = 1187 + 3960*4096 = 16221347, B = 9343495954, arrivals 249/249. -/
theorem cell11_arrivals :
    iter 249 9343495954 = 1 ∧ iter 249 84091463585 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9343495954 ↔ P 84091463585 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 38, value 39506942. -/
theorem cell11_meet : iter 38 9343495954 = iter 38 84091463585 := by
  decide +kernel
/-- Cell 12 at j = 3960: u = 7331 + 3960*8192 = 32447651, B = 18689847058, arrivals 104/139. -/
theorem cell12_arrivals :
    iter 104 18689847058 = 1 ∧ iter 139 168208623521 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18689847058 ↔ P 168208623521 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18689847058 ≠ iter k 168208623521 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3960: u = 3235 + 3960*16384 = 64883875, B = 37373112082, arrivals 140/140. -/
theorem cell13_arrivals :
    iter 140 37373112082 = 1 ∧ iter 140 336358008737 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37373112082 ↔ P 336358008737 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 73, value 593930. -/
theorem cell13_meet : iter 73 37373112082 = iter 73 336358008737 := by
  decide +kernel
/-- Cell 14 at j = 3960: u = 11427 + 3960*32768 = 129772707, B = 74749079314, arrivals 106/106. -/
theorem cell14_arrivals :
    iter 106 74749079314 = 1 ∧ iter 106 672741713825 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74749079314 ↔ P 672741713825 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 38, value 35117804. -/
theorem cell14_meet : iter 38 74749079314 = iter 38 672741713825 := by
  decide +kernel
/-- Cell 16 at j = 3960: u = 27811 + 3960*131072 = 519072931, B = 298986008338, arrivals 124/189. -/
theorem cell16_arrivals :
    iter 124 298986008338 = 1 ∧ iter 189 2690874075041 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 298986008338 ↔ P 2690874075041 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 298986008338 ≠ iter k 2690874075041 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3960: u = 224419 + 3960*262144 = 1038314659, B = 598069243666, arrivals 163/201. -/
theorem cell17_arrivals :
    iter 163 598069243666 = 1 ∧ iter 201 5382623192993 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 598069243666 ↔ P 5382623192993 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 200, value 2. -/
theorem cell17_meet : iter 200 598069243666 = iter 200 5382623192993 := by
  decide +kernel
/-- Cell 18 at j = 3960: u = 93347 + 3960*524288 = 2076273827, B = 1195933724434, arrivals 191/126. -/
theorem cell18_arrivals :
    iter 191 1195933724434 = 1 ∧ iter 126 10763403519905 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1195933724434 ↔ P 10763403519905 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1195933724434 ≠ iter k 10763403519905 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3960: u = 409824419 + 3960*452984832 = 1794229759139, B = 1033476341264146, arrivals 180/291. -/
theorem cell28_arrivals :
    iter 180 1033476341264146 = 1 ∧ iter 291 9301287071377313 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1033476341264146 ↔ P 9301287071377313 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1033476341264146 ≠ iter k 9301287071377313 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 3960: [4, 10, 12, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 73001746 ≠ iter k 657015713 ∧
    iter k 4671500050 ≠ iter k 42043500449 ∧
    iter k 18689847058 ≠ iter k 168208623521 ∧
    iter k 298986008338 ≠ iter k 2690874075041 ∧
    iter k 1195933724434 ≠ iter k 10763403519905 ∧
    iter k 1033476341264146 ≠ iter k 9301287071377313 :=
  ⟨cell4_never_meet k, cell10_never_meet k, cell12_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3960
