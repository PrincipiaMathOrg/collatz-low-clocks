set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4095.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4095, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4095 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4095.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4095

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










/-- Cell 0 at j = 4095: u = 0 + 4095*2 = 8190, B = 4717522, arrivals 146/116. -/
theorem cell0_arrivals :
    iter 146 4717522 = 1 ∧ iter 116 42457697 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4717522 ↔ P 42457697 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 145, value 2. -/
theorem cell0_meet : iter 145 4717522 = iter 145 42457697 := by
  decide +kernel
/-- Cell 1 at j = 4095: u = 1 + 4095*4 = 16381, B = 9435538, arrivals 128/101. -/
theorem cell1_arrivals :
    iter 128 9435538 = 1 ∧ iter 101 84919841 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9435538 ↔ P 84919841 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9435538 ≠ iter k 84919841 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4095: u = 7 + 4095*8 = 32767, B = 18873874, arrivals 118/118. -/
theorem cell2_arrivals :
    iter 118 18873874 = 1 ∧ iter 118 169864865 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18873874 ↔ P 169864865 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 95, value 344. -/
theorem cell2_meet : iter 95 18873874 = iter 95 169864865 := by
  decide +kernel
/-- Cell 3 at j = 4095: u = 11 + 4095*16 = 65531, B = 37745938, arrivals 149/122. -/
theorem cell3_arrivals :
    iter 149 37745938 = 1 ∧ iter 122 339713441 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37745938 ↔ P 339713441 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 37745938 ≠ iter k 339713441 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4095: u = 19 + 4095*32 = 131059, B = 75490066, arrivals 196/196. -/
theorem cell4_arrivals :
    iter 196 75490066 = 1 ∧ iter 196 679410593 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75490066 ↔ P 679410593 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 70, value 28793. -/
theorem cell4_meet : iter 70 75490066 = iter 70 679410593 := by
  decide +kernel
/-- Cell 5 at j = 4095: u = 3 + 4095*64 = 262083, B = 150959890, arrivals 94/151. -/
theorem cell5_arrivals :
    iter 94 150959890 = 1 ∧ iter 151 1358639009 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150959890 ↔ P 1358639009 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 150959890 ≠ iter k 1358639009 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 4095: u = 99 + 4095*128 = 524259, B = 301973266, arrivals 174/114. -/
theorem cell6_arrivals :
    iter 174 301973266 = 1 ∧ iter 114 2717759393 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 301973266 ↔ P 2717759393 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 173, value 2. -/
theorem cell6_meet : iter 173 301973266 = iter 173 2717759393 := by
  decide +kernel
/-- Cell 7 at j = 4095: u = 35 + 4095*256 = 1048355, B = 603852562, arrivals 237/237. -/
theorem cell7_arrivals :
    iter 237 603852562 = 1 ∧ iter 237 5434673057 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 603852562 ↔ P 5434673057 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 136020242. -/
theorem cell7_meet : iter 18 603852562 = iter 18 5434673057 := by
  decide +kernel
/-- Cell 8 at j = 4095: u = 419 + 4095*512 = 2097059, B = 1207906066, arrivals 176/181. -/
theorem cell8_arrivals :
    iter 176 1207906066 = 1 ∧ iter 181 10871154593 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1207906066 ↔ P 10871154593 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1207906066 ≠ iter k 10871154593 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 4095: u = 675 + 4095*1024 = 4193955, B = 2415718162, arrivals 128/98. -/
theorem cell9_arrivals :
    iter 128 2415718162 = 1 ∧ iter 98 21741463457 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2415718162 ↔ P 21741463457 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 127, value 2. -/
theorem cell9_meet : iter 127 2415718162 = iter 127 21741463457 := by
  decide +kernel
/-- Cell 10 at j = 4095: u = 163 + 4095*2048 = 8386723, B = 4830752530, arrivals 156/156. -/
theorem cell10_arrivals :
    iter 156 4830752530 = 1 ∧ iter 156 43476772769 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4830752530 ↔ P 43476772769 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 150, value 20. -/
theorem cell10_meet : iter 150 4830752530 = iter 150 43476772769 := by
  decide +kernel
/-- Cell 11 at j = 4095: u = 1187 + 4095*4096 = 16774307, B = 9662000914, arrivals 195/195. -/
theorem cell11_arrivals :
    iter 195 9662000914 = 1 ∧ iter 195 86958008225 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9662000914 ↔ P 86958008225 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 49, value 43626458. -/
theorem cell11_meet : iter 49 9662000914 = iter 49 86958008225 := by
  decide +kernel
/-- Cell 12 at j = 4095: u = 7331 + 4095*8192 = 33553571, B = 19326856978, arrivals 185/288. -/
theorem cell12_arrivals :
    iter 185 19326856978 = 1 ∧ iter 288 173941712801 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19326856978 ↔ P 173941712801 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19326856978 ≠ iter k 173941712801 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4095: u = 3235 + 4095*16384 = 67095715, B = 38647131922, arrivals 129/327. -/
theorem cell13_arrivals :
    iter 129 38647131922 = 1 ∧ iter 327 347824187297 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38647131922 ↔ P 347824187297 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 326, value 2. -/
theorem cell13_meet : iter 326 38647131922 = iter 326 347824187297 := by
  decide +kernel
/-- Cell 14 at j = 4095: u = 11427 + 4095*32768 = 134196387, B = 77297118994, arrivals 168/133. -/
theorem cell14_arrivals :
    iter 168 77297118994 = 1 ∧ iter 133 695674070945 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77297118994 ↔ P 695674070945 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 77297118994 ≠ iter k 695674070945 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4095: u = 27811 + 4095*131072 = 536767651, B = 309178167058, arrivals 132/162. -/
theorem cell16_arrivals :
    iter 132 309178167058 = 1 ∧ iter 162 2782603503521 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 309178167058 ↔ P 2782603503521 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 161, value 2. -/
theorem cell16_meet : iter 161 309178167058 = iter 161 2782603503521 := by
  decide +kernel
/-- Cell 17 at j = 4095: u = 224419 + 4095*262144 = 1073704099, B = 618453561106, arrivals 133/185. -/
theorem cell17_arrivals :
    iter 133 618453561106 = 1 ∧ iter 185 5566082049953 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 618453561106 ↔ P 5566082049953 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 184, value 2. -/
theorem cell17_meet : iter 184 618453561106 = iter 184 5566082049953 := by
  decide +kernel
/-- Cell 18 at j = 4095: u = 93347 + 4095*524288 = 2147052707, B = 1236702359314, arrivals 202/126. -/
theorem cell18_arrivals :
    iter 202 1236702359314 = 1 ∧ iter 126 11130321233825 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1236702359314 ↔ P 11130321233825 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 201, value 2. -/
theorem cell18_meet : iter 201 1236702359314 = iter 201 11130321233825 := by
  decide +kernel
/-- Cell 28 at j = 4095: u = 409824419 + 4095*452984832 = 1855382711459, B = 1068700441800466, arrivals 177/215. -/
theorem cell28_arrivals :
    iter 177 1068700441800466 = 1 ∧ iter 215 9618303976204193 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1068700441800466 ↔ P 9618303976204193 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 214, value 2. -/
theorem cell28_meet : iter 214 1068700441800466 = iter 214 9618303976204193 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 4095: [1, 3, 5, 8, 12, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9435538 ≠ iter k 84919841 ∧
    iter k 37745938 ≠ iter k 339713441 ∧
    iter k 150959890 ≠ iter k 1358639009 ∧
    iter k 1207906066 ≠ iter k 10871154593 ∧
    iter k 19326856978 ≠ iter k 173941712801 ∧
    iter k 77297118994 ≠ iter k 695674070945 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell8_never_meet k, cell12_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ4095
