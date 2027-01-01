set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3903.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3903, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3903 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3903.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3903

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










/-- Cell 0 at j = 3903: u = 0 + 3903*2 = 7806, B = 4496338, arrivals 192/92. -/
theorem cell0_arrivals :
    iter 192 4496338 = 1 ∧ iter 92 40467041 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4496338 ↔ P 40467041 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 191, value 2. -/
theorem cell0_meet : iter 191 4496338 = iter 191 40467041 := by
  decide +kernel
/-- Cell 1 at j = 3903: u = 1 + 3903*4 = 15613, B = 8993170, arrivals 112/77. -/
theorem cell1_arrivals :
    iter 112 8993170 = 1 ∧ iter 77 80938529 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8993170 ↔ P 80938529 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8993170 ≠ iter k 80938529 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3903: u = 7 + 3903*8 = 31231, B = 17989138, arrivals 167/167. -/
theorem cell2_arrivals :
    iter 167 17989138 = 1 ∧ iter 167 161902241 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17989138 ↔ P 161902241 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 42, value 42788. -/
theorem cell2_meet : iter 42 17989138 = iter 42 161902241 := by
  decide +kernel
/-- Cell 3 at j = 3903: u = 11 + 3903*16 = 62459, B = 35976466, arrivals 195/114. -/
theorem cell3_arrivals :
    iter 195 35976466 = 1 ∧ iter 114 323788193 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35976466 ↔ P 323788193 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 35976466 ≠ iter k 323788193 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3903: u = 19 + 3903*32 = 124915, B = 71951122, arrivals 142/142. -/
theorem cell4_arrivals :
    iter 142 71951122 = 1 ∧ iter 142 647560097 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71951122 ↔ P 647560097 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 63, value 14456. -/
theorem cell4_meet : iter 63 71951122 = iter 63 647560097 := by
  decide +kernel
/-- Cell 5 at j = 3903: u = 3 + 3903*64 = 249795, B = 143882002, arrivals 81/189. -/
theorem cell5_arrivals :
    iter 81 143882002 = 1 ∧ iter 189 1294938017 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143882002 ↔ P 1294938017 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 188, value 2. -/
theorem cell5_meet : iter 188 143882002 = iter 188 1294938017 := by
  decide +kernel
/-- Cell 6 at j = 3903: u = 99 + 3903*128 = 499683, B = 287817490, arrivals 133/171. -/
theorem cell6_arrivals :
    iter 133 287817490 = 1 ∧ iter 171 2590357409 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 287817490 ↔ P 2590357409 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 170, value 2. -/
theorem cell6_meet : iter 170 287817490 = iter 170 2590357409 := by
  decide +kernel
/-- Cell 7 at j = 3903: u = 35 + 3903*256 = 999203, B = 575541010, arrivals 167/167. -/
theorem cell7_arrivals :
    iter 167 575541010 = 1 ∧ iter 167 5179869089 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 575541010 ↔ P 5179869089 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 129642950. -/
theorem cell7_meet : iter 18 575541010 = iter 18 5179869089 := by
  decide +kernel
/-- Cell 8 at j = 3903: u = 419 + 3903*512 = 1998755, B = 1151282962, arrivals 100/100. -/
theorem cell8_arrivals :
    iter 100 1151282962 = 1 ∧ iter 100 10361546657 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1151282962 ↔ P 10361546657 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 35, value 4327067. -/
theorem cell8_meet : iter 35 1151282962 = iter 35 10361546657 := by
  decide +kernel
/-- Cell 9 at j = 3903: u = 675 + 3903*1024 = 3997347, B = 2302471954, arrivals 155/147. -/
theorem cell9_arrivals :
    iter 155 2302471954 = 1 ∧ iter 147 20722247585 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2302471954 ↔ P 20722247585 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 154, value 2. -/
theorem cell9_meet : iter 154 2302471954 = iter 154 20722247585 := by
  decide +kernel
/-- Cell 10 at j = 3903: u = 163 + 3903*2048 = 7993507, B = 4604260114, arrivals 102/156. -/
theorem cell10_arrivals :
    iter 102 4604260114 = 1 ∧ iter 156 41438341025 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4604260114 ↔ P 41438341025 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 155, value 2. -/
theorem cell10_meet : iter 155 4604260114 = iter 155 41438341025 := by
  decide +kernel
/-- Cell 11 at j = 3903: u = 1187 + 3903*4096 = 15987875, B = 9209016082, arrivals 87/157. -/
theorem cell11_arrivals :
    iter 87 9209016082 = 1 ∧ iter 157 82881144737 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9209016082 ↔ P 82881144737 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 156, value 2. -/
theorem cell11_meet : iter 156 9209016082 = iter 156 82881144737 := by
  decide +kernel
/-- Cell 12 at j = 3903: u = 7331 + 3903*8192 = 31980707, B = 18420887314, arrivals 104/150. -/
theorem cell12_arrivals :
    iter 104 18420887314 = 1 ∧ iter 150 165787985825 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18420887314 ↔ P 165787985825 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 149, value 2. -/
theorem cell12_meet : iter 149 18420887314 = iter 149 165787985825 := by
  decide +kernel
/-- Cell 13 at j = 3903: u = 3235 + 3903*16384 = 63949987, B = 36835192594, arrivals 140/140. -/
theorem cell13_arrivals :
    iter 140 36835192594 = 1 ∧ iter 140 331516733345 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36835192594 ↔ P 331516733345 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 94, value 49448. -/
theorem cell13_meet : iter 94 36835192594 = iter 94 331516733345 := by
  decide +kernel
/-- Cell 14 at j = 3903: u = 11427 + 3903*32768 = 127904931, B = 73673240338, arrivals 160/198. -/
theorem cell14_arrivals :
    iter 160 73673240338 = 1 ∧ iter 198 663059163041 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73673240338 ↔ P 663059163041 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 197, value 2. -/
theorem cell14_meet : iter 197 73673240338 = iter 197 663059163041 := by
  decide +kernel
/-- Cell 16 at j = 3903: u = 27811 + 3903*131072 = 511601827, B = 294682652434, arrivals 165/227. -/
theorem cell16_arrivals :
    iter 165 294682652434 = 1 ∧ iter 227 2652143871905 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 294682652434 ↔ P 2652143871905 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 226, value 2. -/
theorem cell16_meet : iter 226 294682652434 = iter 226 2652143871905 := by
  decide +kernel
/-- Cell 17 at j = 3903: u = 224419 + 3903*262144 = 1023372451, B = 589462531858, arrivals 155/285. -/
theorem cell17_arrivals :
    iter 155 589462531858 = 1 ∧ iter 285 5305162786721 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 589462531858 ↔ P 5305162786721 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 284, value 2. -/
theorem cell17_meet : iter 284 589462531858 = iter 284 5305162786721 := by
  decide +kernel
/-- Cell 18 at j = 3903: u = 93347 + 3903*524288 = 2046389411, B = 1178720300818, arrivals 164/178. -/
theorem cell18_arrivals :
    iter 164 1178720300818 = 1 ∧ iter 178 10608482707361 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1178720300818 ↔ P 10608482707361 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 177, value 2. -/
theorem cell18_meet : iter 177 1178720300818 = iter 177 10608482707361 := by
  decide +kernel
/-- Cell 28 at j = 3903: u = 409824419 + 3903*452984832 = 1768409623715, B = 1018603943259922, arrivals 234/207. -/
theorem cell28_arrivals :
    iter 234 1018603943259922 = 1 ∧ iter 207 9167435489339297 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1018603943259922 ↔ P 9167435489339297 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1018603943259922 ≠ iter k 9167435489339297 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 3 opposite-parity cells at j = 3903: [1, 3, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8993170 ≠ iter k 80938529 ∧
    iter k 35976466 ≠ iter k 323788193 ∧
    iter k 1018603943259922 ≠ iter k 9167435489339297 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3903
