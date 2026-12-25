set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1073.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1073, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1073 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1073.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1073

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










/-- Cell 0 at j = 1073: u = 0 + 1073*2 = 2146, B = 1236178, arrivals 133/133. -/
theorem cell0_arrivals :
    iter 133 1236178 = 1 ∧ iter 133 11125601 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1236178 ↔ P 11125601 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 27, value 132158. -/
theorem cell0_meet : iter 27 1236178 = iter 27 11125601 := by
  decide +kernel
/-- Cell 1 at j = 1073: u = 1 + 1073*4 = 4293, B = 2472850, arrivals 42/96. -/
theorem cell1_arrivals :
    iter 42 2472850 = 1 ∧ iter 96 22255649 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2472850 ↔ P 22255649 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 95, value 2. -/
theorem cell1_meet : iter 95 2472850 = iter 95 22255649 := by
  decide +kernel
/-- Cell 2 at j = 1073: u = 7 + 1073*8 = 8591, B = 4948498, arrivals 116/154. -/
theorem cell2_arrivals :
    iter 116 4948498 = 1 ∧ iter 154 44536481 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4948498 ↔ P 44536481 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 153, value 2. -/
theorem cell2_meet : iter 153 4948498 = iter 153 44536481 := by
  decide +kernel
/-- Cell 3 at j = 1073: u = 11 + 1073*16 = 17179, B = 9895186, arrivals 125/136. -/
theorem cell3_arrivals :
    iter 125 9895186 = 1 ∧ iter 136 89056673 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9895186 ↔ P 89056673 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 9895186 ≠ iter k 89056673 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1073: u = 19 + 1073*32 = 34355, B = 19788562, arrivals 99/80. -/
theorem cell4_arrivals :
    iter 99 19788562 = 1 ∧ iter 80 178097057 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19788562 ↔ P 178097057 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 19788562 ≠ iter k 178097057 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1073: u = 3 + 1073*64 = 68675, B = 39556882, arrivals 138/100. -/
theorem cell5_arrivals :
    iter 138 39556882 = 1 ∧ iter 100 356011937 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39556882 ↔ P 356011937 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 137, value 2. -/
theorem cell5_meet : iter 137 39556882 = iter 137 356011937 := by
  decide +kernel
/-- Cell 6 at j = 1073: u = 99 + 1073*128 = 137443, B = 79167250, arrivals 128/147. -/
theorem cell6_arrivals :
    iter 128 79167250 = 1 ∧ iter 147 712505249 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79167250 ↔ P 712505249 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 79167250 ≠ iter k 712505249 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1073: u = 35 + 1073*256 = 274723, B = 158240530, arrivals 167/167. -/
theorem cell7_arrivals :
    iter 167 158240530 = 1 ∧ iter 167 1424164769 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 158240530 ↔ P 1424164769 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 23762882. -/
theorem cell7_meet : iter 17 158240530 = iter 17 1424164769 := by
  decide +kernel
/-- Cell 8 at j = 1073: u = 419 + 1073*512 = 549795, B = 316682002, arrivals 133/133. -/
theorem cell8_arrivals :
    iter 133 316682002 = 1 ∧ iter 133 2850138017 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 316682002 ↔ P 2850138017 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 26750216. -/
theorem cell8_meet : iter 21 316682002 = iter 21 2850138017 := by
  decide +kernel
/-- Cell 9 at j = 1073: u = 675 + 1073*1024 = 1099427, B = 633270034, arrivals 142/142. -/
theorem cell9_arrivals :
    iter 142 633270034 = 1 ∧ iter 142 5699430305 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 633270034 ↔ P 5699430305 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 22, value 26746247. -/
theorem cell9_meet : iter 22 633270034 = iter 22 5699430305 := by
  decide +kernel
/-- Cell 10 at j = 1073: u = 163 + 1073*2048 = 2197667, B = 1265856274, arrivals 86/105. -/
theorem cell10_arrivals :
    iter 86 1265856274 = 1 ∧ iter 105 11392706465 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1265856274 ↔ P 11392706465 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1265856274 ≠ iter k 11392706465 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1073: u = 1187 + 1073*4096 = 4396195, B = 2532208402, arrivals 201/125. -/
theorem cell11_arrivals :
    iter 201 2532208402 = 1 ∧ iter 125 22789875617 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2532208402 ↔ P 22789875617 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 200, value 2. -/
theorem cell11_meet : iter 200 2532208402 = iter 200 22789875617 := by
  decide +kernel
/-- Cell 12 at j = 1073: u = 7331 + 1073*8192 = 8797347, B = 5067271954, arrivals 88/153. -/
theorem cell12_arrivals :
    iter 88 5067271954 = 1 ∧ iter 153 45605447585 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5067271954 ↔ P 45605447585 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5067271954 ≠ iter k 45605447585 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1073: u = 3235 + 1073*16384 = 17583267, B = 10127961874, arrivals 138/192. -/
theorem cell13_arrivals :
    iter 138 10127961874 = 1 ∧ iter 192 91151656865 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10127961874 ↔ P 91151656865 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 191, value 2. -/
theorem cell13_meet : iter 191 10127961874 = iter 191 91151656865 := by
  decide +kernel
/-- Cell 14 at j = 1073: u = 11427 + 1073*32768 = 35171491, B = 20258778898, arrivals 174/174. -/
theorem cell14_arrivals :
    iter 174 20258778898 = 1 ∧ iter 174 182329010081 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20258778898 ↔ P 182329010081 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 60, value 32560697. -/
theorem cell14_meet : iter 60 20258778898 = iter 60 182329010081 := by
  decide +kernel
/-- Cell 16 at j = 1073: u = 27811 + 1073*131072 = 140668067, B = 81024806674, arrivals 195/195. -/
theorem cell16_arrivals :
    iter 195 81024806674 = 1 ∧ iter 195 729223260065 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81024806674 ↔ P 729223260065 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 43, value 96355064. -/
theorem cell16_meet : iter 43 81024806674 = iter 43 729223260065 := by
  decide +kernel
/-- Cell 17 at j = 1073: u = 224419 + 1073*262144 = 281504931, B = 162146840338, arrivals 139/126. -/
theorem cell17_arrivals :
    iter 139 162146840338 = 1 ∧ iter 126 1459321563041 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 162146840338 ↔ P 1459321563041 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 162146840338 ≠ iter k 1459321563041 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1073: u = 93347 + 1073*524288 = 562654371, B = 324088917778, arrivals 170/159. -/
theorem cell18_arrivals :
    iter 170 324088917778 = 1 ∧ iter 159 2916800260001 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 324088917778 ↔ P 2916800260001 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 324088917778 ≠ iter k 2916800260001 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1073: u = 409824419 + 1073*452984832 = 486462549155, B = 280202428313362, arrivals 202/202. -/
theorem cell28_arrivals :
    iter 202 280202428313362 = 1 ∧ iter 202 2521821854820257 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 280202428313362 ↔ P 2521821854820257 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 39, value 65820836000. -/
theorem cell28_meet : iter 39 280202428313362 = iter 39 2521821854820257 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1073: [3, 4, 6, 10, 12, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9895186 ≠ iter k 89056673 ∧
    iter k 19788562 ≠ iter k 178097057 ∧
    iter k 79167250 ≠ iter k 712505249 ∧
    iter k 1265856274 ≠ iter k 11392706465 ∧
    iter k 5067271954 ≠ iter k 45605447585 ∧
    iter k 162146840338 ≠ iter k 1459321563041 ∧
    iter k 324088917778 ≠ iter k 2916800260001 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1073
