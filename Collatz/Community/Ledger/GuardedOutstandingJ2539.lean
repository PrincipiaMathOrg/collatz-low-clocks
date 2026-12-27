set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2539.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2539, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2539 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2539.  For the 1 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2539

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










/-- Cell 0 at j = 2539: u = 0 + 2539*2 = 5078, B = 2925010, arrivals 131/147. -/
theorem cell0_arrivals :
    iter 131 2925010 = 1 ∧ iter 147 26325089 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2925010 ↔ P 26325089 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 146, value 2. -/
theorem cell0_meet : iter 146 2925010 = iter 146 26325089 := by
  decide +kernel
/-- Cell 1 at j = 2539: u = 1 + 2539*4 = 10157, B = 5850514, arrivals 116/140. -/
theorem cell1_arrivals :
    iter 116 5850514 = 1 ∧ iter 140 52654625 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5850514 ↔ P 52654625 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 139, value 2. -/
theorem cell1_meet : iter 139 5850514 = iter 139 52654625 := by
  decide +kernel
/-- Cell 2 at j = 2539: u = 7 + 2539*8 = 20319, B = 11703826, arrivals 65/133. -/
theorem cell2_arrivals :
    iter 65 11703826 = 1 ∧ iter 133 105334433 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11703826 ↔ P 105334433 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 132, value 2. -/
theorem cell2_meet : iter 132 11703826 = iter 132 105334433 := by
  decide +kernel
/-- Cell 3 at j = 2539: u = 11 + 2539*16 = 40635, B = 23405842, arrivals 104/104. -/
theorem cell3_arrivals :
    iter 104 23405842 = 1 ∧ iter 104 210652577 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23405842 ↔ P 210652577 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 23, value 1482824. -/
theorem cell3_meet : iter 23 23405842 = iter 23 210652577 := by
  decide +kernel
/-- Cell 4 at j = 2539: u = 19 + 2539*32 = 81267, B = 46809874, arrivals 119/143. -/
theorem cell4_arrivals :
    iter 119 46809874 = 1 ∧ iter 143 421288865 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46809874 ↔ P 421288865 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 142, value 2. -/
theorem cell4_meet : iter 142 46809874 = iter 142 421288865 := by
  decide +kernel
/-- Cell 5 at j = 2539: u = 3 + 2539*64 = 162499, B = 93599506, arrivals 228/228. -/
theorem cell5_arrivals :
    iter 228 93599506 = 1 ∧ iter 228 842395553 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93599506 ↔ P 842395553 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 60, value 1353935. -/
theorem cell5_meet : iter 60 93599506 = iter 60 842395553 := by
  decide +kernel
/-- Cell 6 at j = 2539: u = 99 + 2539*128 = 325091, B = 187252498, arrivals 153/191. -/
theorem cell6_arrivals :
    iter 153 187252498 = 1 ∧ iter 191 1685272481 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 187252498 ↔ P 1685272481 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 190, value 2. -/
theorem cell6_meet : iter 190 187252498 = iter 190 1685272481 := by
  decide +kernel
/-- Cell 7 at j = 2539: u = 35 + 2539*256 = 650019, B = 374411026, arrivals 230/230. -/
theorem cell7_arrivals :
    iter 230 374411026 = 1 ∧ iter 230 3369699233 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 374411026 ↔ P 3369699233 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 20, value 189759611. -/
theorem cell7_meet : iter 20 374411026 = iter 20 3369699233 := by
  decide +kernel
/-- Cell 8 at j = 2539: u = 419 + 2539*512 = 1300387, B = 749022994, arrivals 139/139. -/
theorem cell8_arrivals :
    iter 139 749022994 = 1 ∧ iter 139 6741206945 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 749022994 ↔ P 6741206945 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 33, value 3753578. -/
theorem cell8_meet : iter 33 749022994 = iter 33 6741206945 := by
  decide +kernel
/-- Cell 9 at j = 2539: u = 675 + 2539*1024 = 2600611, B = 1497952018, arrivals 110/224. -/
theorem cell9_arrivals :
    iter 110 1497952018 = 1 ∧ iter 224 13481568161 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1497952018 ↔ P 13481568161 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 223, value 2. -/
theorem cell9_meet : iter 223 1497952018 = iter 223 13481568161 := by
  decide +kernel
/-- Cell 10 at j = 2539: u = 163 + 2539*2048 = 5200035, B = 2995220242, arrivals 141/187. -/
theorem cell10_arrivals :
    iter 141 2995220242 = 1 ∧ iter 187 26956982177 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2995220242 ↔ P 26956982177 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 186, value 2. -/
theorem cell10_meet : iter 186 2995220242 = iter 186 26956982177 := by
  decide +kernel
/-- Cell 11 at j = 2539: u = 1187 + 2539*4096 = 10400931, B = 5990936338, arrivals 126/158. -/
theorem cell11_arrivals :
    iter 126 5990936338 = 1 ∧ iter 158 53918427041 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5990936338 ↔ P 53918427041 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 157, value 2. -/
theorem cell11_meet : iter 157 5990936338 = iter 157 53918427041 := by
  decide +kernel
/-- Cell 12 at j = 2539: u = 7331 + 2539*8192 = 20806819, B = 11984727826, arrivals 113/216. -/
theorem cell12_arrivals :
    iter 113 11984727826 = 1 ∧ iter 216 107862550433 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11984727826 ↔ P 107862550433 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11984727826 ≠ iter k 107862550433 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2539: u = 3235 + 2539*16384 = 41602211, B = 23962873618, arrivals 128/128. -/
theorem cell13_arrivals :
    iter 128 23962873618 = 1 ∧ iter 128 215665862561 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23962873618 ↔ P 215665862561 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 78, value 35702. -/
theorem cell13_meet : iter 78 23962873618 = iter 78 215665862561 := by
  decide +kernel
/-- Cell 14 at j = 2539: u = 11427 + 2539*32768 = 83209379, B = 47928602386, arrivals 115/115. -/
theorem cell14_arrivals :
    iter 115 47928602386 = 1 ∧ iter 115 431357421473 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47928602386 ↔ P 431357421473 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 74, value 126947. -/
theorem cell14_meet : iter 74 47928602386 = iter 74 431357421473 := by
  decide +kernel
/-- Cell 16 at j = 2539: u = 27811 + 2539*131072 = 332819619, B = 191704100626, arrivals 147/147. -/
theorem cell16_arrivals :
    iter 147 191704100626 = 1 ∧ iter 147 1725336905633 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 191704100626 ↔ P 1725336905633 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 45, value 18997949. -/
theorem cell16_meet : iter 45 191704100626 = iter 45 1725336905633 := by
  decide +kernel
/-- Cell 17 at j = 2539: u = 224419 + 2539*262144 = 665808035, B = 383505428242, arrivals 132/248. -/
theorem cell17_arrivals :
    iter 132 383505428242 = 1 ∧ iter 248 3451548854177 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 383505428242 ↔ P 3451548854177 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 247, value 2. -/
theorem cell17_meet : iter 247 383505428242 = iter 247 3451548854177 := by
  decide +kernel
/-- Cell 18 at j = 2539: u = 93347 + 2539*524288 = 1331260579, B = 766806093586, arrivals 149/241. -/
theorem cell18_arrivals :
    iter 149 766806093586 = 1 ∧ iter 241 6901254842273 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 766806093586 ↔ P 6901254842273 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 240, value 2. -/
theorem cell18_meet : iter 240 766806093586 = iter 240 6901254842273 := by
  decide +kernel
/-- Cell 28 at j = 2539: u = 409824419 + 2539*452984832 = 1150538312867, B = 662710068211474, arrivals 170/254. -/
theorem cell28_arrivals :
    iter 170 662710068211474 = 1 ∧ iter 254 5964390613903265 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 662710068211474 ↔ P 5964390613903265 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 253, value 2. -/
theorem cell28_meet : iter 253 662710068211474 = iter 253 5964390613903265 := by
  decide +kernel
/-- The 1 opposite-parity cells at j = 2539: [12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 11984727826 ≠ iter k 107862550433 :=
  cell12_never_meet k

end GuardedOutstandingJ2539
