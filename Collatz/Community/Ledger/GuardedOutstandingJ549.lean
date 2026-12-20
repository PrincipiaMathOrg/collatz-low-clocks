set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 549.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 549, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 549 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 549.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ549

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










/-- Cell 0 at j = 549: u = 0 + 549*2 = 1098, B = 632530, arrivals 86/70. -/
theorem cell0_arrivals :
    iter 86 632530 = 1 ∧ iter 70 5692769 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 632530 ↔ P 5692769 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 85, value 2. -/
theorem cell0_meet : iter 85 632530 = iter 85 5692769 := by
  decide +kernel
/-- Cell 1 at j = 549: u = 1 + 549*4 = 2197, B = 1265554, arrivals 87/160. -/
theorem cell1_arrivals :
    iter 87 1265554 = 1 ∧ iter 160 11389985 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1265554 ↔ P 11389985 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1265554 ≠ iter k 11389985 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 549: u = 7 + 549*8 = 4399, B = 2533906, arrivals 58/199. -/
theorem cell2_arrivals :
    iter 58 2533906 = 1 ∧ iter 199 22805153 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2533906 ↔ P 22805153 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2533906 ≠ iter k 22805153 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 549: u = 11 + 549*16 = 8795, B = 5066002, arrivals 62/62. -/
theorem cell3_arrivals :
    iter 62 5066002 = 1 ∧ iter 62 45594017 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5066002 ↔ P 45594017 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 22, value 641891. -/
theorem cell3_meet : iter 22 5066002 = iter 22 45594017 := by
  decide +kernel
/-- Cell 4 at j = 549: u = 19 + 549*32 = 17587, B = 10130194, arrivals 190/74. -/
theorem cell4_arrivals :
    iter 190 10130194 = 1 ∧ iter 74 91171745 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10130194 ↔ P 91171745 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 189, value 2. -/
theorem cell4_meet : iter 189 10130194 = iter 189 91171745 := by
  decide +kernel
/-- Cell 5 at j = 549: u = 3 + 549*64 = 35139, B = 20240146, arrivals 145/164. -/
theorem cell5_arrivals :
    iter 145 20240146 = 1 ∧ iter 164 182161313 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20240146 ↔ P 182161313 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 20240146 ≠ iter k 182161313 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 549: u = 99 + 549*128 = 70371, B = 40533778, arrivals 165/76. -/
theorem cell6_arrivals :
    iter 165 40533778 = 1 ∧ iter 76 364804001 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40533778 ↔ P 364804001 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 40533778 ≠ iter k 364804001 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 549: u = 35 + 549*256 = 140579, B = 80973586, arrivals 147/128. -/
theorem cell7_arrivals :
    iter 147 80973586 = 1 ∧ iter 128 728762273 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80973586 ↔ P 728762273 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 80973586 ≠ iter k 728762273 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 549: u = 419 + 549*512 = 281507, B = 162148114, arrivals 78/186. -/
theorem cell8_arrivals :
    iter 78 162148114 = 1 ∧ iter 186 1459333025 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 162148114 ↔ P 1459333025 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 185, value 2. -/
theorem cell8_meet : iter 185 162148114 = iter 185 1459333025 := by
  decide +kernel
/-- Cell 9 at j = 549: u = 675 + 549*1024 = 562851, B = 324202258, arrivals 111/149. -/
theorem cell9_arrivals :
    iter 111 324202258 = 1 ∧ iter 149 2917820321 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 324202258 ↔ P 2917820321 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 148, value 2. -/
theorem cell9_meet : iter 148 324202258 = iter 148 2917820321 := by
  decide +kernel
/-- Cell 10 at j = 549: u = 163 + 549*2048 = 1124515, B = 647720722, arrivals 164/188. -/
theorem cell10_arrivals :
    iter 164 647720722 = 1 ∧ iter 188 5829486497 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 647720722 ↔ P 5829486497 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 187, value 2. -/
theorem cell10_meet : iter 187 647720722 = iter 187 5829486497 := by
  decide +kernel
/-- Cell 11 at j = 549: u = 1187 + 549*4096 = 2249891, B = 1295937298, arrivals 170/273. -/
theorem cell11_arrivals :
    iter 170 1295937298 = 1 ∧ iter 273 11663435681 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1295937298 ↔ P 11663435681 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1295937298 ≠ iter k 11663435681 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 549: u = 7331 + 549*8192 = 4504739, B = 2594729746, arrivals 163/152. -/
theorem cell12_arrivals :
    iter 163 2594729746 = 1 ∧ iter 152 23352567713 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2594729746 ↔ P 23352567713 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2594729746 ≠ iter k 23352567713 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 549: u = 3235 + 549*16384 = 8998051, B = 5182877458, arrivals 118/134. -/
theorem cell13_arrivals :
    iter 118 5182877458 = 1 ∧ iter 134 46645897121 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5182877458 ↔ P 46645897121 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 133, value 2. -/
theorem cell13_meet : iter 133 5182877458 = iter 133 46645897121 := by
  decide +kernel
/-- Cell 14 at j = 549: u = 11427 + 549*32768 = 18001059, B = 10368610066, arrivals 192/192. -/
theorem cell14_arrivals :
    iter 192 10368610066 = 1 ∧ iter 192 93317490593 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10368610066 ↔ P 93317490593 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 56, value 9875459. -/
theorem cell14_meet : iter 56 10368610066 = iter 56 93317490593 := by
  decide +kernel
/-- Cell 16 at j = 549: u = 27811 + 549*131072 = 71986339, B = 41464131346, arrivals 137/170. -/
theorem cell16_arrivals :
    iter 137 41464131346 = 1 ∧ iter 170 373177182113 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41464131346 ↔ P 373177182113 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 41464131346 ≠ iter k 373177182113 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 549: u = 224419 + 549*262144 = 144141475, B = 83025489682, arrivals 141/119. -/
theorem cell17_arrivals :
    iter 141 83025489682 = 1 ∧ iter 119 747229407137 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83025489682 ↔ P 747229407137 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 140, value 2. -/
theorem cell17_meet : iter 140 83025489682 = iter 140 747229407137 := by
  decide +kernel
/-- Cell 18 at j = 549: u = 93347 + 549*524288 = 287927459, B = 165846216466, arrivals 158/172. -/
theorem cell18_arrivals :
    iter 158 165846216466 = 1 ∧ iter 172 1492615948193 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 165846216466 ↔ P 1492615948193 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 171, value 2. -/
theorem cell18_meet : iter 171 165846216466 = iter 171 1492615948193 := by
  decide +kernel
/-- Cell 28 at j = 549: u = 409824419 + 549*452984832 = 249098497187, B = 143480734379794, arrivals 193/193. -/
theorem cell28_arrivals :
    iter 193 143480734379794 = 1 ∧ iter 193 1291326609418145 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143480734379794 ↔ P 1291326609418145 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 123, value 571979. -/
theorem cell28_meet : iter 123 143480734379794 = iter 123 1291326609418145 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 549: [1, 2, 5, 6, 7, 11, 12, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1265554 ≠ iter k 11389985 ∧
    iter k 2533906 ≠ iter k 22805153 ∧
    iter k 20240146 ≠ iter k 182161313 ∧
    iter k 40533778 ≠ iter k 364804001 ∧
    iter k 80973586 ≠ iter k 728762273 ∧
    iter k 1295937298 ≠ iter k 11663435681 ∧
    iter k 2594729746 ≠ iter k 23352567713 ∧
    iter k 41464131346 ≠ iter k 373177182113 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell11_never_meet k, cell12_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ549
