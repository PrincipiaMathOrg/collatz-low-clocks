set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 6144.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 6144, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 6144 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 6144.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ6144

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










/-- Cell 0 at j = 6144: u = 0 + 6144*2 = 12288, B = 7077970, arrivals 107/88. -/
theorem cell0_arrivals :
    iter 107 7077970 = 1 ∧ iter 88 63701729 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7077970 ↔ P 63701729 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 7077970 ≠ iter k 63701729 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 6144: u = 1 + 6144*4 = 24577, B = 14156434, arrivals 173/108. -/
theorem cell1_arrivals :
    iter 173 14156434 = 1 ∧ iter 108 127407905 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14156434 ↔ P 127407905 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 14156434 ≠ iter k 127407905 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 6144: u = 7 + 6144*8 = 49159, B = 28315666, arrivals 147/90. -/
theorem cell2_arrivals :
    iter 147 28315666 = 1 ∧ iter 90 254840993 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28315666 ↔ P 254840993 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 28315666 ≠ iter k 254840993 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 6144: u = 11 + 6144*16 = 98315, B = 56629522, arrivals 175/175. -/
theorem cell3_arrivals :
    iter 175 56629522 = 1 ∧ iter 175 509665697 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56629522 ↔ P 509665697 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 47, value 1022789. -/
theorem cell3_meet : iter 47 56629522 = iter 47 509665697 := by
  decide +kernel
/-- Cell 4 at j = 6144: u = 19 + 6144*32 = 196627, B = 113257234, arrivals 176/119. -/
theorem cell4_arrivals :
    iter 176 113257234 = 1 ∧ iter 119 1019315105 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113257234 ↔ P 1019315105 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 113257234 ≠ iter k 1019315105 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 6144: u = 3 + 6144*64 = 393219, B = 226494226, arrivals 177/112. -/
theorem cell5_arrivals :
    iter 177 226494226 = 1 ∧ iter 112 2038448033 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 226494226 ↔ P 2038448033 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 226494226 ≠ iter k 2038448033 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 6144: u = 99 + 6144*128 = 786531, B = 453041938, arrivals 151/173. -/
theorem cell6_arrivals :
    iter 151 453041938 = 1 ∧ iter 173 4077377441 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 453041938 ↔ P 4077377441 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 172, value 2. -/
theorem cell6_meet : iter 172 453041938 = iter 172 4077377441 := by
  decide +kernel
/-- Cell 7 at j = 6144: u = 35 + 6144*256 = 1572899, B = 905989906, arrivals 125/125. -/
theorem cell7_arrivals :
    iter 125 905989906 = 1 ∧ iter 125 8153909153 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 905989906 ↔ P 8153909153 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 90701291. -/
theorem cell7_meet : iter 16 905989906 = iter 16 8153909153 := by
  decide +kernel
/-- Cell 8 at j = 6144: u = 419 + 6144*512 = 3146147, B = 1812180754, arrivals 172/172. -/
theorem cell8_arrivals :
    iter 172 1812180754 = 1 ∧ iter 172 16309626785 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1812180754 ↔ P 16309626785 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 136067024. -/
theorem cell8_meet : iter 18 1812180754 = iter 18 16309626785 := by
  decide +kernel
/-- Cell 9 at j = 6144: u = 675 + 6144*1024 = 6292131, B = 3624267538, arrivals 78/176. -/
theorem cell9_arrivals :
    iter 78 3624267538 = 1 ∧ iter 176 32618407841 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3624267538 ↔ P 32618407841 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 175, value 2. -/
theorem cell9_meet : iter 175 3624267538 = iter 175 32618407841 := by
  decide +kernel
/-- Cell 10 at j = 6144: u = 163 + 6144*2048 = 12583075, B = 7247851282, arrivals 117/155. -/
theorem cell10_arrivals :
    iter 117 7247851282 = 1 ∧ iter 155 65230661537 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7247851282 ↔ P 65230661537 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 154, value 2. -/
theorem cell10_meet : iter 154 7247851282 = iter 154 65230661537 := by
  decide +kernel
/-- Cell 11 at j = 6144: u = 1187 + 6144*4096 = 25167011, B = 14496198418, arrivals 183/156. -/
theorem cell11_arrivals :
    iter 183 14496198418 = 1 ∧ iter 156 130465785761 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14496198418 ↔ P 130465785761 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 14496198418 ≠ iter k 130465785761 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 6144: u = 7331 + 6144*8192 = 50338979, B = 28995251986, arrivals 157/157. -/
theorem cell12_arrivals :
    iter 157 28995251986 = 1 ∧ iter 157 260957267873 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28995251986 ↔ P 260957267873 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 49, value 14546792. -/
theorem cell12_meet : iter 49 28995251986 = iter 49 260957267873 := by
  decide +kernel
/-- Cell 13 at j = 6144: u = 3235 + 6144*16384 = 100666531, B = 57983921938, arrivals 128/128. -/
theorem cell13_arrivals :
    iter 128 57983921938 = 1 ∧ iter 128 521855297441 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57983921938 ↔ P 521855297441 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 38, value 735517223. -/
theorem cell13_meet : iter 38 57983921938 = iter 38 521855297441 := by
  decide +kernel
/-- Cell 14 at j = 6144: u = 11427 + 6144*32768 = 201338019, B = 115970699026, arrivals 178/129. -/
theorem cell14_arrivals :
    iter 178 115970699026 = 1 ∧ iter 129 1043736291233 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115970699026 ↔ P 1043736291233 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 115970699026 ≠ iter k 1043736291233 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 6144: u = 27811 + 6144*131072 = 805334179, B = 463872487186, arrivals 134/264. -/
theorem cell16_arrivals :
    iter 134 463872487186 = 1 ∧ iter 264 4174852384673 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 463872487186 ↔ P 4174852384673 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 263, value 2. -/
theorem cell16_meet : iter 263 463872487186 = iter 263 4174852384673 := by
  decide +kernel
/-- Cell 17 at j = 6144: u = 224419 + 6144*262144 = 1610837155, B = 927842201362, arrivals 170/170. -/
theorem cell17_arrivals :
    iter 170 927842201362 = 1 ∧ iter 170 8350579812257 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 927842201362 ↔ P 8350579812257 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 103, value 197048. -/
theorem cell17_meet : iter 103 927842201362 = iter 103 8350579812257 := by
  decide +kernel
/-- Cell 18 at j = 6144: u = 93347 + 6144*524288 = 3221318819, B = 1855479639826, arrivals 190/182. -/
theorem cell18_arrivals :
    iter 190 1855479639826 = 1 ∧ iter 182 16699316758433 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1855479639826 ↔ P 16699316758433 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 189, value 2. -/
theorem cell18_meet : iter 189 1855479639826 = iter 189 16699316758433 := by
  decide +kernel
/-- Cell 28 at j = 6144: u = 409824419 + 6144*452984832 = 2783548632227, B = 1603324012162834, arrivals 176/298. -/
theorem cell28_arrivals :
    iter 176 1603324012162834 = 1 ∧ iter 298 14429916109465505 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1603324012162834 ↔ P 14429916109465505 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 297, value 2. -/
theorem cell28_meet : iter 297 1603324012162834 = iter 297 14429916109465505 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 6144: [0, 1, 2, 4, 5, 11, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7077970 ≠ iter k 63701729 ∧
    iter k 14156434 ≠ iter k 127407905 ∧
    iter k 28315666 ≠ iter k 254840993 ∧
    iter k 113257234 ≠ iter k 1019315105 ∧
    iter k 226494226 ≠ iter k 2038448033 ∧
    iter k 14496198418 ≠ iter k 130465785761 ∧
    iter k 115970699026 ≠ iter k 1043736291233 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell11_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ6144
