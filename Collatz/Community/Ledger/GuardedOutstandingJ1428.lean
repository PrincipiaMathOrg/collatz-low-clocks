set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1428.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1428, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1428 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1428.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1428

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










/-- Cell 0 at j = 1428: u = 0 + 1428*2 = 2856, B = 1645138, arrivals 97/143. -/
theorem cell0_arrivals :
    iter 97 1645138 = 1 ∧ iter 143 14806241 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1645138 ↔ P 14806241 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 142, value 2. -/
theorem cell0_meet : iter 142 1645138 = iter 142 14806241 := by
  decide +kernel
/-- Cell 1 at j = 1428: u = 1 + 1428*4 = 5713, B = 3290770, arrivals 98/63. -/
theorem cell1_arrivals :
    iter 98 3290770 = 1 ∧ iter 63 29616929 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3290770 ↔ P 29616929 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3290770 ≠ iter k 29616929 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1428: u = 7 + 1428*8 = 11431, B = 6584338, arrivals 99/183. -/
theorem cell2_arrivals :
    iter 99 6584338 = 1 ∧ iter 183 59259041 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6584338 ↔ P 59259041 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 182, value 2. -/
theorem cell2_meet : iter 182 6584338 = iter 182 59259041 := by
  decide +kernel
/-- Cell 3 at j = 1428: u = 11 + 1428*16 = 22859, B = 13166866, arrivals 130/130. -/
theorem cell3_arrivals :
    iter 130 13166866 = 1 ∧ iter 130 118501793 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13166866 ↔ P 118501793 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 77, value 3179. -/
theorem cell3_meet : iter 77 13166866 = iter 77 118501793 := by
  decide +kernel
/-- Cell 4 at j = 1428: u = 19 + 1428*32 = 45715, B = 26331922, arrivals 131/223. -/
theorem cell4_arrivals :
    iter 131 26331922 = 1 ∧ iter 223 236987297 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26331922 ↔ P 236987297 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 222, value 2. -/
theorem cell4_meet : iter 222 26331922 = iter 222 236987297 := by
  decide +kernel
/-- Cell 5 at j = 1428: u = 3 + 1428*64 = 91395, B = 52643602, arrivals 102/102. -/
theorem cell5_arrivals :
    iter 102 52643602 = 1 ∧ iter 102 473792417 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52643602 ↔ P 473792417 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 92, value 11. -/
theorem cell5_meet : iter 92 52643602 = iter 92 473792417 := by
  decide +kernel
/-- Cell 6 at j = 1428: u = 99 + 1428*128 = 182883, B = 105340690, arrivals 206/103. -/
theorem cell6_arrivals :
    iter 206 105340690 = 1 ∧ iter 103 948066209 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105340690 ↔ P 948066209 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 105340690 ≠ iter k 948066209 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1428: u = 35 + 1428*256 = 365603, B = 210587410, arrivals 85/85. -/
theorem cell7_arrivals :
    iter 85 210587410 = 1 ∧ iter 85 1895286689 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 210587410 ↔ P 1895286689 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 21082520. -/
theorem cell7_meet : iter 16 210587410 = iter 16 1895286689 := by
  decide +kernel
/-- Cell 8 at j = 1428: u = 419 + 1428*512 = 731555, B = 421375762, arrivals 135/70. -/
theorem cell8_arrivals :
    iter 135 421375762 = 1 ∧ iter 70 3792381857 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 421375762 ↔ P 3792381857 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 421375762 ≠ iter k 3792381857 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1428: u = 675 + 1428*1024 = 1462947, B = 842657554, arrivals 106/106. -/
theorem cell9_arrivals :
    iter 106 842657554 = 1 ∧ iter 106 7583917985 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 842657554 ↔ P 7583917985 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 48, value 845516. -/
theorem cell9_meet : iter 48 842657554 = iter 48 7583917985 := by
  decide +kernel
/-- Cell 10 at j = 1428: u = 163 + 1428*2048 = 2924707, B = 1684631314, arrivals 145/172. -/
theorem cell10_arrivals :
    iter 145 1684631314 = 1 ∧ iter 172 15161681825 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1684631314 ↔ P 15161681825 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1684631314 ≠ iter k 15161681825 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1428: u = 1187 + 1428*4096 = 5850275, B = 3369758482, arrivals 173/173. -/
theorem cell11_arrivals :
    iter 173 3369758482 = 1 ∧ iter 173 30327826337 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3369758482 ↔ P 30327826337 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 119, value 470063. -/
theorem cell11_meet : iter 119 3369758482 = iter 119 30327826337 := by
  decide +kernel
/-- Cell 12 at j = 1428: u = 7331 + 1428*8192 = 11705507, B = 6742372114, arrivals 139/193. -/
theorem cell12_arrivals :
    iter 139 6742372114 = 1 ∧ iter 193 60681349025 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6742372114 ↔ P 60681349025 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 192, value 2. -/
theorem cell12_meet : iter 192 6742372114 = iter 192 60681349025 := by
  decide +kernel
/-- Cell 13 at j = 1428: u = 3235 + 1428*16384 = 23399587, B = 13478162194, arrivals 156/194. -/
theorem cell13_arrivals :
    iter 156 13478162194 = 1 ∧ iter 194 121303459745 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13478162194 ↔ P 121303459745 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 193, value 2. -/
theorem cell13_meet : iter 193 13478162194 = iter 193 121303459745 := by
  decide +kernel
/-- Cell 14 at j = 1428: u = 11427 + 1428*32768 = 46804131, B = 26959179538, arrivals 111/233. -/
theorem cell14_arrivals :
    iter 111 26959179538 = 1 ∧ iter 233 242632615841 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26959179538 ↔ P 242632615841 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 232, value 2. -/
theorem cell14_meet : iter 232 26959179538 = iter 232 242632615841 := by
  decide +kernel
/-- Cell 16 at j = 1428: u = 27811 + 1428*131072 = 187198627, B = 107826409234, arrivals 143/235. -/
theorem cell16_arrivals :
    iter 143 107826409234 = 1 ∧ iter 235 970437683105 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107826409234 ↔ P 970437683105 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 234, value 2. -/
theorem cell16_meet : iter 234 107826409234 = iter 234 970437683105 := by
  decide +kernel
/-- Cell 17 at j = 1428: u = 224419 + 1428*262144 = 374566051, B = 215750045458, arrivals 144/160. -/
theorem cell17_arrivals :
    iter 144 215750045458 = 1 ∧ iter 160 1941750409121 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 215750045458 ↔ P 1941750409121 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 159, value 2. -/
theorem cell17_meet : iter 159 215750045458 = iter 159 1941750409121 := by
  decide +kernel
/-- Cell 18 at j = 1428: u = 93347 + 1428*524288 = 748776611, B = 431295328018, arrivals 96/180. -/
theorem cell18_arrivals :
    iter 96 431295328018 = 1 ∧ iter 180 3881657952161 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 431295328018 ↔ P 3881657952161 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 179, value 2. -/
theorem cell18_meet : iter 179 431295328018 = iter 179 3881657952161 := by
  decide +kernel
/-- Cell 28 at j = 1428: u = 409824419 + 1428*452984832 = 647272164515, B = 372828766760722, arrivals 204/204. -/
theorem cell28_arrivals :
    iter 204 372828766760722 = 1 ∧ iter 204 3355458900846497 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 372828766760722 ↔ P 3355458900846497 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 45, value 110842409657. -/
theorem cell28_meet : iter 45 372828766760722 = iter 45 3355458900846497 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1428: [1, 6, 8, 10]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3290770 ≠ iter k 29616929 ∧
    iter k 105340690 ≠ iter k 948066209 ∧
    iter k 421375762 ≠ iter k 3792381857 ∧
    iter k 1684631314 ≠ iter k 15161681825 :=
  ⟨cell1_never_meet k, cell6_never_meet k, cell8_never_meet k, cell10_never_meet k⟩

end GuardedOutstandingJ1428
