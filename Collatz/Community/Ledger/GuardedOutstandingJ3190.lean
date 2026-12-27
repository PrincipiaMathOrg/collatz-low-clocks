set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3190.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3190, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3190 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3190.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3190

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










/-- Cell 0 at j = 3190: u = 0 + 3190*2 = 6380, B = 3674962, arrivals 79/114. -/
theorem cell0_arrivals :
    iter 79 3674962 = 1 ∧ iter 114 33074657 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3674962 ↔ P 33074657 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3674962 ≠ iter k 33074657 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3190: u = 1 + 3190*4 = 12761, B = 7350418, arrivals 115/61. -/
theorem cell1_arrivals :
    iter 115 7350418 = 1 ∧ iter 61 66153761 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7350418 ↔ P 66153761 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 114, value 2. -/
theorem cell1_meet : iter 114 7350418 = iter 114 66153761 := by
  decide +kernel
/-- Cell 2 at j = 3190: u = 7 + 3190*8 = 25527, B = 14703634, arrivals 116/154. -/
theorem cell2_arrivals :
    iter 116 14703634 = 1 ∧ iter 154 132332705 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14703634 ↔ P 132332705 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 153, value 2. -/
theorem cell2_meet : iter 153 14703634 = iter 153 132332705 := by
  decide +kernel
/-- Cell 3 at j = 3190: u = 11 + 3190*16 = 51051, B = 29405458, arrivals 79/220. -/
theorem cell3_arrivals :
    iter 79 29405458 = 1 ∧ iter 220 264649121 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29405458 ↔ P 264649121 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 29405458 ≠ iter k 264649121 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3190: u = 19 + 3190*32 = 102099, B = 58809106, arrivals 137/175. -/
theorem cell4_arrivals :
    iter 137 58809106 = 1 ∧ iter 175 529281953 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58809106 ↔ P 529281953 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 174, value 2. -/
theorem cell4_meet : iter 174 58809106 = iter 174 529281953 := by
  decide +kernel
/-- Cell 5 at j = 3190: u = 3 + 3190*64 = 204163, B = 117597970, arrivals 119/84. -/
theorem cell5_arrivals :
    iter 119 117597970 = 1 ∧ iter 84 1058381729 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117597970 ↔ P 1058381729 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 117597970 ≠ iter k 1058381729 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3190: u = 99 + 3190*128 = 408419, B = 235249426, arrivals 131/204. -/
theorem cell6_arrivals :
    iter 131 235249426 = 1 ∧ iter 204 2117244833 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 235249426 ↔ P 2117244833 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 235249426 ≠ iter k 2117244833 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3190: u = 35 + 3190*256 = 816675, B = 470404882, arrivals 86/186. -/
theorem cell7_arrivals :
    iter 86 470404882 = 1 ∧ iter 186 4233643937 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 470404882 ↔ P 4233643937 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 185, value 2. -/
theorem cell7_meet : iter 185 470404882 = iter 185 4233643937 := by
  decide +kernel
/-- Cell 8 at j = 3190: u = 419 + 3190*512 = 1633699, B = 941010706, arrivals 179/141. -/
theorem cell8_arrivals :
    iter 179 941010706 = 1 ∧ iter 141 8469096353 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 941010706 ↔ P 8469096353 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 178, value 2. -/
theorem cell8_meet : iter 178 941010706 = iter 178 8469096353 := by
  decide +kernel
/-- Cell 9 at j = 3190: u = 675 + 3190*1024 = 3267235, B = 1881927442, arrivals 123/207. -/
theorem cell9_arrivals :
    iter 123 1881927442 = 1 ∧ iter 207 16937346977 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1881927442 ↔ P 16937346977 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 206, value 2. -/
theorem cell9_meet : iter 206 1881927442 = iter 206 16937346977 := by
  decide +kernel
/-- Cell 10 at j = 3190: u = 163 + 3190*2048 = 6533283, B = 3763171090, arrivals 151/330. -/
theorem cell10_arrivals :
    iter 151 3763171090 = 1 ∧ iter 330 33868539809 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3763171090 ↔ P 33868539809 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3763171090 ≠ iter k 33868539809 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3190: u = 1187 + 3190*4096 = 13067427, B = 7526838034, arrivals 125/152. -/
theorem cell11_arrivals :
    iter 125 7526838034 = 1 ∧ iter 152 67741542305 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7526838034 ↔ P 67741542305 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7526838034 ≠ iter k 67741542305 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3190: u = 7331 + 3190*8192 = 26139811, B = 15056531218, arrivals 91/210. -/
theorem cell12_arrivals :
    iter 91 15056531218 = 1 ∧ iter 210 135508780961 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15056531218 ↔ P 135508780961 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15056531218 ≠ iter k 135508780961 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3190: u = 3235 + 3190*16384 = 52268195, B = 30106480402, arrivals 92/154. -/
theorem cell13_arrivals :
    iter 92 30106480402 = 1 ∧ iter 154 270958323617 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30106480402 ↔ P 270958323617 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 153, value 2. -/
theorem cell13_meet : iter 153 30106480402 = iter 153 270958323617 := by
  decide +kernel
/-- Cell 14 at j = 3190: u = 11427 + 3190*32768 = 104541347, B = 60215815954, arrivals 231/128. -/
theorem cell14_arrivals :
    iter 231 60215815954 = 1 ∧ iter 128 541942343585 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60215815954 ↔ P 541942343585 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 60215815954 ≠ iter k 541942343585 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3190: u = 27811 + 3190*131072 = 418147491, B = 240852954898, arrivals 95/95. -/
theorem cell16_arrivals :
    iter 95 240852954898 = 1 ∧ iter 95 2167676594081 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 240852954898 ↔ P 2167676594081 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 41, value 127299296. -/
theorem cell16_meet : iter 41 240852954898 = iter 41 2167676594081 := by
  decide +kernel
/-- Cell 17 at j = 3190: u = 224419 + 3190*262144 = 836463779, B = 481803136786, arrivals 158/188. -/
theorem cell17_arrivals :
    iter 158 481803136786 = 1 ∧ iter 188 4336228231073 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 481803136786 ↔ P 4336228231073 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 187, value 2. -/
theorem cell17_meet : iter 187 481803136786 = iter 187 4336228231073 := by
  decide +kernel
/-- Cell 18 at j = 3190: u = 93347 + 3190*524288 = 1672572067, B = 963401510674, arrivals 170/132. -/
theorem cell18_arrivals :
    iter 170 963401510674 = 1 ∧ iter 132 8670613596065 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 963401510674 ↔ P 8670613596065 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 169, value 2. -/
theorem cell18_meet : iter 169 963401510674 = iter 169 8670613596065 := by
  decide +kernel
/-- Cell 28 at j = 3190: u = 409824419 + 3190*452984832 = 1445431438499, B = 832568508575506, arrivals 297/297. -/
theorem cell28_arrivals :
    iter 297 832568508575506 = 1 ∧ iter 297 7493116577179553 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 832568508575506 ↔ P 7493116577179553 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 131, value 2296675478. -/
theorem cell28_meet : iter 131 832568508575506 = iter 131 7493116577179553 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3190: [0, 3, 5, 6, 10, 11, 12, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3674962 ≠ iter k 33074657 ∧
    iter k 29405458 ≠ iter k 264649121 ∧
    iter k 117597970 ≠ iter k 1058381729 ∧
    iter k 235249426 ≠ iter k 2117244833 ∧
    iter k 3763171090 ≠ iter k 33868539809 ∧
    iter k 7526838034 ≠ iter k 67741542305 ∧
    iter k 15056531218 ≠ iter k 135508780961 ∧
    iter k 60215815954 ≠ iter k 541942343585 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3190
