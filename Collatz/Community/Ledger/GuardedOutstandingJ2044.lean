set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2044.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2044, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2044 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2044.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2044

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










/-- Cell 0 at j = 2044: u = 0 + 2044*2 = 4088, B = 2354770, arrivals 88/126. -/
theorem cell0_arrivals :
    iter 88 2354770 = 1 ∧ iter 126 21192929 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2354770 ↔ P 21192929 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 125, value 2. -/
theorem cell0_meet : iter 125 2354770 = iter 125 21192929 := by
  decide +kernel
/-- Cell 1 at j = 2044: u = 1 + 2044*4 = 8177, B = 4710034, arrivals 146/165. -/
theorem cell1_arrivals :
    iter 146 4710034 = 1 ∧ iter 165 42390305 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4710034 ↔ P 42390305 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4710034 ≠ iter k 42390305 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2044: u = 7 + 2044*8 = 16359, B = 9422866, arrivals 101/147. -/
theorem cell2_arrivals :
    iter 101 9422866 = 1 ∧ iter 147 84805793 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9422866 ↔ P 84805793 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 146, value 2. -/
theorem cell2_meet : iter 146 9422866 = iter 146 84805793 := by
  decide +kernel
/-- Cell 3 at j = 2044: u = 11 + 2044*16 = 32715, B = 18843922, arrivals 156/205. -/
theorem cell3_arrivals :
    iter 156 18843922 = 1 ∧ iter 205 169595297 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18843922 ↔ P 169595297 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 18843922 ≠ iter k 169595297 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2044: u = 19 + 2044*32 = 65427, B = 37686034, arrivals 157/119. -/
theorem cell4_arrivals :
    iter 157 37686034 = 1 ∧ iter 119 339174305 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37686034 ↔ P 339174305 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 156, value 2. -/
theorem cell4_meet : iter 156 37686034 = iter 156 339174305 := by
  decide +kernel
/-- Cell 5 at j = 2044: u = 3 + 2044*64 = 130819, B = 75351826, arrivals 196/131. -/
theorem cell5_arrivals :
    iter 196 75351826 = 1 ∧ iter 131 678166433 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75351826 ↔ P 678166433 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 75351826 ≠ iter k 678166433 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2044: u = 99 + 2044*128 = 261731, B = 150757138, arrivals 75/235. -/
theorem cell6_arrivals :
    iter 75 150757138 = 1 ∧ iter 235 1356814241 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150757138 ↔ P 1356814241 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 234, value 2. -/
theorem cell6_meet : iter 234 150757138 = iter 234 1356814241 := by
  decide +kernel
/-- Cell 7 at j = 2044: u = 35 + 2044*256 = 523299, B = 301420306, arrivals 263/263. -/
theorem cell7_arrivals :
    iter 263 301420306 = 1 ∧ iter 263 2712782753 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 301420306 ↔ P 2712782753 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 30176066. -/
theorem cell7_meet : iter 16 301420306 = iter 16 2712782753 := by
  decide +kernel
/-- Cell 8 at j = 2044: u = 419 + 2044*512 = 1046947, B = 603041554, arrivals 172/153. -/
theorem cell8_arrivals :
    iter 172 603041554 = 1 ∧ iter 153 5427373985 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 603041554 ↔ P 5427373985 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 603041554 ≠ iter k 5427373985 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2044: u = 675 + 2044*1024 = 2093731, B = 1205989138, arrivals 108/162. -/
theorem cell9_arrivals :
    iter 108 1205989138 = 1 ∧ iter 162 10853902241 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1205989138 ↔ P 10853902241 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 161, value 2. -/
theorem cell9_meet : iter 161 1205989138 = iter 161 10853902241 := by
  decide +kernel
/-- Cell 10 at j = 2044: u = 163 + 2044*2048 = 4186275, B = 2411294482, arrivals 98/163. -/
theorem cell10_arrivals :
    iter 98 2411294482 = 1 ∧ iter 163 21701650337 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2411294482 ↔ P 21701650337 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2411294482 ≠ iter k 21701650337 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2044: u = 1187 + 2044*4096 = 8373411, B = 4823084818, arrivals 129/129. -/
theorem cell11_arrivals :
    iter 129 4823084818 = 1 ∧ iter 129 43407763361 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4823084818 ↔ P 43407763361 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 47, value 3226295. -/
theorem cell11_meet : iter 47 4823084818 = iter 47 43407763361 := by
  decide +kernel
/-- Cell 12 at j = 2044: u = 7331 + 2044*8192 = 16751779, B = 9649024786, arrivals 157/176. -/
theorem cell12_arrivals :
    iter 157 9649024786 = 1 ∧ iter 176 86841223073 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9649024786 ↔ P 86841223073 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9649024786 ≠ iter k 86841223073 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2044: u = 3235 + 2044*16384 = 33492131, B = 19291467538, arrivals 139/139. -/
theorem cell13_arrivals :
    iter 139 19291467538 = 1 ∧ iter 139 173623207841 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19291467538 ↔ P 173623207841 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 58, value 41341328. -/
theorem cell13_meet : iter 58 19291467538 = iter 58 173623207841 := by
  decide +kernel
/-- Cell 14 at j = 2044: u = 11427 + 2044*32768 = 66989219, B = 38585790226, arrivals 105/159. -/
theorem cell14_arrivals :
    iter 105 38585790226 = 1 ∧ iter 159 347272112033 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38585790226 ↔ P 347272112033 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 158, value 2. -/
theorem cell14_meet : iter 158 38585790226 = iter 158 347272112033 := by
  decide +kernel
/-- Cell 16 at j = 2044: u = 27811 + 2044*131072 = 267938979, B = 154332851986, arrivals 131/131. -/
theorem cell16_arrivals :
    iter 131 154332851986 = 1 ∧ iter 131 1388995667873 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154332851986 ↔ P 1388995667873 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 78, value 76646. -/
theorem cell16_meet : iter 78 154332851986 = iter 78 1388995667873 := by
  decide +kernel
/-- Cell 17 at j = 2044: u = 224419 + 2044*262144 = 536046755, B = 308762930962, arrivals 116/143. -/
theorem cell17_arrivals :
    iter 116 308762930962 = 1 ∧ iter 143 2778866378657 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 308762930962 ↔ P 2778866378657 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 308762930962 ≠ iter k 2778866378657 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2044: u = 93347 + 2044*524288 = 1071738019, B = 617321099026, arrivals 133/136. -/
theorem cell18_arrivals :
    iter 133 617321099026 = 1 ∧ iter 136 5555889891233 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 617321099026 ↔ P 5555889891233 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 617321099026 ≠ iter k 5555889891233 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2044: u = 409824419 + 2044*452984832 = 926310821027, B = 533555032911634, arrivals 290/176. -/
theorem cell28_arrivals :
    iter 290 533555032911634 = 1 ∧ iter 176 4801995296204705 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 533555032911634 ↔ P 4801995296204705 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 289, value 2. -/
theorem cell28_meet : iter 289 533555032911634 = iter 289 4801995296204705 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2044: [1, 3, 5, 8, 10, 12, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4710034 ≠ iter k 42390305 ∧
    iter k 18843922 ≠ iter k 169595297 ∧
    iter k 75351826 ≠ iter k 678166433 ∧
    iter k 603041554 ≠ iter k 5427373985 ∧
    iter k 2411294482 ≠ iter k 21701650337 ∧
    iter k 9649024786 ≠ iter k 86841223073 ∧
    iter k 308762930962 ≠ iter k 2778866378657 ∧
    iter k 617321099026 ≠ iter k 5555889891233 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell8_never_meet k, cell10_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2044
