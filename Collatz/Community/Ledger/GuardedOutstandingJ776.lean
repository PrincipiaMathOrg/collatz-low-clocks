set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 776.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 776, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 776 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 776.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ776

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










/-- Cell 0 at j = 776: u = 0 + 776*2 = 1552, B = 894034, arrivals 123/123. -/
theorem cell0_arrivals :
    iter 123 894034 = 1 ∧ iter 123 8046305 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 894034 ↔ P 8046305 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 31, value 1451621. -/
theorem cell0_meet : iter 31 894034 = iter 31 8046305 := by
  decide +kernel
/-- Cell 1 at j = 776: u = 1 + 776*4 = 3105, B = 1788562, arrivals 105/94. -/
theorem cell1_arrivals :
    iter 105 1788562 = 1 ∧ iter 94 16097057 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1788562 ↔ P 16097057 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1788562 ≠ iter k 16097057 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 776: u = 7 + 776*8 = 6215, B = 3579922, arrivals 144/106. -/
theorem cell2_arrivals :
    iter 144 3579922 = 1 ∧ iter 106 32219297 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3579922 ↔ P 32219297 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 143, value 2. -/
theorem cell2_meet : iter 143 3579922 = iter 143 32219297 := by
  decide +kernel
/-- Cell 3 at j = 776: u = 11 + 776*16 = 12427, B = 7158034, arrivals 126/172. -/
theorem cell3_arrivals :
    iter 126 7158034 = 1 ∧ iter 172 64422305 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7158034 ↔ P 64422305 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 171, value 2. -/
theorem cell3_meet : iter 171 7158034 = iter 171 64422305 := by
  decide +kernel
/-- Cell 4 at j = 776: u = 19 + 776*32 = 24851, B = 14314258, arrivals 70/119. -/
theorem cell4_arrivals :
    iter 70 14314258 = 1 ∧ iter 119 128828321 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14314258 ↔ P 128828321 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 14314258 ≠ iter k 128828321 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 776: u = 3 + 776*64 = 49667, B = 28608274, arrivals 101/193. -/
theorem cell5_arrivals :
    iter 101 28608274 = 1 ∧ iter 193 257474465 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28608274 ↔ P 257474465 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 192, value 2. -/
theorem cell5_meet : iter 192 28608274 = iter 192 257474465 := by
  decide +kernel
/-- Cell 6 at j = 776: u = 99 + 776*128 = 99427, B = 57270034, arrivals 72/72. -/
theorem cell6_arrivals :
    iter 72 57270034 = 1 ∧ iter 72 515430305 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57270034 ↔ P 515430305 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 40, value 20180. -/
theorem cell6_meet : iter 40 57270034 = iter 40 515430305 := by
  decide +kernel
/-- Cell 7 at j = 776: u = 35 + 776*256 = 198691, B = 114446098, arrivals 176/176. -/
theorem cell7_arrivals :
    iter 176 114446098 = 1 ∧ iter 176 1030014881 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114446098 ↔ P 1030014881 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 11457533. -/
theorem cell7_meet : iter 16 114446098 = iter 16 1030014881 := by
  decide +kernel
/-- Cell 8 at j = 776: u = 419 + 776*512 = 397731, B = 229093138, arrivals 150/150. -/
theorem cell8_arrivals :
    iter 150 229093138 = 1 ∧ iter 150 2061838241 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 229093138 ↔ P 2061838241 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 17201387. -/
theorem cell8_meet : iter 18 229093138 = iter 18 2061838241 := by
  decide +kernel
/-- Cell 9 at j = 776: u = 675 + 776*1024 = 795299, B = 458092306, arrivals 178/178. -/
theorem cell9_arrivals :
    iter 178 458092306 = 1 ∧ iter 178 4122830753 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 458092306 ↔ P 4122830753 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 9673796. -/
theorem cell9_meet : iter 23 458092306 = iter 23 4122830753 := by
  decide +kernel
/-- Cell 10 at j = 776: u = 163 + 776*2048 = 1589411, B = 915500818, arrivals 103/187. -/
theorem cell10_arrivals :
    iter 103 915500818 = 1 ∧ iter 187 8239507361 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 915500818 ↔ P 8239507361 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 186, value 2. -/
theorem cell10_meet : iter 186 915500818 = iter 186 8239507361 := by
  decide +kernel
/-- Cell 11 at j = 776: u = 1187 + 776*4096 = 3179683, B = 1831497490, arrivals 104/123. -/
theorem cell11_arrivals :
    iter 104 1831497490 = 1 ∧ iter 123 16483477409 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1831497490 ↔ P 16483477409 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1831497490 ≠ iter k 16483477409 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 776: u = 7331 + 776*8192 = 6364323, B = 3665850130, arrivals 143/116. -/
theorem cell12_arrivals :
    iter 143 3665850130 = 1 ∧ iter 116 32992651169 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3665850130 ↔ P 32992651169 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3665850130 ≠ iter k 32992651169 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 776: u = 3235 + 776*16384 = 12717219, B = 7325118226, arrivals 190/190. -/
theorem cell13_arrivals :
    iter 190 7325118226 = 1 ∧ iter 190 65926064033 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7325118226 ↔ P 65926064033 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 167, value 344. -/
theorem cell13_meet : iter 167 7325118226 = iter 167 65926064033 := by
  decide +kernel
/-- Cell 14 at j = 776: u = 11427 + 776*32768 = 25439395, B = 14653091602, arrivals 164/164. -/
theorem cell14_arrivals :
    iter 164 14653091602 = 1 ∧ iter 164 131877824417 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14653091602 ↔ P 131877824417 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 30, value 65272007. -/
theorem cell14_meet : iter 30 14653091602 = iter 30 131877824417 := by
  decide +kernel
/-- Cell 16 at j = 776: u = 27811 + 776*131072 = 101739683, B = 58602057490, arrivals 112/315. -/
theorem cell16_arrivals :
    iter 112 58602057490 = 1 ∧ iter 315 527418517409 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58602057490 ↔ P 527418517409 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 58602057490 ≠ iter k 527418517409 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 776: u = 224419 + 776*262144 = 203648163, B = 117301341970, arrivals 270/186. -/
theorem cell17_arrivals :
    iter 270 117301341970 = 1 ∧ iter 186 1055712077729 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117301341970 ↔ P 1055712077729 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 269, value 2. -/
theorem cell17_meet : iter 269 117301341970 = iter 269 1055712077729 := by
  decide +kernel
/-- Cell 18 at j = 776: u = 93347 + 776*524288 = 406940835, B = 234397921042, arrivals 84/195. -/
theorem cell18_arrivals :
    iter 84 234397921042 = 1 ∧ iter 195 2109581289377 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 234397921042 ↔ P 2109581289377 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 234397921042 ≠ iter k 2109581289377 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 776: u = 409824419 + 776*452984832 = 351926054051, B = 202709407133458, arrivals 154/154. -/
theorem cell28_arrivals :
    iter 154 202709407133458 = 1 ∧ iter 154 1824384664201121 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 202709407133458 ↔ P 1824384664201121 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 47, value 5022144470. -/
theorem cell28_meet : iter 47 202709407133458 = iter 47 1824384664201121 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 776: [1, 4, 11, 12, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1788562 ≠ iter k 16097057 ∧
    iter k 14314258 ≠ iter k 128828321 ∧
    iter k 1831497490 ≠ iter k 16483477409 ∧
    iter k 3665850130 ≠ iter k 32992651169 ∧
    iter k 58602057490 ≠ iter k 527418517409 ∧
    iter k 234397921042 ≠ iter k 2109581289377 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell11_never_meet k, cell12_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ776
