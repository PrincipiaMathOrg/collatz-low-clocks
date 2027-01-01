set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 985.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 985, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 985 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 985.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ985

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










/-- Cell 0 at j = 985: u = 0 + 985*2 = 1970, B = 1134802, arrivals 87/90. -/
theorem cell0_arrivals :
    iter 87 1134802 = 1 ∧ iter 90 10213217 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1134802 ↔ P 10213217 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1134802 ≠ iter k 10213217 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 985: u = 1 + 985*4 = 3941, B = 2270098, arrivals 61/61. -/
theorem cell1_arrivals :
    iter 61 2270098 = 1 ∧ iter 61 20430881 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2270098 ↔ P 20430881 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 24, value 71909. -/
theorem cell1_meet : iter 24 2270098 = iter 24 20430881 := by
  decide +kernel
/-- Cell 2 at j = 985: u = 7 + 985*8 = 7887, B = 4542994, arrivals 81/127. -/
theorem cell2_arrivals :
    iter 81 4542994 = 1 ∧ iter 127 40886945 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4542994 ↔ P 40886945 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 126, value 2. -/
theorem cell2_meet : iter 126 4542994 = iter 126 40886945 := by
  decide +kernel
/-- Cell 3 at j = 985: u = 11 + 985*16 = 15771, B = 9084178, arrivals 166/147. -/
theorem cell3_arrivals :
    iter 166 9084178 = 1 ∧ iter 147 81757601 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9084178 ↔ P 81757601 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 9084178 ≠ iter k 81757601 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 985: u = 19 + 985*32 = 31539, B = 18166546, arrivals 94/143. -/
theorem cell4_arrivals :
    iter 94 18166546 = 1 ∧ iter 143 163498913 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18166546 ↔ P 163498913 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 18166546 ≠ iter k 163498913 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 985: u = 3 + 985*64 = 63043, B = 36312850, arrivals 84/92. -/
theorem cell5_arrivals :
    iter 84 36312850 = 1 ∧ iter 92 326815649 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36312850 ↔ P 326815649 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 91, value 2. -/
theorem cell5_meet : iter 91 36312850 = iter 91 326815649 := by
  decide +kernel
/-- Cell 6 at j = 985: u = 99 + 985*128 = 126179, B = 72679186, arrivals 131/123. -/
theorem cell6_arrivals :
    iter 131 72679186 = 1 ∧ iter 123 654112673 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72679186 ↔ P 654112673 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 130, value 2. -/
theorem cell6_meet : iter 130 72679186 = iter 130 654112673 := by
  decide +kernel
/-- Cell 7 at j = 985: u = 35 + 985*256 = 252195, B = 145264402, arrivals 124/124. -/
theorem cell7_arrivals :
    iter 124 145264402 = 1 ∧ iter 124 1307379617 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145264402 ↔ P 1307379617 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 21814265. -/
theorem cell7_meet : iter 17 145264402 = iter 17 1307379617 := by
  decide +kernel
/-- Cell 8 at j = 985: u = 419 + 985*512 = 504739, B = 290729746, arrivals 152/171. -/
theorem cell8_arrivals :
    iter 152 290729746 = 1 ∧ iter 171 2616567713 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 290729746 ↔ P 2616567713 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 290729746 ≠ iter k 2616567713 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 985: u = 675 + 985*1024 = 1009315, B = 581365522, arrivals 134/134. -/
theorem cell9_arrivals :
    iter 134 581365522 = 1 ∧ iter 134 5232289697 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 581365522 ↔ P 5232289697 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 46, value 259262. -/
theorem cell9_meet : iter 46 581365522 = iter 46 5232289697 := by
  decide +kernel
/-- Cell 10 at j = 985: u = 163 + 985*2048 = 2017443, B = 1162047250, arrivals 116/165. -/
theorem cell10_arrivals :
    iter 116 1162047250 = 1 ∧ iter 165 10458425249 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1162047250 ↔ P 10458425249 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1162047250 ≠ iter k 10458425249 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 985: u = 1187 + 985*4096 = 4035747, B = 2324590354, arrivals 258/258. -/
theorem cell11_arrivals :
    iter 258 2324590354 = 1 ∧ iter 258 20921313185 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2324590354 ↔ P 20921313185 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 30, value 279581159. -/
theorem cell11_meet : iter 30 2324590354 = iter 30 20921313185 := by
  decide +kernel
/-- Cell 12 at j = 985: u = 7331 + 985*8192 = 8076451, B = 4652035858, arrivals 221/137. -/
theorem cell12_arrivals :
    iter 221 4652035858 = 1 ∧ iter 137 41868322721 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4652035858 ↔ P 41868322721 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 220, value 2. -/
theorem cell12_meet : iter 220 4652035858 = iter 220 41868322721 := by
  decide +kernel
/-- Cell 13 at j = 985: u = 3235 + 985*16384 = 16141475, B = 9297489682, arrivals 233/233. -/
theorem cell13_arrivals :
    iter 233 9297489682 = 1 ∧ iter 233 83677407137 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9297489682 ↔ P 83677407137 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 86, value 9585317. -/
theorem cell13_meet : iter 86 9297489682 = iter 86 83677407137 := by
  decide +kernel
/-- Cell 14 at j = 985: u = 11427 + 985*32768 = 32287907, B = 18597834514, arrivals 139/153. -/
theorem cell14_arrivals :
    iter 139 18597834514 = 1 ∧ iter 153 167380510625 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18597834514 ↔ P 167380510625 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 152, value 2. -/
theorem cell14_meet : iter 152 18597834514 = iter 152 167380510625 := by
  decide +kernel
/-- Cell 16 at j = 985: u = 27811 + 985*131072 = 129133731, B = 74381029138, arrivals 160/179. -/
theorem cell16_arrivals :
    iter 160 74381029138 = 1 ∧ iter 179 669429262241 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74381029138 ↔ P 669429262241 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 74381029138 ≠ iter k 669429262241 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 985: u = 224419 + 985*262144 = 258436259, B = 148859285266, arrivals 107/142. -/
theorem cell17_arrivals :
    iter 107 148859285266 = 1 ∧ iter 142 1339733567393 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148859285266 ↔ P 1339733567393 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 148859285266 ≠ iter k 1339733567393 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 985: u = 93347 + 985*524288 = 516517027, B = 297513807634, arrivals 105/135. -/
theorem cell18_arrivals :
    iter 105 297513807634 = 1 ∧ iter 135 2677624268705 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 297513807634 ↔ P 2677624268705 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 134, value 2. -/
theorem cell18_meet : iter 134 297513807634 = iter 134 2677624268705 := by
  decide +kernel
/-- Cell 28 at j = 985: u = 409824419 + 985*452984832 = 446599883939, B = 257241533148946, arrivals 224/224. -/
theorem cell28_arrivals :
    iter 224 257241533148946 = 1 ∧ iter 224 2315173798340513 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 257241533148946 ↔ P 2315173798340513 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 36, value 53713081226. -/
theorem cell28_meet : iter 36 257241533148946 = iter 36 2315173798340513 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 985: [0, 3, 4, 8, 10, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1134802 ≠ iter k 10213217 ∧
    iter k 9084178 ≠ iter k 81757601 ∧
    iter k 18166546 ≠ iter k 163498913 ∧
    iter k 290729746 ≠ iter k 2616567713 ∧
    iter k 1162047250 ≠ iter k 10458425249 ∧
    iter k 74381029138 ≠ iter k 669429262241 ∧
    iter k 148859285266 ≠ iter k 1339733567393 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell8_never_meet k, cell10_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ985
