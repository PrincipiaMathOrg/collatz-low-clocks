set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1565.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1565, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1565 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1565.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1565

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










/-- Cell 0 at j = 1565: u = 0 + 1565*2 = 3130, B = 1802962, arrivals 178/86. -/
theorem cell0_arrivals :
    iter 178 1802962 = 1 ∧ iter 86 16226657 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1802962 ↔ P 16226657 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 177, value 2. -/
theorem cell0_meet : iter 177 1802962 = iter 177 16226657 := by
  decide +kernel
/-- Cell 1 at j = 1565: u = 1 + 1565*4 = 6261, B = 3606418, arrivals 79/95. -/
theorem cell1_arrivals :
    iter 79 3606418 = 1 ∧ iter 95 32457761 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3606418 ↔ P 32457761 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 94, value 2. -/
theorem cell1_meet : iter 94 3606418 = iter 94 32457761 := by
  decide +kernel
/-- Cell 2 at j = 1565: u = 7 + 1565*8 = 12527, B = 7215634, arrivals 53/134. -/
theorem cell2_arrivals :
    iter 53 7215634 = 1 ∧ iter 134 64940705 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7215634 ↔ P 64940705 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7215634 ≠ iter k 64940705 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1565: u = 11 + 1565*16 = 25051, B = 14429458, arrivals 119/173. -/
theorem cell3_arrivals :
    iter 119 14429458 = 1 ∧ iter 173 129865121 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14429458 ↔ P 129865121 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 172, value 2. -/
theorem cell3_meet : iter 172 14429458 = iter 172 129865121 := by
  decide +kernel
/-- Cell 4 at j = 1565: u = 19 + 1565*32 = 50099, B = 28857106, arrivals 155/182. -/
theorem cell4_arrivals :
    iter 155 28857106 = 1 ∧ iter 182 259713953 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28857106 ↔ P 259713953 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 28857106 ≠ iter k 259713953 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1565: u = 3 + 1565*64 = 100163, B = 57693970, arrivals 121/194. -/
theorem cell5_arrivals :
    iter 121 57693970 = 1 ∧ iter 194 519245729 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57693970 ↔ P 519245729 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 57693970 ≠ iter k 519245729 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1565: u = 99 + 1565*128 = 200419, B = 115441426, arrivals 122/195. -/
theorem cell6_arrivals :
    iter 122 115441426 = 1 ∧ iter 195 1038972833 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115441426 ↔ P 1038972833 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 115441426 ≠ iter k 1038972833 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1565: u = 35 + 1565*256 = 400675, B = 230788882, arrivals 185/93. -/
theorem cell7_arrivals :
    iter 185 230788882 = 1 ∧ iter 93 2077099937 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 230788882 ↔ P 2077099937 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 184, value 2. -/
theorem cell7_meet : iter 184 230788882 = iter 184 2077099937 := by
  decide +kernel
/-- Cell 8 at j = 1565: u = 419 + 1565*512 = 801699, B = 461778706, arrivals 159/102. -/
theorem cell8_arrivals :
    iter 159 461778706 = 1 ∧ iter 102 4156008353 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 461778706 ↔ P 4156008353 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 461778706 ≠ iter k 4156008353 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1565: u = 675 + 1565*1024 = 1603235, B = 923463442, arrivals 187/87. -/
theorem cell9_arrivals :
    iter 187 923463442 = 1 ∧ iter 87 8311170977 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 923463442 ↔ P 8311170977 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 186, value 2. -/
theorem cell9_meet : iter 186 923463442 = iter 186 8311170977 := by
  decide +kernel
/-- Cell 10 at j = 1565: u = 163 + 1565*2048 = 3205283, B = 1846243090, arrivals 253/180. -/
theorem cell10_arrivals :
    iter 253 1846243090 = 1 ∧ iter 180 16616187809 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1846243090 ↔ P 16616187809 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1846243090 ≠ iter k 16616187809 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1565: u = 1187 + 1565*4096 = 6411427, B = 3692982034, arrivals 127/189. -/
theorem cell11_arrivals :
    iter 127 3692982034 = 1 ∧ iter 189 33236838305 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3692982034 ↔ P 33236838305 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 188, value 2. -/
theorem cell11_meet : iter 188 3692982034 = iter 188 33236838305 := by
  decide +kernel
/-- Cell 12 at j = 1565: u = 7331 + 1565*8192 = 12827811, B = 7388819218, arrivals 190/182. -/
theorem cell12_arrivals :
    iter 190 7388819218 = 1 ∧ iter 182 66499372961 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7388819218 ↔ P 66499372961 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 189, value 2. -/
theorem cell12_meet : iter 189 7388819218 = iter 189 66499372961 := by
  decide +kernel
/-- Cell 13 at j = 1565: u = 3235 + 1565*16384 = 25644195, B = 14771056402, arrivals 126/126. -/
theorem cell13_arrivals :
    iter 126 14771056402 = 1 ∧ iter 126 132939507617 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14771056402 ↔ P 132939507617 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 65, value 2225684. -/
theorem cell13_meet : iter 65 14771056402 = iter 65 132939507617 := by
  decide +kernel
/-- Cell 14 at j = 1565: u = 11427 + 1565*32768 = 51293347, B = 29544967954, arrivals 130/192. -/
theorem cell14_arrivals :
    iter 130 29544967954 = 1 ∧ iter 192 265904711585 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29544967954 ↔ P 265904711585 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 191, value 2. -/
theorem cell14_meet : iter 191 29544967954 = iter 191 265904711585 := by
  decide +kernel
/-- Cell 16 at j = 1565: u = 27811 + 1565*131072 = 205155491, B = 118169562898, arrivals 194/178. -/
theorem cell16_arrivals :
    iter 194 118169562898 = 1 ∧ iter 178 1063526066081 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118169562898 ↔ P 1063526066081 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 193, value 2. -/
theorem cell16_meet : iter 193 118169562898 = iter 193 1063526066081 := by
  decide +kernel
/-- Cell 17 at j = 1565: u = 224419 + 1565*262144 = 410479779, B = 236436352786, arrivals 111/133. -/
theorem cell17_arrivals :
    iter 111 236436352786 = 1 ∧ iter 133 2127927175073 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 236436352786 ↔ P 2127927175073 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 132, value 2. -/
theorem cell17_meet : iter 132 236436352786 = iter 132 2127927175073 := by
  decide +kernel
/-- Cell 18 at j = 1565: u = 93347 + 1565*524288 = 820604067, B = 472667942674, arrivals 207/188. -/
theorem cell18_arrivals :
    iter 207 472667942674 = 1 ∧ iter 188 4254011484065 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 472667942674 ↔ P 4254011484065 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 472667942674 ≠ iter k 4254011484065 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1565: u = 409824419 + 1565*452984832 = 709331086499, B = 408574705823506, arrivals 239/239. -/
theorem cell28_arrivals :
    iter 239 408574705823506 = 1 ∧ iter 239 3677172352411553 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 408574705823506 ↔ P 3677172352411553 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 75, value 60120587. -/
theorem cell28_meet : iter 75 408574705823506 = iter 75 3677172352411553 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1565: [2, 4, 5, 6, 8, 10, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7215634 ≠ iter k 64940705 ∧
    iter k 28857106 ≠ iter k 259713953 ∧
    iter k 57693970 ≠ iter k 519245729 ∧
    iter k 115441426 ≠ iter k 1038972833 ∧
    iter k 461778706 ≠ iter k 4156008353 ∧
    iter k 1846243090 ≠ iter k 16616187809 ∧
    iter k 472667942674 ≠ iter k 4254011484065 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell10_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1565
