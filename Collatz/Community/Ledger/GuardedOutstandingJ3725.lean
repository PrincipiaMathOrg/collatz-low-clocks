set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3725.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3725, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3725 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3725.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3725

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










/-- Cell 0 at j = 3725: u = 0 + 3725*2 = 7450, B = 4291282, arrivals 100/157. -/
theorem cell0_arrivals :
    iter 100 4291282 = 1 ∧ iter 157 38621537 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4291282 ↔ P 38621537 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4291282 ≠ iter k 38621537 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3725: u = 1 + 3725*4 = 14901, B = 8583058, arrivals 85/242. -/
theorem cell1_arrivals :
    iter 85 8583058 = 1 ∧ iter 242 77247521 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8583058 ↔ P 77247521 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8583058 ≠ iter k 77247521 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3725: u = 7 + 3725*8 = 29807, B = 17168914, arrivals 86/140. -/
theorem cell2_arrivals :
    iter 86 17168914 = 1 ∧ iter 140 154520225 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17168914 ↔ P 154520225 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 139, value 2. -/
theorem cell2_meet : iter 139 17168914 = iter 139 154520225 := by
  decide +kernel
/-- Cell 3 at j = 3725: u = 11 + 3725*16 = 59611, B = 34336018, arrivals 103/122. -/
theorem cell3_arrivals :
    iter 103 34336018 = 1 ∧ iter 122 309024161 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34336018 ↔ P 309024161 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 34336018 ≠ iter k 309024161 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3725: u = 19 + 3725*32 = 119219, B = 68670226, arrivals 153/88. -/
theorem cell4_arrivals :
    iter 153 68670226 = 1 ∧ iter 88 618032033 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68670226 ↔ P 618032033 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 68670226 ≠ iter k 618032033 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3725: u = 3 + 3725*64 = 238403, B = 137320210, arrivals 143/143. -/
theorem cell5_arrivals :
    iter 143 137320210 = 1 ∧ iter 143 1235881889 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137320210 ↔ P 1235881889 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 44, value 6613724. -/
theorem cell5_meet : iter 44 137320210 = iter 44 1235881889 := by
  decide +kernel
/-- Cell 6 at j = 3725: u = 99 + 3725*128 = 476899, B = 274693906, arrivals 220/125. -/
theorem cell6_arrivals :
    iter 220 274693906 = 1 ∧ iter 125 2472245153 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 274693906 ↔ P 2472245153 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 274693906 ≠ iter k 2472245153 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3725: u = 35 + 3725*256 = 953635, B = 549293842, arrivals 107/164. -/
theorem cell7_arrivals :
    iter 107 549293842 = 1 ∧ iter 164 4943644577 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 549293842 ↔ P 4943644577 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 549293842 ≠ iter k 4943644577 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3725: u = 419 + 3725*512 = 1907619, B = 1098788626, arrivals 157/184. -/
theorem cell8_arrivals :
    iter 157 1098788626 = 1 ∧ iter 184 9889097633 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1098788626 ↔ P 9889097633 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1098788626 ≠ iter k 9889097633 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3725: u = 675 + 3725*1024 = 3815075, B = 2197483282, arrivals 109/212. -/
theorem cell9_arrivals :
    iter 109 2197483282 = 1 ∧ iter 212 19777349537 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2197483282 ↔ P 19777349537 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2197483282 ≠ iter k 19777349537 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3725: u = 163 + 3725*2048 = 7628963, B = 4394282770, arrivals 148/167. -/
theorem cell10_arrivals :
    iter 148 4394282770 = 1 ∧ iter 167 39548544929 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4394282770 ↔ P 39548544929 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4394282770 ≠ iter k 39548544929 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3725: u = 1187 + 3725*4096 = 15258787, B = 8789061394, arrivals 271/141. -/
theorem cell11_arrivals :
    iter 271 8789061394 = 1 ∧ iter 141 79101552545 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8789061394 ↔ P 79101552545 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 270, value 2. -/
theorem cell11_meet : iter 270 8789061394 = iter 270 79101552545 := by
  decide +kernel
/-- Cell 12 at j = 3725: u = 7331 + 3725*8192 = 30522531, B = 17580977938, arrivals 169/299. -/
theorem cell12_arrivals :
    iter 169 17580977938 = 1 ∧ iter 299 158228801441 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17580977938 ↔ P 158228801441 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 298, value 2. -/
theorem cell12_meet : iter 298 17580977938 = iter 298 158228801441 := by
  decide +kernel
/-- Cell 13 at j = 3725: u = 3235 + 3725*16384 = 61033635, B = 35155373842, arrivals 113/113. -/
theorem cell13_arrivals :
    iter 113 35155373842 = 1 ∧ iter 113 316398364577 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35155373842 ↔ P 316398364577 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 56, value 137792. -/
theorem cell13_meet : iter 56 35155373842 = iter 56 316398364577 := by
  decide +kernel
/-- Cell 14 at j = 3725: u = 11427 + 3725*32768 = 122072227, B = 70313602834, arrivals 190/190. -/
theorem cell14_arrivals :
    iter 190 70313602834 = 1 ∧ iter 190 632822425505 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70313602834 ↔ P 632822425505 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 69, value 17878655. -/
theorem cell14_meet : iter 69 70313602834 = iter 69 632822425505 := by
  decide +kernel
/-- Cell 16 at j = 3725: u = 27811 + 3725*131072 = 488271011, B = 281244102418, arrivals 322/154. -/
theorem cell16_arrivals :
    iter 322 281244102418 = 1 ∧ iter 154 2531196921761 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 281244102418 ↔ P 2531196921761 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 321, value 2. -/
theorem cell16_meet : iter 321 281244102418 = iter 321 2531196921761 := by
  decide +kernel
/-- Cell 17 at j = 3725: u = 224419 + 3725*262144 = 976710819, B = 562585431826, arrivals 174/155. -/
theorem cell17_arrivals :
    iter 174 562585431826 = 1 ∧ iter 155 5063268886433 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 562585431826 ↔ P 5063268886433 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 562585431826 ≠ iter k 5063268886433 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3725: u = 93347 + 3725*524288 = 1953066147, B = 1124966100754, arrivals 240/167. -/
theorem cell18_arrivals :
    iter 240 1124966100754 = 1 ∧ iter 167 10124694906785 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1124966100754 ↔ P 10124694906785 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1124966100754 ≠ iter k 10124694906785 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3725: u = 409824419 + 3725*452984832 = 1687778323619, B = 972160314404626, arrivals 226/226. -/
theorem cell28_arrivals :
    iter 226 972160314404626 = 1 ∧ iter 226 8749442829641633 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 972160314404626 ↔ P 8749442829641633 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 81, value 14664919490. -/
theorem cell28_meet : iter 81 972160314404626 = iter 81 8749442829641633 := by
  decide +kernel
/-- The 11 opposite-parity cells at j = 3725: [0, 1, 3, 4, 6, 7, 8, 9, 10, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4291282 ≠ iter k 38621537 ∧
    iter k 8583058 ≠ iter k 77247521 ∧
    iter k 34336018 ≠ iter k 309024161 ∧
    iter k 68670226 ≠ iter k 618032033 ∧
    iter k 274693906 ≠ iter k 2472245153 ∧
    iter k 549293842 ≠ iter k 4943644577 ∧
    iter k 1098788626 ≠ iter k 9889097633 ∧
    iter k 2197483282 ≠ iter k 19777349537 ∧
    iter k 4394282770 ≠ iter k 39548544929 ∧
    iter k 562585431826 ≠ iter k 5063268886433 ∧
    iter k 1124966100754 ≠ iter k 10124694906785 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3725
