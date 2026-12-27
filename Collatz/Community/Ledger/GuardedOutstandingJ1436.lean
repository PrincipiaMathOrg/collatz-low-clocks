set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1436.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1436, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1436 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1436.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1436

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










/-- Cell 0 at j = 1436: u = 0 + 1436*2 = 2872, B = 1654354, arrivals 51/181. -/
theorem cell0_arrivals :
    iter 51 1654354 = 1 ∧ iter 181 14889185 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1654354 ↔ P 14889185 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 180, value 2. -/
theorem cell0_meet : iter 180 1654354 = iter 180 14889185 := by
  decide +kernel
/-- Cell 1 at j = 1436: u = 1 + 1436*4 = 5745, B = 3309202, arrivals 60/174. -/
theorem cell1_arrivals :
    iter 60 3309202 = 1 ∧ iter 174 29782817 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3309202 ↔ P 29782817 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 173, value 2. -/
theorem cell1_meet : iter 173 3309202 = iter 173 29782817 := by
  decide +kernel
/-- Cell 2 at j = 1436: u = 7 + 1436*8 = 11495, B = 6621202, arrivals 156/99. -/
theorem cell2_arrivals :
    iter 156 6621202 = 1 ∧ iter 99 59590817 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6621202 ↔ P 59590817 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6621202 ≠ iter k 59590817 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1436: u = 11 + 1436*16 = 22987, B = 13240594, arrivals 138/127. -/
theorem cell3_arrivals :
    iter 138 13240594 = 1 ∧ iter 127 119165345 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13240594 ↔ P 119165345 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 13240594 ≠ iter k 119165345 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1436: u = 19 + 1436*32 = 45971, B = 26479378, arrivals 120/101. -/
theorem cell4_arrivals :
    iter 120 26479378 = 1 ∧ iter 101 238314401 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26479378 ↔ P 238314401 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 26479378 ≠ iter k 238314401 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1436: u = 3 + 1436*64 = 91907, B = 52938514, arrivals 102/83. -/
theorem cell5_arrivals :
    iter 102 52938514 = 1 ∧ iter 83 476446625 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52938514 ↔ P 476446625 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 52938514 ≠ iter k 476446625 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1436: u = 99 + 1436*128 = 183907, B = 105930514, arrivals 122/130. -/
theorem cell6_arrivals :
    iter 122 105930514 = 1 ∧ iter 130 953374625 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105930514 ↔ P 953374625 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 129, value 2. -/
theorem cell6_meet : iter 129 105930514 = iter 129 953374625 := by
  decide +kernel
/-- Cell 7 at j = 1436: u = 35 + 1436*256 = 367651, B = 211767058, arrivals 69/69. -/
theorem cell7_arrivals :
    iter 69 211767058 = 1 ∧ iter 69 1905903521 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 211767058 ↔ P 1905903521 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 21200618. -/
theorem cell7_meet : iter 16 211767058 = iter 16 1905903521 := by
  decide +kernel
/-- Cell 8 at j = 1436: u = 419 + 1436*512 = 735651, B = 423735058, arrivals 208/105. -/
theorem cell8_arrivals :
    iter 208 423735058 = 1 ∧ iter 105 3813615521 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 423735058 ↔ P 3813615521 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 423735058 ≠ iter k 3813615521 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1436: u = 675 + 1436*1024 = 1471139, B = 847376146, arrivals 125/125. -/
theorem cell9_arrivals :
    iter 125 847376146 = 1 ∧ iter 125 7626385313 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 847376146 ↔ P 7626385313 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 38, value 3582947. -/
theorem cell9_meet : iter 38 847376146 = iter 38 7626385313 := by
  decide +kernel
/-- Cell 10 at j = 1436: u = 163 + 1436*2048 = 2941091, B = 1694068498, arrivals 72/88. -/
theorem cell10_arrivals :
    iter 72 1694068498 = 1 ∧ iter 88 15246616481 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1694068498 ↔ P 15246616481 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 87, value 2. -/
theorem cell10_meet : iter 87 1694068498 = iter 87 15246616481 := by
  decide +kernel
/-- Cell 11 at j = 1436: u = 1187 + 1436*4096 = 5883043, B = 3388632850, arrivals 173/173. -/
theorem cell11_arrivals :
    iter 173 3388632850 = 1 ∧ iter 173 30497695649 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3388632850 ↔ P 30497695649 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 28, value 20126162. -/
theorem cell11_meet : iter 28 3388632850 = iter 28 30497695649 := by
  decide +kernel
/-- Cell 12 at j = 1436: u = 7331 + 1436*8192 = 11771043, B = 6780120850, arrivals 166/204. -/
theorem cell12_arrivals :
    iter 166 6780120850 = 1 ∧ iter 204 61021087649 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6780120850 ↔ P 61021087649 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 203, value 2. -/
theorem cell12_meet : iter 203 6780120850 = iter 203 61021087649 := by
  decide +kernel
/-- Cell 13 at j = 1436: u = 3235 + 1436*16384 = 23530659, B = 13553659666, arrivals 251/232. -/
theorem cell13_arrivals :
    iter 251 13553659666 = 1 ∧ iter 232 121982936993 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13553659666 ↔ P 121982936993 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 13553659666 ≠ iter k 121982936993 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1436: u = 11427 + 1436*32768 = 47066275, B = 27110174482, arrivals 176/92. -/
theorem cell14_arrivals :
    iter 176 27110174482 = 1 ∧ iter 92 243991570337 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27110174482 ↔ P 243991570337 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 175, value 2. -/
theorem cell14_meet : iter 175 27110174482 = iter 175 243991570337 := by
  decide +kernel
/-- Cell 16 at j = 1436: u = 27811 + 1436*131072 = 188247203, B = 108430389010, arrivals 178/300. -/
theorem cell16_arrivals :
    iter 178 108430389010 = 1 ∧ iter 300 975873501089 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108430389010 ↔ P 975873501089 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 299, value 2. -/
theorem cell16_meet : iter 299 108430389010 = iter 299 975873501089 := by
  decide +kernel
/-- Cell 17 at j = 1436: u = 224419 + 1436*262144 = 376663203, B = 216958005010, arrivals 114/301. -/
theorem cell17_arrivals :
    iter 114 216958005010 = 1 ∧ iter 301 1952622045089 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 216958005010 ↔ P 1952622045089 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 216958005010 ≠ iter k 1952622045089 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1436: u = 93347 + 1436*524288 = 752970915, B = 433711247122, arrivals 115/218. -/
theorem cell18_arrivals :
    iter 115 433711247122 = 1 ∧ iter 218 3903401224097 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 433711247122 ↔ P 3903401224097 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 433711247122 ≠ iter k 3903401224097 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1436: u = 409824419 + 1436*452984832 = 650896043171, B = 374916120866578, arrivals 158/215. -/
theorem cell28_arrivals :
    iter 158 374916120866578 = 1 ∧ iter 215 3374245087799201 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 374916120866578 ↔ P 3374245087799201 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 374916120866578 ≠ iter k 3374245087799201 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 1436: [2, 3, 4, 5, 8, 13, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6621202 ≠ iter k 59590817 ∧
    iter k 13240594 ≠ iter k 119165345 ∧
    iter k 26479378 ≠ iter k 238314401 ∧
    iter k 52938514 ≠ iter k 476446625 ∧
    iter k 423735058 ≠ iter k 3813615521 ∧
    iter k 13553659666 ≠ iter k 121982936993 ∧
    iter k 216958005010 ≠ iter k 1952622045089 ∧
    iter k 433711247122 ≠ iter k 3903401224097 ∧
    iter k 374916120866578 ≠ iter k 3374245087799201 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1436
