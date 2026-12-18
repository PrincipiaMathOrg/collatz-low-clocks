set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 230.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 230, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 230 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 230.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ230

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










/-- Cell 0 at j = 230: u = 0 + 230*2 = 460, B = 265042, arrivals 69/69. -/
theorem cell0_arrivals :
    iter 69 265042 = 1 ∧ iter 69 2385377 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 265042 ↔ P 2385377 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 47, value 533. -/
theorem cell0_meet : iter 47 265042 = iter 47 2385377 := by
  decide +kernel
/-- Cell 1 at j = 230: u = 1 + 230*4 = 921, B = 530578, arrivals 70/135. -/
theorem cell1_arrivals :
    iter 70 530578 = 1 ∧ iter 135 4775201 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 530578 ↔ P 4775201 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 530578 ≠ iter k 4775201 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 230: u = 7 + 230*8 = 1847, B = 1063954, arrivals 128/98. -/
theorem cell2_arrivals :
    iter 128 1063954 = 1 ∧ iter 98 9575585 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1063954 ↔ P 9575585 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 127, value 2. -/
theorem cell2_meet : iter 127 1063954 = iter 127 9575585 := by
  decide +kernel
/-- Cell 3 at j = 230: u = 11 + 230*16 = 3691, B = 2126098, arrivals 91/102. -/
theorem cell3_arrivals :
    iter 91 2126098 = 1 ∧ iter 102 19134881 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2126098 ↔ P 19134881 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 2126098 ≠ iter k 19134881 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 230: u = 19 + 230*32 = 7379, B = 4250386, arrivals 92/100. -/
theorem cell4_arrivals :
    iter 92 4250386 = 1 ∧ iter 100 38253473 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4250386 ↔ P 38253473 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 99, value 2. -/
theorem cell4_meet : iter 99 4250386 = iter 99 38253473 := by
  decide +kernel
/-- Cell 5 at j = 230: u = 3 + 230*64 = 14723, B = 8480530, arrivals 74/74. -/
theorem cell5_arrivals :
    iter 74 8480530 = 1 ∧ iter 74 76324769 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8480530 ↔ P 76324769 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 20, value 477569. -/
theorem cell5_meet : iter 20 8480530 = iter 20 76324769 := by
  decide +kernel
/-- Cell 6 at j = 230: u = 99 + 230*128 = 29539, B = 17014546, arrivals 113/105. -/
theorem cell6_arrivals :
    iter 113 17014546 = 1 ∧ iter 105 153130913 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17014546 ↔ P 153130913 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 112, value 2. -/
theorem cell6_meet : iter 112 17014546 = iter 112 153130913 := by
  decide +kernel
/-- Cell 7 at j = 230: u = 35 + 230*256 = 58915, B = 33935122, arrivals 152/76. -/
theorem cell7_arrivals :
    iter 152 33935122 = 1 ∧ iter 76 305416097 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33935122 ↔ P 305416097 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 151, value 2. -/
theorem cell7_meet : iter 151 33935122 = iter 151 305416097 := by
  decide +kernel
/-- Cell 8 at j = 230: u = 419 + 230*512 = 118179, B = 68071186, arrivals 77/77. -/
theorem cell8_arrivals :
    iter 77 68071186 = 1 ∧ iter 77 612640673 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68071186 ↔ P 612640673 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 52, value 1424. -/
theorem cell8_meet : iter 52 68071186 = iter 52 612640673 := by
  decide +kernel
/-- Cell 9 at j = 230: u = 675 + 230*1024 = 236195, B = 136048402, arrivals 181/181. -/
theorem cell9_arrivals :
    iter 181 136048402 = 1 ∧ iter 181 1224435617 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136048402 ↔ P 1224435617 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 49, value 5528648. -/
theorem cell9_meet : iter 49 136048402 = iter 49 1224435617 := by
  decide +kernel
/-- Cell 10 at j = 230: u = 163 + 230*2048 = 471203, B = 271413010, arrivals 220/190. -/
theorem cell10_arrivals :
    iter 220 271413010 = 1 ∧ iter 190 2442717089 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 271413010 ↔ P 2442717089 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 219, value 2. -/
theorem cell10_meet : iter 219 271413010 = iter 219 2442717089 := by
  decide +kernel
/-- Cell 11 at j = 230: u = 1187 + 230*4096 = 943267, B = 543321874, arrivals 110/110. -/
theorem cell11_arrivals :
    iter 110 543321874 = 1 ∧ iter 110 4889896865 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 543321874 ↔ P 4889896865 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 64, value 491204. -/
theorem cell11_meet : iter 64 543321874 = iter 64 4889896865 := by
  decide +kernel
/-- Cell 12 at j = 230: u = 7331 + 230*8192 = 1891491, B = 1089498898, arrivals 165/108. -/
theorem cell12_arrivals :
    iter 165 1089498898 = 1 ∧ iter 108 9805490081 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1089498898 ↔ P 9805490081 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1089498898 ≠ iter k 9805490081 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 230: u = 3235 + 230*16384 = 3771555, B = 2172415762, arrivals 82/193. -/
theorem cell13_arrivals :
    iter 82 2172415762 = 1 ∧ iter 193 19551741857 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2172415762 ↔ P 19551741857 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 2172415762 ≠ iter k 19551741857 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 230: u = 11427 + 230*32768 = 7548067, B = 4347686674, arrivals 159/232. -/
theorem cell14_arrivals :
    iter 159 4347686674 = 1 ∧ iter 232 39129180065 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4347686674 ↔ P 39129180065 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 4347686674 ≠ iter k 39129180065 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 230: u = 27811 + 230*131072 = 30174371, B = 17380437778, arrivals 142/142. -/
theorem cell16_arrivals :
    iter 142 17380437778 = 1 ∧ iter 142 156423940001 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17380437778 ↔ P 156423940001 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 53, value 60554. -/
theorem cell16_meet : iter 53 17380437778 = iter 53 156423940001 := by
  decide +kernel
/-- Cell 17 at j = 230: u = 224419 + 230*262144 = 60517539, B = 34858102546, arrivals 235/227. -/
theorem cell17_arrivals :
    iter 235 34858102546 = 1 ∧ iter 227 313722922913 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34858102546 ↔ P 313722922913 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 234, value 2. -/
theorem cell17_meet : iter 234 34858102546 = iter 234 313722922913 := by
  decide +kernel
/-- Cell 18 at j = 230: u = 93347 + 230*524288 = 120679587, B = 69511442194, arrivals 125/125. -/
theorem cell18_arrivals :
    iter 125 69511442194 = 1 ∧ iter 125 625602979745 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69511442194 ↔ P 625602979745 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 104, value 821. -/
theorem cell18_meet : iter 104 69511442194 = iter 104 625602979745 := by
  decide +kernel
/-- Cell 28 at j = 230: u = 409824419 + 230*452984832 = 104596335779, B = 60247489408786, arrivals 195/203. -/
theorem cell28_arrivals :
    iter 195 60247489408786 = 1 ∧ iter 203 542227404679073 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60247489408786 ↔ P 542227404679073 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 202, value 2. -/
theorem cell28_meet : iter 202 60247489408786 = iter 202 542227404679073 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 230: [1, 3, 12, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 530578 ≠ iter k 4775201 ∧
    iter k 2126098 ≠ iter k 19134881 ∧
    iter k 1089498898 ≠ iter k 9805490081 ∧
    iter k 2172415762 ≠ iter k 19551741857 ∧
    iter k 4347686674 ≠ iter k 39129180065 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ230
