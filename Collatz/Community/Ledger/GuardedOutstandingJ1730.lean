set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1730.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1730, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1730 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1730.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1730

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










/-- Cell 0 at j = 1730: u = 0 + 1730*2 = 3460, B = 1993042, arrivals 110/121. -/
theorem cell0_arrivals :
    iter 110 1993042 = 1 ∧ iter 121 17937377 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1993042 ↔ P 17937377 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1993042 ≠ iter k 17937377 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1730: u = 1 + 1730*4 = 6921, B = 3986578, arrivals 141/141. -/
theorem cell1_arrivals :
    iter 141 3986578 = 1 ∧ iter 141 35879201 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3986578 ↔ P 35879201 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 48, value 1334. -/
theorem cell1_meet : iter 48 3986578 = iter 48 35879201 := by
  decide +kernel
/-- Cell 2 at j = 1730: u = 7 + 1730*8 = 13847, B = 7975954, arrivals 150/104. -/
theorem cell2_arrivals :
    iter 150 7975954 = 1 ∧ iter 104 71783585 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7975954 ↔ P 71783585 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 149, value 2. -/
theorem cell2_meet : iter 149 7975954 = iter 149 71783585 := by
  decide +kernel
/-- Cell 3 at j = 1730: u = 11 + 1730*16 = 27691, B = 15950098, arrivals 86/81. -/
theorem cell3_arrivals :
    iter 86 15950098 = 1 ∧ iter 81 143550881 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15950098 ↔ P 143550881 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 15950098 ≠ iter k 143550881 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1730: u = 19 + 1730*32 = 55379, B = 31898386, arrivals 82/144. -/
theorem cell4_arrivals :
    iter 82 31898386 = 1 ∧ iter 144 287085473 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31898386 ↔ P 287085473 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 143, value 2. -/
theorem cell4_meet : iter 143 31898386 = iter 143 287085473 := by
  decide +kernel
/-- Cell 5 at j = 1730: u = 3 + 1730*64 = 110723, B = 63776530, arrivals 172/126. -/
theorem cell5_arrivals :
    iter 172 63776530 = 1 ∧ iter 126 573988769 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63776530 ↔ P 573988769 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 171, value 2. -/
theorem cell5_meet : iter 171 63776530 = iter 171 573988769 := by
  decide +kernel
/-- Cell 6 at j = 1730: u = 99 + 1730*128 = 221539, B = 127606546, arrivals 108/146. -/
theorem cell6_arrivals :
    iter 108 127606546 = 1 ∧ iter 146 1148458913 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127606546 ↔ P 1148458913 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 145, value 2. -/
theorem cell6_meet : iter 145 127606546 = iter 145 1148458913 := by
  decide +kernel
/-- Cell 7 at j = 1730: u = 35 + 1730*256 = 442915, B = 255119122, arrivals 117/147. -/
theorem cell7_arrivals :
    iter 117 255119122 = 1 ∧ iter 147 2296072097 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 255119122 ↔ P 2296072097 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 146, value 2. -/
theorem cell7_meet : iter 146 255119122 = iter 146 2296072097 := by
  decide +kernel
/-- Cell 8 at j = 1730: u = 419 + 1730*512 = 886179, B = 510439186, arrivals 110/86. -/
theorem cell8_arrivals :
    iter 110 510439186 = 1 ∧ iter 86 4593952673 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 510439186 ↔ P 4593952673 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 109, value 2. -/
theorem cell8_meet : iter 109 510439186 = iter 109 4593952673 := by
  decide +kernel
/-- Cell 9 at j = 1730: u = 675 + 1730*1024 = 1772195, B = 1020784402, arrivals 195/260. -/
theorem cell9_arrivals :
    iter 195 1020784402 = 1 ∧ iter 260 9187059617 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1020784402 ↔ P 9187059617 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1020784402 ≠ iter k 9187059617 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1730: u = 163 + 1730*2048 = 3543203, B = 2040885010, arrivals 177/120. -/
theorem cell10_arrivals :
    iter 177 2040885010 = 1 ∧ iter 120 18367965089 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2040885010 ↔ P 18367965089 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2040885010 ≠ iter k 18367965089 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1730: u = 1187 + 1730*4096 = 7087267, B = 4082265874, arrivals 216/216. -/
theorem cell11_arrivals :
    iter 216 4082265874 = 1 ∧ iter 216 36740392865 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4082265874 ↔ P 36740392865 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 82, value 30791. -/
theorem cell11_meet : iter 82 4082265874 = iter 82 36740392865 := by
  decide +kernel
/-- Cell 12 at j = 1730: u = 7331 + 1730*8192 = 14179491, B = 8167386898, arrivals 174/179. -/
theorem cell12_arrivals :
    iter 174 8167386898 = 1 ∧ iter 179 73506482081 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8167386898 ↔ P 73506482081 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8167386898 ≠ iter k 73506482081 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1730: u = 3235 + 1730*16384 = 28347555, B = 16328191762, arrivals 123/199. -/
theorem cell13_arrivals :
    iter 123 16328191762 = 1 ∧ iter 199 146953725857 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16328191762 ↔ P 146953725857 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 198, value 2. -/
theorem cell13_meet : iter 198 16328191762 = iter 198 146953725857 := by
  decide +kernel
/-- Cell 14 at j = 1730: u = 11427 + 1730*32768 = 56700067, B = 32659238674, arrivals 127/127. -/
theorem cell14_arrivals :
    iter 127 32659238674 = 1 ∧ iter 127 293933148065 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32659238674 ↔ P 293933148065 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 37, value 30687221. -/
theorem cell14_meet : iter 37 32659238674 = iter 37 293933148065 := by
  decide +kernel
/-- Cell 16 at j = 1730: u = 27811 + 1730*131072 = 226782371, B = 130626645778, arrivals 221/126. -/
theorem cell16_arrivals :
    iter 221 130626645778 = 1 ∧ iter 126 1175639812001 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130626645778 ↔ P 1175639812001 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 130626645778 ≠ iter k 1175639812001 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1730: u = 224419 + 1730*262144 = 453733539, B = 261350518546, arrivals 119/176. -/
theorem cell17_arrivals :
    iter 119 261350518546 = 1 ∧ iter 176 2352154666913 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 261350518546 ↔ P 2352154666913 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 261350518546 ≠ iter k 2352154666913 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1730: u = 93347 + 1730*524288 = 907111587, B = 522496274194, arrivals 131/242. -/
theorem cell18_arrivals :
    iter 131 522496274194 = 1 ∧ iter 242 4702466467745 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 522496274194 ↔ P 4702466467745 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 522496274194 ≠ iter k 4702466467745 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1730: u = 409824419 + 1730*452984832 = 784073583779, B = 451626384256786, arrivals 201/255. -/
theorem cell28_arrivals :
    iter 201 451626384256786 = 1 ∧ iter 255 4064637458311073 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 451626384256786 ↔ P 4064637458311073 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 254, value 2. -/
theorem cell28_meet : iter 254 451626384256786 = iter 254 4064637458311073 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1730: [0, 3, 9, 10, 12, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1993042 ≠ iter k 17937377 ∧
    iter k 15950098 ≠ iter k 143550881 ∧
    iter k 1020784402 ≠ iter k 9187059617 ∧
    iter k 2040885010 ≠ iter k 18367965089 ∧
    iter k 8167386898 ≠ iter k 73506482081 ∧
    iter k 130626645778 ≠ iter k 1175639812001 ∧
    iter k 261350518546 ≠ iter k 2352154666913 ∧
    iter k 522496274194 ≠ iter k 4702466467745 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1730
