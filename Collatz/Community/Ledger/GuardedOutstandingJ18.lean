set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 18.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 18, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 18 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 18.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ18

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







/-- Cell 0 at j = 18: u = 0 + 18*2 = 36, B = 20818, arrivals 59/116. -/
theorem cell0_arrivals :
    iter 59 20818 = 1 ∧ iter 116 187361 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20818 ↔ P 187361 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 20818 ≠ iter k 187361 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 18: u = 1 + 18*4 = 73, B = 42130, arrivals 71/55. -/
theorem cell1_arrivals :
    iter 71 42130 = 1 ∧ iter 55 379169 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42130 ↔ P 379169 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 70, value 2. -/
theorem cell1_meet : iter 70 42130 = iter 70 379169 := by
  decide +kernel
/-- Cell 2 at j = 18: u = 7 + 18*8 = 151, B = 87058, arrivals 50/88. -/
theorem cell2_arrivals :
    iter 50 87058 = 1 ∧ iter 88 783521 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87058 ↔ P 783521 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 87, value 2. -/
theorem cell2_meet : iter 87 87058 = iter 87 783521 := by
  decide +kernel
/-- Cell 3 at j = 18: u = 11 + 18*16 = 299, B = 172306, arrivals 108/70. -/
theorem cell3_arrivals :
    iter 108 172306 = 1 ∧ iter 70 1550753 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 172306 ↔ P 1550753 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 107, value 2. -/
theorem cell3_meet : iter 107 172306 = iter 107 1550753 := by
  decide +kernel
/-- Cell 4 at j = 18: u = 19 + 18*32 = 595, B = 342802, arrivals 39/128. -/
theorem cell4_arrivals :
    iter 39 342802 = 1 ∧ iter 128 3085217 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 342802 ↔ P 3085217 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 342802 ≠ iter k 3085217 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 18: u = 3 + 18*64 = 1155, B = 665362, arrivals 83/83. -/
theorem cell5_arrivals :
    iter 83 665362 = 1 ∧ iter 83 5988257 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 665362 ↔ P 5988257 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 39, value 113942. -/
theorem cell5_meet : iter 39 665362 = iter 39 5988257 := by
  decide +kernel
/-- Cell 6 at j = 18: u = 99 + 18*128 = 2403, B = 1384210, arrivals 106/106. -/
theorem cell6_arrivals :
    iter 106 1384210 = 1 ∧ iter 106 12457889 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1384210 ↔ P 12457889 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 52, value 189848. -/
theorem cell6_meet : iter 52 1384210 = iter 52 12457889 := by
  decide +kernel
/-- Cell 7 at j = 18: u = 35 + 18*256 = 4643, B = 2674450, arrivals 104/96. -/
theorem cell7_arrivals :
    iter 104 2674450 = 1 ∧ iter 96 24070049 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2674450 ↔ P 24070049 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 103, value 2. -/
theorem cell7_meet : iter 103 2674450 = iter 103 24070049 := by
  decide +kernel
/-- Cell 8 at j = 18: u = 419 + 18*512 = 9635, B = 5549842, arrivals 94/94. -/
theorem cell8_arrivals :
    iter 94 5549842 = 1 ∧ iter 94 49948577 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5549842 ↔ P 49948577 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 937595. -/
theorem cell8_meet : iter 20 5549842 = iter 20 49948577 := by
  decide +kernel
/-- Cell 9 at j = 18: u = 675 + 18*1024 = 19107, B = 11005714, arrivals 133/114. -/
theorem cell9_arrivals :
    iter 133 11005714 = 1 ∧ iter 114 99051425 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11005714 ↔ P 99051425 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 11005714 ≠ iter k 99051425 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 18: u = 163 + 18*2048 = 37027, B = 21327634, arrivals 172/153. -/
theorem cell10_arrivals :
    iter 172 21327634 = 1 ∧ iter 153 191948705 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21327634 ↔ P 191948705 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 21327634 ≠ iter k 191948705 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 18: u = 1187 + 18*4096 = 74915, B = 43151122, arrivals 146/81. -/
theorem cell11_arrivals :
    iter 146 43151122 = 1 ∧ iter 81 388360097 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43151122 ↔ P 388360097 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 43151122 ≠ iter k 388360097 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 18: u = 7331 + 18*8192 = 154787, B = 89157394, arrivals 155/155. -/
theorem cell12_arrivals :
    iter 155 89157394 = 1 ∧ iter 155 802416545 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89157394 ↔ P 802416545 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 95, value 182. -/
theorem cell12_meet : iter 95 89157394 = iter 95 802416545 := by
  decide +kernel
/-- Cell 13 at j = 18: u = 3235 + 18*16384 = 298147, B = 171732754, arrivals 156/110. -/
theorem cell13_arrivals :
    iter 156 171732754 = 1 ∧ iter 110 1545594785 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 171732754 ↔ P 1545594785 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 155, value 2. -/
theorem cell13_meet : iter 155 171732754 = iter 155 1545594785 := by
  decide +kernel
/-- Cell 14 at j = 18: u = 11427 + 18*32768 = 601251, B = 346320658, arrivals 100/184. -/
theorem cell14_arrivals :
    iter 100 346320658 = 1 ∧ iter 184 3116885921 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 346320658 ↔ P 3116885921 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 183, value 2. -/
theorem cell14_meet : iter 183 346320658 = iter 183 3116885921 := by
  decide +kernel
/-- Cell 16 at j = 18: u = 27811 + 18*131072 = 2387107, B = 1374973714, arrivals 78/78. -/
theorem cell16_arrivals :
    iter 78 1374973714 = 1 ∧ iter 78 12374763425 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1374973714 ↔ P 12374763425 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 33, value 2296802. -/
theorem cell16_meet : iter 33 1374973714 = iter 33 12374763425 := by
  decide +kernel
/-- Cell 17 at j = 18: u = 224419 + 18*262144 = 4943011, B = 2847174418, arrivals 160/149. -/
theorem cell17_arrivals :
    iter 160 2847174418 = 1 ∧ iter 149 25624569761 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2847174418 ↔ P 25624569761 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 2847174418 ≠ iter k 25624569761 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 18: u = 93347 + 18*524288 = 9530531, B = 5489585938, arrivals 161/126. -/
theorem cell18_arrivals :
    iter 161 5489585938 = 1 ∧ iter 126 49406273441 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5489585938 ↔ P 49406273441 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 5489585938 ≠ iter k 49406273441 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 18: u = 409824419 + 18*452984832 = 8563551395, B = 4932605603602, arrivals 158/139. -/
theorem cell28_arrivals :
    iter 158 4932605603602 = 1 ∧ iter 139 44393450432417 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4932605603602 ↔ P 44393450432417 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 4932605603602 ≠ iter k 44393450432417 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 18: [0, 4, 9, 10, 11, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 20818 ≠ iter k 187361 ∧
    iter k 342802 ≠ iter k 3085217 ∧
    iter k 11005714 ≠ iter k 99051425 ∧
    iter k 21327634 ≠ iter k 191948705 ∧
    iter k 43151122 ≠ iter k 388360097 ∧
    iter k 2847174418 ≠ iter k 25624569761 ∧
    iter k 5489585938 ≠ iter k 49406273441 ∧
    iter k 4932605603602 ≠ iter k 44393450432417 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ18
