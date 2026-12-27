set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 917.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 917, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 917 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 917.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ917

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










/-- Cell 0 at j = 917: u = 0 + 917*2 = 1834, B = 1056466, arrivals 71/117. -/
theorem cell0_arrivals :
    iter 71 1056466 = 1 ∧ iter 117 9508193 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1056466 ↔ P 9508193 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 116, value 2. -/
theorem cell0_meet : iter 116 1056466 = iter 116 9508193 := by
  decide +kernel
/-- Cell 1 at j = 917: u = 1 + 917*4 = 3669, B = 2113426, arrivals 118/110. -/
theorem cell1_arrivals :
    iter 118 2113426 = 1 ∧ iter 110 19020833 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2113426 ↔ P 19020833 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 117, value 2. -/
theorem cell1_meet : iter 117 2113426 = iter 117 19020833 := by
  decide +kernel
/-- Cell 2 at j = 917: u = 7 + 917*8 = 7343, B = 4229650, arrivals 119/241. -/
theorem cell2_arrivals :
    iter 119 4229650 = 1 ∧ iter 241 38066849 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4229650 ↔ P 38066849 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 240, value 2. -/
theorem cell2_meet : iter 240 4229650 = iter 240 38066849 := by
  decide +kernel
/-- Cell 3 at j = 917: u = 11 + 917*16 = 14683, B = 8457490, arrivals 74/74. -/
theorem cell3_arrivals :
    iter 74 8457490 = 1 ∧ iter 74 76117409 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8457490 ↔ P 76117409 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 49, value 1415. -/
theorem cell3_meet : iter 49 8457490 = iter 49 76117409 := by
  decide +kernel
/-- Cell 4 at j = 917: u = 19 + 917*32 = 29363, B = 16913170, arrivals 102/197. -/
theorem cell4_arrivals :
    iter 102 16913170 = 1 ∧ iter 197 152218529 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16913170 ↔ P 152218529 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 16913170 ≠ iter k 152218529 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 917: u = 3 + 917*64 = 58691, B = 33806098, arrivals 90/76. -/
theorem cell5_arrivals :
    iter 90 33806098 = 1 ∧ iter 76 304254881 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33806098 ↔ P 304254881 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 89, value 2. -/
theorem cell5_meet : iter 89 33806098 = iter 89 304254881 := by
  decide +kernel
/-- Cell 6 at j = 917: u = 99 + 917*128 = 117475, B = 67665682, arrivals 172/172. -/
theorem cell6_arrivals :
    iter 172 67665682 = 1 ∧ iter 172 608991137 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67665682 ↔ P 608991137 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 35, value 61799699. -/
theorem cell6_meet : iter 35 67665682 = iter 35 608991137 := by
  decide +kernel
/-- Cell 7 at j = 917: u = 35 + 917*256 = 234787, B = 135237394, arrivals 276/124. -/
theorem cell7_arrivals :
    iter 276 135237394 = 1 ∧ iter 124 1217136545 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135237394 ↔ P 1217136545 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 275, value 2. -/
theorem cell7_meet : iter 275 135237394 = iter 275 1217136545 := by
  decide +kernel
/-- Cell 8 at j = 917: u = 419 + 917*512 = 469923, B = 270675730, arrivals 201/201. -/
theorem cell8_arrivals :
    iter 201 270675730 = 1 ∧ iter 201 2436081569 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 270675730 ↔ P 2436081569 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 11432027. -/
theorem cell8_meet : iter 22 270675730 = iter 22 2436081569 := by
  decide +kernel
/-- Cell 9 at j = 917: u = 675 + 917*1024 = 939683, B = 541257490, arrivals 202/107. -/
theorem cell9_arrivals :
    iter 202 541257490 = 1 ∧ iter 107 4871317409 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 541257490 ↔ P 4871317409 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 541257490 ≠ iter k 4871317409 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 917: u = 163 + 917*2048 = 1878179, B = 1081831186, arrivals 165/127. -/
theorem cell10_arrivals :
    iter 165 1081831186 = 1 ∧ iter 127 9736480673 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1081831186 ↔ P 9736480673 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 164, value 2. -/
theorem cell10_meet : iter 164 1081831186 = iter 164 9736480673 := by
  decide +kernel
/-- Cell 11 at j = 917: u = 1187 + 917*4096 = 3757219, B = 2164158226, arrivals 269/120. -/
theorem cell11_arrivals :
    iter 269 2164158226 = 1 ∧ iter 120 19477424033 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2164158226 ↔ P 19477424033 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2164158226 ≠ iter k 19477424033 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 917: u = 7331 + 917*8192 = 7519395, B = 4331171602, arrivals 129/167. -/
theorem cell12_arrivals :
    iter 129 4331171602 = 1 ∧ iter 167 38980544417 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4331171602 ↔ P 38980544417 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 166, value 2. -/
theorem cell12_meet : iter 166 4331171602 = iter 166 38980544417 := by
  decide +kernel
/-- Cell 13 at j = 917: u = 3235 + 917*16384 = 15027363, B = 8655761170, arrivals 198/198. -/
theorem cell13_arrivals :
    iter 198 8655761170 = 1 ∧ iter 198 77901850529 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8655761170 ↔ P 77901850529 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 35, value 3614717. -/
theorem cell13_meet : iter 35 8655761170 = iter 35 77901850529 := by
  decide +kernel
/-- Cell 14 at j = 917: u = 11427 + 917*32768 = 30059683, B = 17314377490, arrivals 199/169. -/
theorem cell14_arrivals :
    iter 199 17314377490 = 1 ∧ iter 169 155829397409 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17314377490 ↔ P 155829397409 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 198, value 2. -/
theorem cell14_meet : iter 198 17314377490 = iter 198 155829397409 := by
  decide +kernel
/-- Cell 16 at j = 917: u = 27811 + 917*131072 = 120220835, B = 69247201042, arrivals 133/201. -/
theorem cell16_arrivals :
    iter 133 69247201042 = 1 ∧ iter 201 623224809377 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69247201042 ↔ P 623224809377 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 200, value 2. -/
theorem cell16_meet : iter 200 69247201042 = iter 200 623224809377 := by
  decide +kernel
/-- Cell 17 at j = 917: u = 224419 + 917*262144 = 240610467, B = 138591629074, arrivals 134/134. -/
theorem cell17_arrivals :
    iter 134 138591629074 = 1 ∧ iter 134 1247324661665 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138591629074 ↔ P 1247324661665 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 44, value 27468965. -/
theorem cell17_meet : iter 44 138591629074 = iter 44 1247324661665 := by
  decide +kernel
/-- Cell 18 at j = 917: u = 93347 + 917*524288 = 480865443, B = 276978495250, arrivals 127/203. -/
theorem cell18_arrivals :
    iter 127 276978495250 = 1 ∧ iter 203 2492806457249 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 276978495250 ↔ P 2492806457249 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 202, value 2. -/
theorem cell18_meet : iter 202 276978495250 = iter 202 2492806457249 := by
  decide +kernel
/-- Cell 28 at j = 917: u = 409824419 + 917*452984832 = 415796915363, B = 239499023249170, arrivals 262/235. -/
theorem cell28_arrivals :
    iter 262 239499023249170 = 1 ∧ iter 235 2155491209242529 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 239499023249170 ↔ P 2155491209242529 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 239499023249170 ≠ iter k 2155491209242529 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 4 opposite-parity cells at j = 917: [4, 9, 11, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 16913170 ≠ iter k 152218529 ∧
    iter k 541257490 ≠ iter k 4871317409 ∧
    iter k 2164158226 ≠ iter k 19477424033 ∧
    iter k 239499023249170 ≠ iter k 2155491209242529 :=
  ⟨cell4_never_meet k, cell9_never_meet k, cell11_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ917
