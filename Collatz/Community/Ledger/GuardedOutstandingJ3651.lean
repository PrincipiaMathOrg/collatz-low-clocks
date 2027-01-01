set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3651.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3651, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3651 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3651.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3651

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










/-- Cell 0 at j = 3651: u = 0 + 3651*2 = 7302, B = 4206034, arrivals 103/103. -/
theorem cell0_arrivals :
    iter 103 4206034 = 1 ∧ iter 103 37854305 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4206034 ↔ P 37854305 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 49, value 18992. -/
theorem cell0_meet : iter 49 4206034 = iter 49 37854305 := by
  decide +kernel
/-- Cell 1 at j = 3651: u = 1 + 3651*4 = 14605, B = 8412562, arrivals 104/188. -/
theorem cell1_arrivals :
    iter 104 8412562 = 1 ∧ iter 188 75713057 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8412562 ↔ P 75713057 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 187, value 2. -/
theorem cell1_meet : iter 187 8412562 = iter 187 75713057 := by
  decide +kernel
/-- Cell 2 at j = 3651: u = 7 + 3651*8 = 29215, B = 16827922, arrivals 151/170. -/
theorem cell2_arrivals :
    iter 151 16827922 = 1 ∧ iter 170 151451297 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16827922 ↔ P 151451297 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16827922 ≠ iter k 151451297 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3651: u = 11 + 3651*16 = 58427, B = 33654034, arrivals 122/122. -/
theorem cell3_arrivals :
    iter 122 33654034 = 1 ∧ iter 122 302886305 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33654034 ↔ P 302886305 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 99, value 344. -/
theorem cell3_meet : iter 99 33654034 = iter 99 302886305 := by
  decide +kernel
/-- Cell 4 at j = 3651: u = 19 + 3651*32 = 116851, B = 67306258, arrivals 153/123. -/
theorem cell4_arrivals :
    iter 153 67306258 = 1 ∧ iter 123 605756321 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67306258 ↔ P 605756321 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 152, value 2. -/
theorem cell4_meet : iter 152 67306258 = iter 152 605756321 := by
  decide +kernel
/-- Cell 5 at j = 3651: u = 3 + 3651*64 = 233667, B = 134592274, arrivals 108/192. -/
theorem cell5_arrivals :
    iter 108 134592274 = 1 ∧ iter 192 1211330465 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134592274 ↔ P 1211330465 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 191, value 2. -/
theorem cell5_meet : iter 191 134592274 = iter 191 1211330465 := by
  decide +kernel
/-- Cell 6 at j = 3651: u = 99 + 3651*128 = 467427, B = 269238034, arrivals 125/125. -/
theorem cell6_arrivals :
    iter 125 269238034 = 1 ∧ iter 125 2423142305 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 269238034 ↔ P 2423142305 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 46, value 1080605. -/
theorem cell6_meet : iter 46 269238034 = iter 46 2423142305 := by
  decide +kernel
/-- Cell 7 at j = 3651: u = 35 + 3651*256 = 934691, B = 538382098, arrivals 183/175. -/
theorem cell7_arrivals :
    iter 183 538382098 = 1 ∧ iter 175 4845438881 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 538382098 ↔ P 4845438881 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 182, value 2. -/
theorem cell7_meet : iter 182 538382098 = iter 182 4845438881 := by
  decide +kernel
/-- Cell 8 at j = 3651: u = 419 + 3651*512 = 1869731, B = 1076965138, arrivals 165/176. -/
theorem cell8_arrivals :
    iter 165 1076965138 = 1 ∧ iter 176 9692686241 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1076965138 ↔ P 9692686241 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1076965138 ≠ iter k 9692686241 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3651: u = 675 + 3651*1024 = 3739299, B = 2153836306, arrivals 166/177. -/
theorem cell9_arrivals :
    iter 166 2153836306 = 1 ∧ iter 177 19384526753 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2153836306 ↔ P 19384526753 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2153836306 ≠ iter k 19384526753 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3651: u = 163 + 3651*2048 = 7477411, B = 4306988818, arrivals 159/113. -/
theorem cell10_arrivals :
    iter 159 4306988818 = 1 ∧ iter 113 38762899361 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4306988818 ↔ P 38762899361 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 158, value 2. -/
theorem cell10_meet : iter 158 4306988818 = iter 158 38762899361 := by
  decide +kernel
/-- Cell 11 at j = 3651: u = 1187 + 3651*4096 = 14955683, B = 8614473490, arrivals 114/114. -/
theorem cell11_arrivals :
    iter 114 8614473490 = 1 ∧ iter 114 77530261409 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8614473490 ↔ P 77530261409 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 99, value 362. -/
theorem cell11_meet : iter 99 8614473490 = iter 99 77530261409 := by
  decide +kernel
/-- Cell 12 at j = 3651: u = 7331 + 3651*8192 = 29916323, B = 17231802130, arrivals 131/131. -/
theorem cell12_arrivals :
    iter 131 17231802130 = 1 ∧ iter 131 155086219169 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17231802130 ↔ P 155086219169 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 40, value 54645698. -/
theorem cell12_meet : iter 40 17231802130 = iter 40 155086219169 := by
  decide +kernel
/-- Cell 13 at j = 3651: u = 3235 + 3651*16384 = 59821219, B = 34457022226, arrivals 338/265. -/
theorem cell13_arrivals :
    iter 338 34457022226 = 1 ∧ iter 265 310113200033 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34457022226 ↔ P 310113200033 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 34457022226 ≠ iter k 310113200033 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3651: u = 11427 + 3651*32768 = 119647395, B = 68916899602, arrivals 133/247. -/
theorem cell14_arrivals :
    iter 133 68916899602 = 1 ∧ iter 247 620252096417 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68916899602 ↔ P 620252096417 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 246, value 2. -/
theorem cell14_meet : iter 246 68916899602 = iter 246 620252096417 := by
  decide +kernel
/-- Cell 16 at j = 3651: u = 27811 + 3651*131072 = 478571683, B = 275657289490, arrivals 135/135. -/
theorem cell16_arrivals :
    iter 135 275657289490 = 1 ∧ iter 135 2480915605409 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 275657289490 ↔ P 2480915605409 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 72, value 36056. -/
theorem cell16_meet : iter 72 275657289490 = iter 72 2480915605409 := by
  decide +kernel
/-- Cell 17 at j = 3651: u = 224419 + 3651*262144 = 957312163, B = 551411805970, arrivals 120/136. -/
theorem cell17_arrivals :
    iter 120 551411805970 = 1 ∧ iter 136 4962706253729 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 551411805970 ↔ P 4962706253729 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 135, value 2. -/
theorem cell17_meet : iter 135 551411805970 = iter 135 4962706253729 := by
  decide +kernel
/-- Cell 18 at j = 3651: u = 93347 + 3651*524288 = 1914268835, B = 1102618849042, arrivals 194/205. -/
theorem cell18_arrivals :
    iter 194 1102618849042 = 1 ∧ iter 205 9923569641377 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1102618849042 ↔ P 9923569641377 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1102618849042 ≠ iter k 9923569641377 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3651: u = 409824419 + 3651*452984832 = 1654257446051, B = 952852288925458, arrivals 248/218. -/
theorem cell28_arrivals :
    iter 248 952852288925458 = 1 ∧ iter 218 8575670600329121 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 952852288925458 ↔ P 8575670600329121 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 247, value 2. -/
theorem cell28_meet : iter 247 952852288925458 = iter 247 8575670600329121 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3651: [2, 8, 9, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 16827922 ≠ iter k 151451297 ∧
    iter k 1076965138 ≠ iter k 9692686241 ∧
    iter k 2153836306 ≠ iter k 19384526753 ∧
    iter k 34457022226 ≠ iter k 310113200033 ∧
    iter k 1102618849042 ≠ iter k 9923569641377 :=
  ⟨cell2_never_meet k, cell8_never_meet k, cell9_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3651
