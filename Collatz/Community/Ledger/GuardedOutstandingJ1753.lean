set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1753.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1753, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1753 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1753.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1753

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










/-- Cell 0 at j = 1753: u = 0 + 1753*2 = 3506, B = 2019538, arrivals 102/91. -/
theorem cell0_arrivals :
    iter 102 2019538 = 1 ∧ iter 91 18175841 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2019538 ↔ P 18175841 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2019538 ≠ iter k 18175841 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1753: u = 1 + 1753*4 = 7013, B = 4039570, arrivals 84/84. -/
theorem cell1_arrivals :
    iter 84 4039570 = 1 ∧ iter 84 36356129 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4039570 ↔ P 36356129 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 33, value 60731. -/
theorem cell1_meet : iter 33 4039570 = iter 33 36356129 := by
  decide +kernel
/-- Cell 2 at j = 1753: u = 7 + 1753*8 = 14031, B = 8081938, arrivals 123/188. -/
theorem cell2_arrivals :
    iter 123 8081938 = 1 ∧ iter 188 72737441 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8081938 ↔ P 72737441 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8081938 ≠ iter k 72737441 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1753: u = 11 + 1753*16 = 28059, B = 16162066, arrivals 151/94. -/
theorem cell3_arrivals :
    iter 151 16162066 = 1 ∧ iter 94 145458593 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16162066 ↔ P 145458593 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 16162066 ≠ iter k 145458593 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1753: u = 19 + 1753*32 = 56115, B = 32322322, arrivals 98/98. -/
theorem cell4_arrivals :
    iter 98 32322322 = 1 ∧ iter 98 290900897 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32322322 ↔ P 290900897 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 59, value 311699. -/
theorem cell4_meet : iter 59 32322322 = iter 59 290900897 := by
  decide +kernel
/-- Cell 5 at j = 1753: u = 3 + 1753*64 = 112195, B = 64624402, arrivals 134/153. -/
theorem cell5_arrivals :
    iter 134 64624402 = 1 ∧ iter 153 581619617 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64624402 ↔ P 581619617 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 64624402 ≠ iter k 581619617 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1753: u = 99 + 1753*128 = 224483, B = 129302290, arrivals 149/192. -/
theorem cell6_arrivals :
    iter 149 129302290 = 1 ∧ iter 192 1163720609 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129302290 ↔ P 1163720609 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 129302290 ≠ iter k 1163720609 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1753: u = 35 + 1753*256 = 448803, B = 258510610, arrivals 174/174. -/
theorem cell7_arrivals :
    iter 174 258510610 = 1 ∧ iter 174 2326595489 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 258510610 ↔ P 2326595489 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 38820377. -/
theorem cell7_meet : iter 17 258510610 = iter 17 2326595489 := by
  decide +kernel
/-- Cell 8 at j = 1753: u = 419 + 1753*512 = 897955, B = 517222162, arrivals 99/156. -/
theorem cell8_arrivals :
    iter 99 517222162 = 1 ∧ iter 156 4654999457 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 517222162 ↔ P 4654999457 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 517222162 ≠ iter k 4654999457 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1753: u = 675 + 1753*1024 = 1795747, B = 1034350354, arrivals 130/195. -/
theorem cell9_arrivals :
    iter 130 1034350354 = 1 ∧ iter 195 9309153185 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1034350354 ↔ P 9309153185 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1034350354 ≠ iter k 9309153185 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1753: u = 163 + 1753*2048 = 3590307, B = 2068016914, arrivals 169/139. -/
theorem cell10_arrivals :
    iter 169 2068016914 = 1 ∧ iter 139 18612152225 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2068016914 ↔ P 18612152225 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 168, value 2. -/
theorem cell10_meet : iter 168 2068016914 = iter 168 18612152225 := by
  decide +kernel
/-- Cell 11 at j = 1753: u = 1187 + 1753*4096 = 7181475, B = 4136529682, arrivals 140/140. -/
theorem cell11_arrivals :
    iter 140 4136529682 = 1 ∧ iter 140 37228767137 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4136529682 ↔ P 37228767137 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 28, value 221113415. -/
theorem cell11_meet : iter 28 4136529682 = iter 28 37228767137 := by
  decide +kernel
/-- Cell 12 at j = 1753: u = 7331 + 1753*8192 = 14367907, B = 8275914514, arrivals 106/106. -/
theorem cell12_arrivals :
    iter 106 8275914514 = 1 ∧ iter 106 74483230625 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8275914514 ↔ P 74483230625 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 50, value 2075996. -/
theorem cell12_meet : iter 50 8275914514 = iter 50 74483230625 := by
  decide +kernel
/-- Cell 13 at j = 1753: u = 3235 + 1753*16384 = 28724387, B = 16545246994, arrivals 142/142. -/
theorem cell13_arrivals :
    iter 142 16545246994 = 1 ∧ iter 142 148907222945 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16545246994 ↔ P 148907222945 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 63, value 123113. -/
theorem cell13_meet : iter 63 16545246994 = iter 63 148907222945 := by
  decide +kernel
/-- Cell 14 at j = 1753: u = 11427 + 1753*32768 = 57453731, B = 33093349138, arrivals 219/189. -/
theorem cell14_arrivals :
    iter 219 33093349138 = 1 ∧ iter 189 297840142241 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33093349138 ↔ P 297840142241 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 218, value 2. -/
theorem cell14_meet : iter 218 33093349138 = iter 218 297840142241 := by
  decide +kernel
/-- Cell 16 at j = 1753: u = 27811 + 1753*131072 = 229797027, B = 132363087634, arrivals 110/267. -/
theorem cell16_arrivals :
    iter 110 132363087634 = 1 ∧ iter 267 1191267788705 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132363087634 ↔ P 1191267788705 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 132363087634 ≠ iter k 1191267788705 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1753: u = 224419 + 1753*262144 = 459762851, B = 264823402258, arrivals 192/241. -/
theorem cell17_arrivals :
    iter 192 264823402258 = 1 ∧ iter 241 2383410620321 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 264823402258 ↔ P 2383410620321 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 264823402258 ≠ iter k 2383410620321 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1753: u = 93347 + 1753*524288 = 919170211, B = 529442041618, arrivals 223/177. -/
theorem cell18_arrivals :
    iter 223 529442041618 = 1 ∧ iter 177 4764978374561 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 529442041618 ↔ P 4764978374561 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 222, value 2. -/
theorem cell18_meet : iter 222 529442041618 = iter 222 4764978374561 := by
  decide +kernel
/-- Cell 28 at j = 1753: u = 409824419 + 1753*452984832 = 794492234915, B = 457627527311122, arrivals 209/209. -/
theorem cell28_arrivals :
    iter 209 457627527311122 = 1 ∧ iter 209 4118647745800097 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 457627527311122 ↔ P 4118647745800097 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 36, value 95554494038. -/
theorem cell28_meet : iter 36 457627527311122 = iter 36 4118647745800097 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 1753: [0, 2, 3, 5, 6, 8, 9, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2019538 ≠ iter k 18175841 ∧
    iter k 8081938 ≠ iter k 72737441 ∧
    iter k 16162066 ≠ iter k 145458593 ∧
    iter k 64624402 ≠ iter k 581619617 ∧
    iter k 129302290 ≠ iter k 1163720609 ∧
    iter k 517222162 ≠ iter k 4654999457 ∧
    iter k 1034350354 ≠ iter k 9309153185 ∧
    iter k 132363087634 ≠ iter k 1191267788705 ∧
    iter k 264823402258 ≠ iter k 2383410620321 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1753
