set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3611.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3611, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3611 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3611.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3611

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










/-- Cell 0 at j = 3611: u = 0 + 3611*2 = 7222, B = 4159954, arrivals 138/95. -/
theorem cell0_arrivals :
    iter 138 4159954 = 1 ∧ iter 95 37439585 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4159954 ↔ P 37439585 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4159954 ≠ iter k 37439585 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3611: u = 1 + 3611*4 = 14445, B = 8320402, arrivals 104/123. -/
theorem cell1_arrivals :
    iter 104 8320402 = 1 ∧ iter 123 74883617 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8320402 ↔ P 74883617 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8320402 ≠ iter k 74883617 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3611: u = 7 + 3611*8 = 28895, B = 16643602, arrivals 113/94. -/
theorem cell2_arrivals :
    iter 113 16643602 = 1 ∧ iter 94 149792417 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16643602 ↔ P 149792417 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16643602 ≠ iter k 149792417 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3611: u = 11 + 3611*16 = 57787, B = 33285394, arrivals 98/98. -/
theorem cell3_arrivals :
    iter 98 33285394 = 1 ∧ iter 98 299568545 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33285394 ↔ P 299568545 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 70, value 38090. -/
theorem cell3_meet : iter 70 33285394 = iter 70 299568545 := by
  decide +kernel
/-- Cell 4 at j = 3611: u = 19 + 3611*32 = 115571, B = 66568978, arrivals 126/164. -/
theorem cell4_arrivals :
    iter 126 66568978 = 1 ∧ iter 164 599120801 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66568978 ↔ P 599120801 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 163, value 2. -/
theorem cell4_meet : iter 163 66568978 = iter 163 599120801 := by
  decide +kernel
/-- Cell 5 at j = 3611: u = 3 + 3611*64 = 231107, B = 133117714, arrivals 127/97. -/
theorem cell5_arrivals :
    iter 127 133117714 = 1 ∧ iter 97 1198059425 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133117714 ↔ P 1198059425 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 126, value 2. -/
theorem cell5_meet : iter 126 133117714 = iter 126 1198059425 := by
  decide +kernel
/-- Cell 6 at j = 3611: u = 99 + 3611*128 = 462307, B = 266288914, arrivals 228/101. -/
theorem cell6_arrivals :
    iter 228 266288914 = 1 ∧ iter 101 2396600225 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 266288914 ↔ P 2396600225 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 266288914 ≠ iter k 2396600225 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3611: u = 35 + 3611*256 = 924451, B = 532483858, arrivals 167/167. -/
theorem cell7_arrivals :
    iter 167 532483858 = 1 ∧ iter 167 4792354721 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 532483858 ↔ P 4792354721 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 23, value 910825904. -/
theorem cell7_meet : iter 23 532483858 = iter 23 4792354721 := by
  decide +kernel
/-- Cell 8 at j = 3611: u = 419 + 3611*512 = 1849251, B = 1065168658, arrivals 203/230. -/
theorem cell8_arrivals :
    iter 203 1065168658 = 1 ∧ iter 230 9586517921 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1065168658 ↔ P 9586517921 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1065168658 ≠ iter k 9586517921 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3611: u = 675 + 3611*1024 = 3698339, B = 2130243346, arrivals 104/169. -/
theorem cell9_arrivals :
    iter 104 2130243346 = 1 ∧ iter 169 19172190113 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2130243346 ↔ P 19172190113 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2130243346 ≠ iter k 19172190113 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3611: u = 163 + 3611*2048 = 7395491, B = 4259802898, arrivals 102/132. -/
theorem cell10_arrivals :
    iter 102 4259802898 = 1 ∧ iter 132 38338226081 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4259802898 ↔ P 38338226081 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 131, value 2. -/
theorem cell10_meet : iter 131 4259802898 = iter 131 38338226081 := by
  decide +kernel
/-- Cell 11 at j = 3611: u = 1187 + 3611*4096 = 14791843, B = 8520101650, arrivals 206/206. -/
theorem cell11_arrivals :
    iter 206 8520101650 = 1 ∧ iter 206 76680914849 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8520101650 ↔ P 76680914849 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 41, value 1094271464. -/
theorem cell11_meet : iter 41 8520101650 = iter 41 76680914849 := by
  decide +kernel
/-- Cell 12 at j = 3611: u = 7331 + 3611*8192 = 29588643, B = 17043058450, arrivals 207/291. -/
theorem cell12_arrivals :
    iter 207 17043058450 = 1 ∧ iter 291 153387526049 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17043058450 ↔ P 153387526049 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 290, value 2. -/
theorem cell12_meet : iter 290 17043058450 = iter 290 153387526049 := by
  decide +kernel
/-- Cell 13 at j = 3611: u = 3235 + 3611*16384 = 59165859, B = 34079534866, arrivals 151/143. -/
theorem cell13_arrivals :
    iter 151 34079534866 = 1 ∧ iter 143 306715813793 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34079534866 ↔ P 306715813793 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 150, value 2. -/
theorem cell13_meet : iter 150 34079534866 = iter 150 306715813793 := by
  decide +kernel
/-- Cell 14 at j = 3611: u = 11427 + 3611*32768 = 118336675, B = 68161924882, arrivals 136/144. -/
theorem cell14_arrivals :
    iter 136 68161924882 = 1 ∧ iter 144 613457323937 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68161924882 ↔ P 613457323937 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 143, value 2. -/
theorem cell14_meet : iter 143 68161924882 = iter 143 613457323937 := by
  decide +kernel
/-- Cell 16 at j = 3611: u = 27811 + 3611*131072 = 473328803, B = 272637390610, arrivals 122/122. -/
theorem cell16_arrivals :
    iter 122 272637390610 = 1 ∧ iter 122 2453736515489 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 272637390610 ↔ P 2453736515489 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 539759873. -/
theorem cell16_meet : iter 28 272637390610 = iter 28 2453736515489 := by
  decide +kernel
/-- Cell 17 at j = 3611: u = 224419 + 3611*262144 = 946826403, B = 545372008210, arrivals 239/239. -/
theorem cell17_arrivals :
    iter 239 545372008210 = 1 ∧ iter 239 4908348073889 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 545372008210 ↔ P 4908348073889 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 45, value 162139709. -/
theorem cell17_meet : iter 45 545372008210 = iter 45 4908348073889 := by
  decide +kernel
/-- Cell 18 at j = 3611: u = 93347 + 3611*524288 = 1893297315, B = 1090539253522, arrivals 140/159. -/
theorem cell18_arrivals :
    iter 140 1090539253522 = 1 ∧ iter 159 9814853281697 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1090539253522 ↔ P 9814853281697 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1090539253522 ≠ iter k 9814853281697 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3611: u = 409824419 + 3611*452984832 = 1636138052771, B = 942415518396178, arrivals 245/302. -/
theorem cell28_arrivals :
    iter 245 942415518396178 = 1 ∧ iter 302 8481739665565601 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 942415518396178 ↔ P 8481739665565601 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 942415518396178 ≠ iter k 8481739665565601 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 3611: [0, 1, 2, 6, 8, 9, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4159954 ≠ iter k 37439585 ∧
    iter k 8320402 ≠ iter k 74883617 ∧
    iter k 16643602 ≠ iter k 149792417 ∧
    iter k 266288914 ≠ iter k 2396600225 ∧
    iter k 1065168658 ≠ iter k 9586517921 ∧
    iter k 2130243346 ≠ iter k 19172190113 ∧
    iter k 1090539253522 ≠ iter k 9814853281697 ∧
    iter k 942415518396178 ≠ iter k 8481739665565601 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3611
