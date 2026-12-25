set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1623.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1623, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1623 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1623.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1623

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










/-- Cell 0 at j = 1623: u = 0 + 1623*2 = 3246, B = 1869778, arrivals 197/113. -/
theorem cell0_arrivals :
    iter 197 1869778 = 1 ∧ iter 113 16828001 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1869778 ↔ P 16828001 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 196, value 2. -/
theorem cell0_meet : iter 196 1869778 = iter 196 16828001 := by
  decide +kernel
/-- Cell 1 at j = 1623: u = 1 + 1623*4 = 6493, B = 3740050, arrivals 90/122. -/
theorem cell1_arrivals :
    iter 90 3740050 = 1 ∧ iter 122 33660449 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3740050 ↔ P 33660449 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 121, value 2. -/
theorem cell1_meet : iter 121 3740050 = iter 121 33660449 := by
  decide +kernel
/-- Cell 2 at j = 1623: u = 7 + 1623*8 = 12991, B = 7482898, arrivals 91/134. -/
theorem cell2_arrivals :
    iter 91 7482898 = 1 ∧ iter 134 67346081 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7482898 ↔ P 67346081 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7482898 ≠ iter k 67346081 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1623: u = 11 + 1623*16 = 25979, B = 14963986, arrivals 135/135. -/
theorem cell3_arrivals :
    iter 135 14963986 = 1 ∧ iter 135 134675873 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14963986 ↔ P 134675873 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 46, value 2225. -/
theorem cell3_meet : iter 46 14963986 = iter 46 134675873 := by
  decide +kernel
/-- Cell 4 at j = 1623: u = 19 + 1623*32 = 51955, B = 29926162, arrivals 136/155. -/
theorem cell4_arrivals :
    iter 136 29926162 = 1 ∧ iter 155 269335457 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29926162 ↔ P 269335457 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 29926162 ≠ iter k 269335457 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1623: u = 3 + 1623*64 = 103875, B = 59832082, arrivals 110/164. -/
theorem cell5_arrivals :
    iter 110 59832082 = 1 ∧ iter 164 538488737 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59832082 ↔ P 538488737 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 163, value 2. -/
theorem cell5_meet : iter 163 59832082 = iter 163 538488737 := by
  decide +kernel
/-- Cell 6 at j = 1623: u = 99 + 1623*128 = 207843, B = 119717650, arrivals 184/73. -/
theorem cell6_arrivals :
    iter 184 119717650 = 1 ∧ iter 73 1077458849 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119717650 ↔ P 1077458849 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 119717650 ≠ iter k 1077458849 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1623: u = 35 + 1623*256 = 415523, B = 239341330, arrivals 128/158. -/
theorem cell7_arrivals :
    iter 128 239341330 = 1 ∧ iter 158 2154071969 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 239341330 ↔ P 2154071969 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 157, value 2. -/
theorem cell7_meet : iter 157 239341330 = iter 157 2154071969 := by
  decide +kernel
/-- Cell 8 at j = 1623: u = 419 + 1623*512 = 831395, B = 478883602, arrivals 159/159. -/
theorem cell8_arrivals :
    iter 159 478883602 = 1 ∧ iter 159 4309952417 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 478883602 ↔ P 4309952417 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 38, value 2024858. -/
theorem cell8_meet : iter 38 478883602 = iter 38 4309952417 := by
  decide +kernel
/-- Cell 9 at j = 1623: u = 675 + 1623*1024 = 1662627, B = 957673234, arrivals 141/141. -/
theorem cell9_arrivals :
    iter 141 957673234 = 1 ∧ iter 141 8619059105 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 957673234 ↔ P 8619059105 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 27, value 11375849. -/
theorem cell9_meet : iter 27 957673234 = iter 27 8619059105 := by
  decide +kernel
/-- Cell 10 at j = 1623: u = 163 + 1623*2048 = 3324067, B = 1914662674, arrivals 131/180. -/
theorem cell10_arrivals :
    iter 131 1914662674 = 1 ∧ iter 180 17231964065 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1914662674 ↔ P 17231964065 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1914662674 ≠ iter k 17231964065 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1623: u = 1187 + 1623*4096 = 6648995, B = 3829821202, arrivals 105/105. -/
theorem cell11_arrivals :
    iter 105 3829821202 = 1 ∧ iter 105 34468390817 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3829821202 ↔ P 34468390817 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 53, value 9727112. -/
theorem cell11_meet : iter 53 3829821202 = iter 53 34468390817 := by
  decide +kernel
/-- Cell 12 at j = 1623: u = 7331 + 1623*8192 = 13302947, B = 7662497554, arrivals 182/174. -/
theorem cell12_arrivals :
    iter 182 7662497554 = 1 ∧ iter 174 68962477985 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7662497554 ↔ P 68962477985 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 181, value 2. -/
theorem cell12_meet : iter 181 7662497554 = iter 181 68962477985 := by
  decide +kernel
/-- Cell 13 at j = 1623: u = 3235 + 1623*16384 = 26594467, B = 15318413074, arrivals 107/126. -/
theorem cell13_arrivals :
    iter 107 15318413074 = 1 ∧ iter 126 137865717665 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15318413074 ↔ P 137865717665 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 15318413074 ≠ iter k 137865717665 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1623: u = 11427 + 1623*32768 = 53193891, B = 30639681298, arrivals 135/135. -/
theorem cell14_arrivals :
    iter 135 30639681298 = 1 ∧ iter 135 275757131681 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30639681298 ↔ P 275757131681 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 73, value 162308. -/
theorem cell14_meet : iter 73 30639681298 = iter 73 275757131681 := by
  decide +kernel
/-- Cell 16 at j = 1623: u = 27811 + 1623*131072 = 212757667, B = 122548416274, arrivals 156/148. -/
theorem cell16_arrivals :
    iter 156 122548416274 = 1 ∧ iter 148 1102935746465 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122548416274 ↔ P 1102935746465 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 155, value 2. -/
theorem cell16_meet : iter 155 122548416274 = iter 155 1102935746465 := by
  decide +kernel
/-- Cell 17 at j = 1623: u = 224419 + 1623*262144 = 425684131, B = 245194059538, arrivals 138/190. -/
theorem cell17_arrivals :
    iter 138 245194059538 = 1 ∧ iter 190 2206746535841 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 245194059538 ↔ P 2206746535841 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 189, value 2. -/
theorem cell17_meet : iter 189 245194059538 = iter 189 2206746535841 := by
  decide +kernel
/-- Cell 18 at j = 1623: u = 93347 + 1623*524288 = 851012771, B = 490183356178, arrivals 123/188. -/
theorem cell18_arrivals :
    iter 123 490183356178 = 1 ∧ iter 188 4411650205601 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 490183356178 ↔ P 4411650205601 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 490183356178 ≠ iter k 4411650205601 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1623: u = 409824419 + 1623*452984832 = 735604206755, B = 423708023090962, arrivals 185/182. -/
theorem cell28_arrivals :
    iter 185 423708023090962 = 1 ∧ iter 182 3813372207818657 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 423708023090962 ↔ P 3813372207818657 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 423708023090962 ≠ iter k 3813372207818657 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 1623: [2, 4, 6, 10, 13, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7482898 ≠ iter k 67346081 ∧
    iter k 29926162 ≠ iter k 269335457 ∧
    iter k 119717650 ≠ iter k 1077458849 ∧
    iter k 1914662674 ≠ iter k 17231964065 ∧
    iter k 15318413074 ≠ iter k 137865717665 ∧
    iter k 490183356178 ≠ iter k 4411650205601 ∧
    iter k 423708023090962 ≠ iter k 3813372207818657 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell10_never_meet k, cell13_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1623
