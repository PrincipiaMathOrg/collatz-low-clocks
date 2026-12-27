set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2105.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2105, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2105 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2105.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2105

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










/-- Cell 0 at j = 2105: u = 0 + 2105*2 = 4210, B = 2425042, arrivals 153/134. -/
theorem cell0_arrivals :
    iter 153 2425042 = 1 ∧ iter 134 21825377 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2425042 ↔ P 21825377 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2425042 ≠ iter k 21825377 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2105: u = 1 + 2105*4 = 8421, B = 4850578, arrivals 154/81. -/
theorem cell1_arrivals :
    iter 154 4850578 = 1 ∧ iter 81 43655201 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4850578 ↔ P 43655201 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4850578 ≠ iter k 43655201 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2105: u = 7 + 2105*8 = 16847, B = 9703954, arrivals 136/201. -/
theorem cell2_arrivals :
    iter 136 9703954 = 1 ∧ iter 201 87335585 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9703954 ↔ P 87335585 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9703954 ≠ iter k 87335585 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2105: u = 11 + 2105*16 = 33691, B = 19406098, arrivals 110/137. -/
theorem cell3_arrivals :
    iter 110 19406098 = 1 ∧ iter 137 174654881 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19406098 ↔ P 174654881 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 19406098 ≠ iter k 174654881 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2105: u = 19 + 2105*32 = 67379, B = 38810386, arrivals 157/119. -/
theorem cell4_arrivals :
    iter 157 38810386 = 1 ∧ iter 119 349293473 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38810386 ↔ P 349293473 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 156, value 2. -/
theorem cell4_meet : iter 156 38810386 = iter 156 349293473 := by
  decide +kernel
/-- Cell 5 at j = 2105: u = 3 + 2105*64 = 134723, B = 77600530, arrivals 120/134. -/
theorem cell5_arrivals :
    iter 120 77600530 = 1 ∧ iter 134 698404769 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77600530 ↔ P 698404769 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 133, value 2. -/
theorem cell5_meet : iter 133 77600530 = iter 133 698404769 := by
  decide +kernel
/-- Cell 6 at j = 2105: u = 99 + 2105*128 = 269539, B = 155254546, arrivals 83/83. -/
theorem cell6_arrivals :
    iter 83 155254546 = 1 ∧ iter 83 1397290913 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 155254546 ↔ P 1397290913 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 19, value 17485859. -/
theorem cell6_meet : iter 19 155254546 = iter 19 1397290913 := by
  decide +kernel
/-- Cell 7 at j = 2105: u = 35 + 2105*256 = 538915, B = 310415122, arrivals 122/122. -/
theorem cell7_arrivals :
    iter 122 310415122 = 1 ∧ iter 122 2793736097 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 310415122 ↔ P 2793736097 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 46614845. -/
theorem cell7_meet : iter 17 310415122 = iter 17 2793736097 := by
  decide +kernel
/-- Cell 8 at j = 2105: u = 419 + 2105*512 = 1078179, B = 621031186, arrivals 88/142. -/
theorem cell8_arrivals :
    iter 88 621031186 = 1 ∧ iter 142 5589280673 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 621031186 ↔ P 5589280673 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 141, value 2. -/
theorem cell8_meet : iter 141 621031186 = iter 141 5589280673 := by
  decide +kernel
/-- Cell 9 at j = 2105: u = 675 + 2105*1024 = 2156195, B = 1241968402, arrivals 208/208. -/
theorem cell9_arrivals :
    iter 208 1241968402 = 1 ∧ iter 208 11177715617 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1241968402 ↔ P 11177715617 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 68, value 23393. -/
theorem cell9_meet : iter 68 1241968402 = iter 68 11177715617 := by
  decide +kernel
/-- Cell 10 at j = 2105: u = 163 + 2105*2048 = 4311203, B = 2483253010, arrivals 87/125. -/
theorem cell10_arrivals :
    iter 87 2483253010 = 1 ∧ iter 125 22349277089 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2483253010 ↔ P 22349277089 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 124, value 2. -/
theorem cell10_meet : iter 124 2483253010 = iter 124 22349277089 := by
  decide +kernel
/-- Cell 11 at j = 2105: u = 1187 + 2105*4096 = 8623267, B = 4967001874, arrivals 126/126. -/
theorem cell11_arrivals :
    iter 126 4967001874 = 1 ∧ iter 126 44703016865 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4967001874 ↔ P 44703016865 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 32, value 16594085. -/
theorem cell11_meet : iter 32 4967001874 = iter 32 44703016865 := by
  decide +kernel
/-- Cell 12 at j = 2105: u = 7331 + 2105*8192 = 17251491, B = 9936858898, arrivals 203/141. -/
theorem cell12_arrivals :
    iter 203 9936858898 = 1 ∧ iter 141 89431730081 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9936858898 ↔ P 89431730081 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 202, value 2. -/
theorem cell12_meet : iter 202 9936858898 = iter 202 89431730081 := by
  decide +kernel
/-- Cell 13 at j = 2105: u = 3235 + 2105*16384 = 34491555, B = 19867135762, arrivals 93/204. -/
theorem cell13_arrivals :
    iter 93 19867135762 = 1 ∧ iter 204 178804221857 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19867135762 ↔ P 178804221857 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 19867135762 ≠ iter k 178804221857 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2105: u = 11427 + 2105*32768 = 68988067, B = 39737126674, arrivals 167/129. -/
theorem cell14_arrivals :
    iter 167 39737126674 = 1 ∧ iter 129 357634140065 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39737126674 ↔ P 357634140065 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 166, value 2. -/
theorem cell14_meet : iter 166 39737126674 = iter 166 357634140065 := by
  decide +kernel
/-- Cell 16 at j = 2105: u = 27811 + 2105*131072 = 275934371, B = 158938197778, arrivals 123/123. -/
theorem cell16_arrivals :
    iter 123 158938197778 = 1 ∧ iter 123 1430443780001 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 158938197778 ↔ P 1430443780001 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 32, value 176997035. -/
theorem cell16_meet : iter 32 158938197778 = iter 32 1430443780001 := by
  decide +kernel
/-- Cell 17 at j = 2105: u = 224419 + 2105*262144 = 552037539, B = 317973622546, arrivals 170/146. -/
theorem cell17_arrivals :
    iter 170 317973622546 = 1 ∧ iter 146 2861762602913 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 317973622546 ↔ P 2861762602913 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 169, value 2. -/
theorem cell17_meet : iter 169 317973622546 = iter 169 2861762602913 := by
  decide +kernel
/-- Cell 18 at j = 2105: u = 93347 + 2105*524288 = 1103719587, B = 635742482194, arrivals 171/217. -/
theorem cell18_arrivals :
    iter 171 635742482194 = 1 ∧ iter 217 5721682339745 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 635742482194 ↔ P 5721682339745 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 216, value 2. -/
theorem cell18_meet : iter 216 635742482194 = iter 216 5721682339745 := by
  decide +kernel
/-- Cell 28 at j = 2105: u = 409824419 + 2105*452984832 = 953942895779, B = 549471107968786, arrivals 222/214. -/
theorem cell28_arrivals :
    iter 222 549471107968786 = 1 ∧ iter 214 4945239971719073 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 549471107968786 ↔ P 4945239971719073 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 221, value 2. -/
theorem cell28_meet : iter 221 549471107968786 = iter 221 4945239971719073 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2105: [0, 1, 2, 3, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2425042 ≠ iter k 21825377 ∧
    iter k 4850578 ≠ iter k 43655201 ∧
    iter k 9703954 ≠ iter k 87335585 ∧
    iter k 19406098 ≠ iter k 174654881 ∧
    iter k 19867135762 ≠ iter k 178804221857 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ2105
