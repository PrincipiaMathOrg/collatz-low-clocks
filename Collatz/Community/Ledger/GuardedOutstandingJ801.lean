set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 801.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 801, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 801 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 801.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ801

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










/-- Cell 0 at j = 801: u = 0 + 801*2 = 1602, B = 922834, arrivals 104/131. -/
theorem cell0_arrivals :
    iter 104 922834 = 1 ∧ iter 131 8305505 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 922834 ↔ P 8305505 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 922834 ≠ iter k 8305505 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 801: u = 1 + 801*4 = 3205, B = 1846162, arrivals 151/108. -/
theorem cell1_arrivals :
    iter 151 1846162 = 1 ∧ iter 108 16615457 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1846162 ↔ P 16615457 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1846162 ≠ iter k 16615457 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 801: u = 7 + 801*8 = 6415, B = 3695122, arrivals 68/114. -/
theorem cell2_arrivals :
    iter 68 3695122 = 1 ∧ iter 114 33256097 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3695122 ↔ P 33256097 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 113, value 2. -/
theorem cell2_meet : iter 113 3695122 = iter 113 33256097 := by
  decide +kernel
/-- Cell 3 at j = 801: u = 11 + 801*16 = 12827, B = 7388434, arrivals 126/134. -/
theorem cell3_arrivals :
    iter 126 7388434 = 1 ∧ iter 134 66495905 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7388434 ↔ P 66495905 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 133, value 2. -/
theorem cell3_meet : iter 133 7388434 = iter 133 66495905 := by
  decide +kernel
/-- Cell 4 at j = 801: u = 19 + 801*32 = 25651, B = 14775058, arrivals 154/127. -/
theorem cell4_arrivals :
    iter 154 14775058 = 1 ∧ iter 127 132975521 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14775058 ↔ P 132975521 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 14775058 ≠ iter k 132975521 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 801: u = 3 + 801*64 = 51267, B = 29529874, arrivals 112/90. -/
theorem cell5_arrivals :
    iter 112 29529874 = 1 ∧ iter 90 265768865 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29529874 ↔ P 265768865 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 111, value 2. -/
theorem cell5_meet : iter 111 29529874 = iter 111 265768865 := by
  decide +kernel
/-- Cell 6 at j = 801: u = 99 + 801*128 = 102627, B = 59113234, arrivals 110/137. -/
theorem cell6_arrivals :
    iter 110 59113234 = 1 ∧ iter 137 532019105 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59113234 ↔ P 532019105 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 59113234 ≠ iter k 532019105 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 801: u = 35 + 801*256 = 205091, B = 118132498, arrivals 114/114. -/
theorem cell7_arrivals :
    iter 114 118132498 = 1 ∧ iter 114 1063192481 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118132498 ↔ P 1063192481 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 17739884. -/
theorem cell7_meet : iter 17 118132498 = iter 17 1063192481 := by
  decide +kernel
/-- Cell 8 at j = 801: u = 419 + 801*512 = 410531, B = 236465938, arrivals 139/139. -/
theorem cell8_arrivals :
    iter 139 236465938 = 1 ∧ iter 139 2128193441 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 236465938 ↔ P 2128193441 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 29961515. -/
theorem cell8_meet : iter 22 236465938 = iter 22 2128193441 := by
  decide +kernel
/-- Cell 9 at j = 801: u = 675 + 801*1024 = 820899, B = 472837906, arrivals 116/116. -/
theorem cell9_arrivals :
    iter 116 472837906 = 1 ∧ iter 116 4255541153 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 472837906 ↔ P 4255541153 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 98, value 1073. -/
theorem cell9_meet : iter 98 472837906 = iter 98 4255541153 := by
  decide +kernel
/-- Cell 10 at j = 801: u = 163 + 801*2048 = 1640611, B = 944992018, arrivals 160/201. -/
theorem cell10_arrivals :
    iter 160 944992018 = 1 ∧ iter 201 8504928161 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 944992018 ↔ P 8504928161 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 944992018 ≠ iter k 8504928161 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 801: u = 1187 + 801*4096 = 3282083, B = 1890479890, arrivals 180/134. -/
theorem cell11_arrivals :
    iter 180 1890479890 = 1 ∧ iter 134 17014319009 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1890479890 ↔ P 17014319009 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 179, value 2. -/
theorem cell11_meet : iter 179 1890479890 = iter 179 17014319009 := by
  decide +kernel
/-- Cell 12 at j = 801: u = 7331 + 801*8192 = 6569123, B = 3783814930, arrivals 119/119. -/
theorem cell12_arrivals :
    iter 119 3783814930 = 1 ∧ iter 119 34054334369 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3783814930 ↔ P 34054334369 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 94, value 1694. -/
theorem cell12_meet : iter 94 3783814930 = iter 94 34054334369 := by
  decide +kernel
/-- Cell 13 at j = 801: u = 3235 + 801*16384 = 13126819, B = 7561047826, arrivals 190/182. -/
theorem cell13_arrivals :
    iter 190 7561047826 = 1 ∧ iter 182 68049430433 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7561047826 ↔ P 68049430433 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 189, value 2. -/
theorem cell13_meet : iter 189 7561047826 = iter 189 68049430433 := by
  decide +kernel
/-- Cell 14 at j = 801: u = 11427 + 801*32768 = 26258595, B = 15124950802, arrivals 137/137. -/
theorem cell14_arrivals :
    iter 137 15124950802 = 1 ∧ iter 137 136124557217 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15124950802 ↔ P 136124557217 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 37, value 42635045. -/
theorem cell14_meet : iter 37 15124950802 = iter 37 136124557217 := by
  decide +kernel
/-- Cell 16 at j = 801: u = 27811 + 801*131072 = 105016483, B = 60489494290, arrivals 185/185. -/
theorem cell16_arrivals :
    iter 185 60489494290 = 1 ∧ iter 185 544405448609 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60489494290 ↔ P 544405448609 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 64, value 75017. -/
theorem cell16_meet : iter 64 60489494290 = iter 64 544405448609 := by
  decide +kernel
/-- Cell 17 at j = 801: u = 224419 + 801*262144 = 210201763, B = 121076215570, arrivals 140/159. -/
theorem cell17_arrivals :
    iter 140 121076215570 = 1 ∧ iter 159 1089685940129 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121076215570 ↔ P 1089685940129 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 121076215570 ≠ iter k 1089685940129 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 801: u = 93347 + 801*524288 = 420048035, B = 241947668242, arrivals 125/195. -/
theorem cell18_arrivals :
    iter 125 241947668242 = 1 ∧ iter 195 2177529014177 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 241947668242 ↔ P 2177529014177 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 194, value 2. -/
theorem cell18_meet : iter 194 241947668242 = iter 194 2177529014177 := by
  decide +kernel
/-- Cell 28 at j = 801: u = 409824419 + 801*452984832 = 363250674851, B = 209232388714258, arrivals 322/322. -/
theorem cell28_arrivals :
    iter 322 209232388714258 = 1 ∧ iter 322 1883091498428321 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 209232388714258 ↔ P 1883091498428321 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 85, value 197265314. -/
theorem cell28_meet : iter 85 209232388714258 = iter 85 1883091498428321 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 801: [0, 1, 4, 6, 10, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 922834 ≠ iter k 8305505 ∧
    iter k 1846162 ≠ iter k 16615457 ∧
    iter k 14775058 ≠ iter k 132975521 ∧
    iter k 59113234 ≠ iter k 532019105 ∧
    iter k 944992018 ≠ iter k 8504928161 ∧
    iter k 121076215570 ≠ iter k 1089685940129 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell6_never_meet k, cell10_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ801
