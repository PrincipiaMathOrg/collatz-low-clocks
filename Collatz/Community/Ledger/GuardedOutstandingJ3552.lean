set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3552.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3552, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3552 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3552.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3552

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










/-- Cell 0 at j = 3552: u = 0 + 3552*2 = 7104, B = 4091986, arrivals 130/125. -/
theorem cell0_arrivals :
    iter 130 4091986 = 1 ∧ iter 125 36827873 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4091986 ↔ P 36827873 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4091986 ≠ iter k 36827873 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3552: u = 1 + 3552*4 = 14209, B = 8184466, arrivals 131/112. -/
theorem cell1_arrivals :
    iter 131 8184466 = 1 ∧ iter 112 73660193 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8184466 ↔ P 73660193 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8184466 ≠ iter k 73660193 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3552: u = 7 + 3552*8 = 28423, B = 16371730, arrivals 113/113. -/
theorem cell2_arrivals :
    iter 113 16371730 = 1 ∧ iter 113 147345569 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16371730 ↔ P 147345569 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 86, value 209. -/
theorem cell2_meet : iter 86 16371730 = iter 86 147345569 := by
  decide +kernel
/-- Cell 3 at j = 3552: u = 11 + 3552*16 = 56843, B = 32741650, arrivals 79/79. -/
theorem cell3_arrivals :
    iter 79 32741650 = 1 ∧ iter 79 294674849 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32741650 ↔ P 294674849 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 39, value 69221. -/
theorem cell3_meet : iter 39 32741650 = iter 39 294674849 := by
  decide +kernel
/-- Cell 4 at j = 3552: u = 19 + 3552*32 = 113683, B = 65481490, arrivals 134/129. -/
theorem cell4_arrivals :
    iter 134 65481490 = 1 ∧ iter 129 589333409 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65481490 ↔ P 589333409 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 65481490 ≠ iter k 589333409 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3552: u = 3 + 3552*64 = 227331, B = 130942738, arrivals 81/154. -/
theorem cell5_arrivals :
    iter 81 130942738 = 1 ∧ iter 154 1178484641 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130942738 ↔ P 1178484641 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 130942738 ≠ iter k 1178484641 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3552: u = 99 + 3552*128 = 454755, B = 261938962, arrivals 131/174. -/
theorem cell6_arrivals :
    iter 131 261938962 = 1 ∧ iter 174 2357450657 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 261938962 ↔ P 2357450657 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 261938962 ≠ iter k 2357450657 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3552: u = 35 + 3552*256 = 909347, B = 523783954, arrivals 80/80. -/
theorem cell7_arrivals :
    iter 80 523783954 = 1 ∧ iter 80 4714055585 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 523783954 ↔ P 4714055585 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 52437539. -/
theorem cell7_meet : iter 16 523783954 = iter 16 4714055585 := by
  decide +kernel
/-- Cell 8 at j = 3552: u = 419 + 3552*512 = 1819043, B = 1047768850, arrivals 133/133. -/
theorem cell8_arrivals :
    iter 133 1047768850 = 1 ∧ iter 133 9429919649 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1047768850 ↔ P 9429919649 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 78671396. -/
theorem cell8_meet : iter 18 1047768850 = iter 18 9429919649 := by
  decide +kernel
/-- Cell 9 at j = 3552: u = 675 + 3552*1024 = 3637923, B = 2095443730, arrivals 85/120. -/
theorem cell9_arrivals :
    iter 85 2095443730 = 1 ∧ iter 120 18858993569 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2095443730 ↔ P 18858993569 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2095443730 ≠ iter k 18858993569 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3552: u = 163 + 3552*2048 = 7274659, B = 4190203666, arrivals 159/113. -/
theorem cell10_arrivals :
    iter 159 4190203666 = 1 ∧ iter 113 37711832993 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4190203666 ↔ P 37711832993 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 158, value 2. -/
theorem cell10_meet : iter 158 4190203666 = iter 158 37711832993 := by
  decide +kernel
/-- Cell 11 at j = 3552: u = 1187 + 3552*4096 = 14550179, B = 8380903186, arrivals 160/160. -/
theorem cell11_arrivals :
    iter 160 8380903186 = 1 ∧ iter 160 75428128673 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8380903186 ↔ P 75428128673 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 46, value 1245827. -/
theorem cell11_meet : iter 46 8380903186 = iter 46 75428128673 := by
  decide +kernel
/-- Cell 12 at j = 3552: u = 7331 + 3552*8192 = 29105315, B = 16764661522, arrivals 123/137. -/
theorem cell12_arrivals :
    iter 123 16764661522 = 1 ∧ iter 137 150881953697 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16764661522 ↔ P 150881953697 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 136, value 2. -/
theorem cell12_meet : iter 136 16764661522 = iter 136 150881953697 := by
  decide +kernel
/-- Cell 13 at j = 3552: u = 3235 + 3552*16384 = 58199203, B = 33522741010, arrivals 162/154. -/
theorem cell13_arrivals :
    iter 162 33522741010 = 1 ∧ iter 154 301704669089 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33522741010 ↔ P 301704669089 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 161, value 2. -/
theorem cell13_meet : iter 161 33522741010 = iter 161 301704669089 := by
  decide +kernel
/-- Cell 14 at j = 3552: u = 11427 + 3552*32768 = 116403363, B = 67048337170, arrivals 201/201. -/
theorem cell14_arrivals :
    iter 201 67048337170 = 1 ∧ iter 201 603435034529 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67048337170 ↔ P 603435034529 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 80, value 2022833. -/
theorem cell14_meet : iter 80 67048337170 = iter 80 603435034529 := by
  decide +kernel
/-- Cell 16 at j = 3552: u = 27811 + 3552*131072 = 465595555, B = 268183039762, arrivals 173/141. -/
theorem cell16_arrivals :
    iter 173 268183039762 = 1 ∧ iter 141 2413647357857 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 268183039762 ↔ P 2413647357857 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 172, value 2. -/
theorem cell16_meet : iter 172 268183039762 = iter 172 2413647357857 := by
  decide +kernel
/-- Cell 17 at j = 3552: u = 224419 + 3552*262144 = 931359907, B = 536463306514, arrivals 128/142. -/
theorem cell17_arrivals :
    iter 128 536463306514 = 1 ∧ iter 142 4828169758625 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 536463306514 ↔ P 4828169758625 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 141, value 2. -/
theorem cell17_meet : iter 141 536463306514 = iter 141 4828169758625 := by
  decide +kernel
/-- Cell 18 at j = 3552: u = 93347 + 3552*524288 = 1862364323, B = 1072721850130, arrivals 94/94. -/
theorem cell18_arrivals :
    iter 94 1072721850130 = 1 ∧ iter 94 9654496651169 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1072721850130 ↔ P 9654496651169 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 39, value 251987285. -/
theorem cell18_meet : iter 39 1072721850130 = iter 39 9654496651169 := by
  decide +kernel
/-- Cell 28 at j = 3552: u = 409824419 + 3552*452984832 = 1609411947683, B = 927021281865490, arrivals 164/321. -/
theorem cell28_arrivals :
    iter 164 927021281865490 = 1 ∧ iter 321 8343191536789409 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 927021281865490 ↔ P 8343191536789409 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 927021281865490 ≠ iter k 8343191536789409 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 3552: [0, 1, 4, 5, 6, 9, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4091986 ≠ iter k 36827873 ∧
    iter k 8184466 ≠ iter k 73660193 ∧
    iter k 65481490 ≠ iter k 589333409 ∧
    iter k 130942738 ≠ iter k 1178484641 ∧
    iter k 261938962 ≠ iter k 2357450657 ∧
    iter k 2095443730 ≠ iter k 18858993569 ∧
    iter k 927021281865490 ≠ iter k 8343191536789409 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3552
