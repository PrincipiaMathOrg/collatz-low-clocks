set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1243.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1243, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1243 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1243.  For the 15 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1243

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










/-- Cell 0 at j = 1243: u = 0 + 1243*2 = 2486, B = 1432018, arrivals 81/176. -/
theorem cell0_arrivals :
    iter 81 1432018 = 1 ∧ iter 176 12888161 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1432018 ↔ P 12888161 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1432018 ≠ iter k 12888161 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1243: u = 1 + 1243*4 = 4973, B = 2864530, arrivals 82/55. -/
theorem cell1_arrivals :
    iter 82 2864530 = 1 ∧ iter 55 25780769 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2864530 ↔ P 25780769 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2864530 ≠ iter k 25780769 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1243: u = 7 + 1243*8 = 9951, B = 5731858, arrivals 167/86. -/
theorem cell2_arrivals :
    iter 167 5731858 = 1 ∧ iter 86 51586721 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5731858 ↔ P 51586721 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5731858 ≠ iter k 51586721 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1243: u = 11 + 1243*16 = 19899, B = 11461906, arrivals 57/160. -/
theorem cell3_arrivals :
    iter 57 11461906 = 1 ∧ iter 160 103157153 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11461906 ↔ P 103157153 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 11461906 ≠ iter k 103157153 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1243: u = 19 + 1243*32 = 39795, B = 22922002, arrivals 142/169. -/
theorem cell4_arrivals :
    iter 142 22922002 = 1 ∧ iter 169 206298017 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22922002 ↔ P 206298017 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 22922002 ≠ iter k 206298017 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1243: u = 3 + 1243*64 = 79555, B = 45823762, arrivals 181/162. -/
theorem cell5_arrivals :
    iter 181 45823762 = 1 ∧ iter 162 412413857 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45823762 ↔ P 412413857 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 45823762 ≠ iter k 412413857 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1243: u = 99 + 1243*128 = 159203, B = 91701010, arrivals 144/144. -/
theorem cell6_arrivals :
    iter 144 91701010 = 1 ∧ iter 144 825309089 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91701010 ↔ P 825309089 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 111, value 4493. -/
theorem cell6_meet : iter 111 91701010 = iter 111 825309089 := by
  decide +kernel
/-- Cell 7 at j = 1243: u = 35 + 1243*256 = 318243, B = 183308050, arrivals 183/183. -/
theorem cell7_arrivals :
    iter 183 183308050 = 1 ∧ iter 183 1649772449 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 183308050 ↔ P 1649772449 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 22, value 209035100. -/
theorem cell7_meet : iter 22 183308050 = iter 22 1649772449 := by
  decide +kernel
/-- Cell 8 at j = 1243: u = 419 + 1243*512 = 636835, B = 366817042, arrivals 119/146. -/
theorem cell8_arrivals :
    iter 119 366817042 = 1 ∧ iter 146 3301353377 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 366817042 ↔ P 3301353377 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 366817042 ≠ iter k 3301353377 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1243: u = 675 + 1243*1024 = 1273507, B = 733540114, arrivals 112/147. -/
theorem cell9_arrivals :
    iter 112 733540114 = 1 ∧ iter 147 6601861025 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 733540114 ↔ P 6601861025 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 733540114 ≠ iter k 6601861025 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1243: u = 163 + 1243*2048 = 2545827, B = 1466396434, arrivals 167/94. -/
theorem cell10_arrivals :
    iter 167 1466396434 = 1 ∧ iter 94 13197567905 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1466396434 ↔ P 13197567905 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1466396434 ≠ iter k 13197567905 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1243: u = 1187 + 1243*4096 = 5092515, B = 2933288722, arrivals 114/114. -/
theorem cell11_arrivals :
    iter 114 2933288722 = 1 ∧ iter 114 26399598497 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2933288722 ↔ P 26399598497 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 41, value 376734260. -/
theorem cell11_meet : iter 41 2933288722 = iter 41 26399598497 := by
  decide +kernel
/-- Cell 12 at j = 1243: u = 7331 + 1243*8192 = 10189987, B = 5869432594, arrivals 253/150. -/
theorem cell12_arrivals :
    iter 253 5869432594 = 1 ∧ iter 150 52824893345 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5869432594 ↔ P 52824893345 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5869432594 ≠ iter k 52824893345 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1243: u = 3235 + 1243*16384 = 20368547, B = 11732283154, arrivals 170/151. -/
theorem cell13_arrivals :
    iter 170 11732283154 = 1 ∧ iter 151 105590548385 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11732283154 ↔ P 105590548385 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 11732283154 ≠ iter k 105590548385 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1243: u = 11427 + 1243*32768 = 40742051, B = 23467421458, arrivals 152/255. -/
theorem cell14_arrivals :
    iter 152 23467421458 = 1 ∧ iter 255 211206793121 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23467421458 ↔ P 211206793121 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 23467421458 ≠ iter k 211206793121 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1243: u = 27811 + 1243*131072 = 162950307, B = 93859376914, arrivals 119/119. -/
theorem cell16_arrivals :
    iter 119 93859376914 = 1 ∧ iter 119 844734392225 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93859376914 ↔ P 844734392225 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 185820167. -/
theorem cell16_meet : iter 28 93859376914 = iter 28 844734392225 := by
  decide +kernel
/-- Cell 17 at j = 1243: u = 224419 + 1243*262144 = 326069411, B = 187815980818, arrivals 155/120. -/
theorem cell17_arrivals :
    iter 155 187815980818 = 1 ∧ iter 120 1690343827361 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 187815980818 ↔ P 1690343827361 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 187815980818 ≠ iter k 1690343827361 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1243: u = 93347 + 1243*524288 = 651783331, B = 375427198738, arrivals 129/156. -/
theorem cell18_arrivals :
    iter 129 375427198738 = 1 ∧ iter 156 3378844788641 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 375427198738 ↔ P 3378844788641 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 375427198738 ≠ iter k 3378844788641 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1243: u = 409824419 + 1243*452984832 = 563469970595, B = 324558703062802, arrivals 324/245. -/
theorem cell28_arrivals :
    iter 324 324558703062802 = 1 ∧ iter 245 2921028327565217 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 324558703062802 ↔ P 2921028327565217 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 324558703062802 ≠ iter k 2921028327565217 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 15 opposite-parity cells at j = 1243: [0, 1, 2, 3, 4, 5, 8, 9, 10, 12, 13, 14, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1432018 ≠ iter k 12888161 ∧
    iter k 2864530 ≠ iter k 25780769 ∧
    iter k 5731858 ≠ iter k 51586721 ∧
    iter k 11461906 ≠ iter k 103157153 ∧
    iter k 22922002 ≠ iter k 206298017 ∧
    iter k 45823762 ≠ iter k 412413857 ∧
    iter k 366817042 ≠ iter k 3301353377 ∧
    iter k 733540114 ≠ iter k 6601861025 ∧
    iter k 1466396434 ≠ iter k 13197567905 ∧
    iter k 5869432594 ≠ iter k 52824893345 ∧
    iter k 11732283154 ≠ iter k 105590548385 ∧
    iter k 23467421458 ≠ iter k 211206793121 ∧
    iter k 187815980818 ≠ iter k 1690343827361 ∧
    iter k 375427198738 ≠ iter k 3378844788641 ∧
    iter k 324558703062802 ≠ iter k 2921028327565217 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1243
