set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2668.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2668, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2668 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2668.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2668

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










/-- Cell 0 at j = 2668: u = 0 + 2668*2 = 5336, B = 3073618, arrivals 120/109. -/
theorem cell0_arrivals :
    iter 120 3073618 = 1 ∧ iter 109 27662561 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3073618 ↔ P 27662561 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3073618 ≠ iter k 27662561 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2668: u = 1 + 2668*4 = 10673, B = 6147730, arrivals 102/140. -/
theorem cell1_arrivals :
    iter 102 6147730 = 1 ∧ iter 140 55329569 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6147730 ↔ P 55329569 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 139, value 2. -/
theorem cell1_meet : iter 139 6147730 = iter 139 55329569 := by
  decide +kernel
/-- Cell 2 at j = 2668: u = 7 + 2668*8 = 21351, B = 12298258, arrivals 57/149. -/
theorem cell2_arrivals :
    iter 57 12298258 = 1 ∧ iter 149 110684321 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12298258 ↔ P 110684321 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 148, value 2. -/
theorem cell2_meet : iter 148 12298258 = iter 148 110684321 := by
  decide +kernel
/-- Cell 3 at j = 2668: u = 11 + 2668*16 = 42699, B = 24594706, arrivals 169/142. -/
theorem cell3_arrivals :
    iter 169 24594706 = 1 ∧ iter 142 221352353 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24594706 ↔ P 221352353 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 24594706 ≠ iter k 221352353 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2668: u = 19 + 2668*32 = 85395, B = 49187602, arrivals 151/227. -/
theorem cell4_arrivals :
    iter 151 49187602 = 1 ∧ iter 227 442688417 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49187602 ↔ P 442688417 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 226, value 2. -/
theorem cell4_meet : iter 226 49187602 = iter 226 442688417 := by
  decide +kernel
/-- Cell 5 at j = 2668: u = 3 + 2668*64 = 170755, B = 98354962, arrivals 171/114. -/
theorem cell5_arrivals :
    iter 171 98354962 = 1 ∧ iter 114 885194657 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98354962 ↔ P 885194657 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 98354962 ≠ iter k 885194657 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2668: u = 99 + 2668*128 = 341603, B = 196763410, arrivals 199/199. -/
theorem cell6_arrivals :
    iter 199 196763410 = 1 ∧ iter 199 1770870689 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 196763410 ↔ P 1770870689 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 25, value 84142091. -/
theorem cell6_meet : iter 25 196763410 = iter 25 1770870689 := by
  decide +kernel
/-- Cell 7 at j = 2668: u = 35 + 2668*256 = 683043, B = 393432850, arrivals 116/116. -/
theorem cell7_arrivals :
    iter 116 393432850 = 1 ∧ iter 116 3540895649 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 393432850 ↔ P 3540895649 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 39387710. -/
theorem cell7_meet : iter 16 393432850 = iter 16 3540895649 := by
  decide +kernel
/-- Cell 8 at j = 2668: u = 419 + 2668*512 = 1366435, B = 787066642, arrivals 174/82. -/
theorem cell8_arrivals :
    iter 174 787066642 = 1 ∧ iter 82 7083599777 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 787066642 ↔ P 7083599777 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 173, value 2. -/
theorem cell8_meet : iter 173 787066642 = iter 173 7083599777 := by
  decide +kernel
/-- Cell 9 at j = 2668: u = 675 + 2668*1024 = 2732707, B = 1574039314, arrivals 148/148. -/
theorem cell9_arrivals :
    iter 148 1574039314 = 1 ∧ iter 148 14166353825 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1574039314 ↔ P 14166353825 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 58, value 10119431. -/
theorem cell9_meet : iter 58 1574039314 = iter 58 14166353825 := by
  decide +kernel
/-- Cell 10 at j = 2668: u = 163 + 2668*2048 = 5464227, B = 3147394834, arrivals 138/133. -/
theorem cell10_arrivals :
    iter 138 3147394834 = 1 ∧ iter 133 28326553505 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3147394834 ↔ P 28326553505 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3147394834 ≠ iter k 28326553505 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2668: u = 1187 + 2668*4096 = 10929315, B = 6295285522, arrivals 177/134. -/
theorem cell11_arrivals :
    iter 177 6295285522 = 1 ∧ iter 134 56657569697 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6295285522 ↔ P 56657569697 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6295285522 ≠ iter k 56657569697 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2668: u = 7331 + 2668*8192 = 21863587, B = 12593426194, arrivals 86/135. -/
theorem cell12_arrivals :
    iter 86 12593426194 = 1 ∧ iter 135 113340835745 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12593426194 ↔ P 113340835745 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12593426194 ≠ iter k 113340835745 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2668: u = 3235 + 2668*16384 = 43715747, B = 25180270354, arrivals 152/198. -/
theorem cell13_arrivals :
    iter 152 25180270354 = 1 ∧ iter 198 226622433185 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25180270354 ↔ P 226622433185 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 197, value 2. -/
theorem cell13_meet : iter 197 25180270354 = iter 197 226622433185 := by
  decide +kernel
/-- Cell 14 at j = 2668: u = 11427 + 2668*32768 = 87436451, B = 50363395858, arrivals 188/188. -/
theorem cell14_arrivals :
    iter 188 50363395858 = 1 ∧ iter 188 453270562721 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50363395858 ↔ P 453270562721 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 37, value 425901341. -/
theorem cell14_meet : iter 37 50363395858 = iter 37 453270562721 := by
  decide +kernel
/-- Cell 16 at j = 2668: u = 27811 + 2668*131072 = 349727907, B = 201443274514, arrivals 201/155. -/
theorem cell16_arrivals :
    iter 201 201443274514 = 1 ∧ iter 155 1812989470625 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 201443274514 ↔ P 1812989470625 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 200, value 2. -/
theorem cell16_meet : iter 200 201443274514 = iter 200 1812989470625 := by
  decide +kernel
/-- Cell 17 at j = 2668: u = 224419 + 2668*262144 = 699624611, B = 402983776018, arrivals 183/210. -/
theorem cell17_arrivals :
    iter 183 402983776018 = 1 ∧ iter 210 3626853984161 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 402983776018 ↔ P 3626853984161 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 402983776018 ≠ iter k 3626853984161 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2668: u = 93347 + 2668*524288 = 1398893731, B = 805762789138, arrivals 279/279. -/
theorem cell18_arrivals :
    iter 279 805762789138 = 1 ∧ iter 279 7251865102241 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 805762789138 ↔ P 7251865102241 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 75, value 3201275. -/
theorem cell18_meet : iter 75 805762789138 = iter 75 7251865102241 := by
  decide +kernel
/-- Cell 28 at j = 2668: u = 409824419 + 2668*452984832 = 1208973356195, B = 696368653168402, arrivals 254/162. -/
theorem cell28_arrivals :
    iter 254 696368653168402 = 1 ∧ iter 162 6267317878515617 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 696368653168402 ↔ P 6267317878515617 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 253, value 2. -/
theorem cell28_meet : iter 253 696368653168402 = iter 253 6267317878515617 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2668: [0, 3, 5, 10, 11, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3073618 ≠ iter k 27662561 ∧
    iter k 24594706 ≠ iter k 221352353 ∧
    iter k 98354962 ≠ iter k 885194657 ∧
    iter k 3147394834 ≠ iter k 28326553505 ∧
    iter k 6295285522 ≠ iter k 56657569697 ∧
    iter k 12593426194 ≠ iter k 113340835745 ∧
    iter k 402983776018 ≠ iter k 3626853984161 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell5_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2668
