set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3221.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3221, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3221 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3221.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3221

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










/-- Cell 0 at j = 3221: u = 0 + 3221*2 = 6442, B = 3710674, arrivals 114/95. -/
theorem cell0_arrivals :
    iter 114 3710674 = 1 ∧ iter 95 33396065 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3710674 ↔ P 33396065 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3710674 ≠ iter k 33396065 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3221: u = 1 + 3221*4 = 12885, B = 7421842, arrivals 134/134. -/
theorem cell1_arrivals :
    iter 134 7421842 = 1 ∧ iter 134 66796577 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7421842 ↔ P 66796577 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 37, value 188291. -/
theorem cell1_meet : iter 37 7421842 = iter 37 66796577 := by
  decide +kernel
/-- Cell 2 at j = 3221: u = 7 + 3221*8 = 25775, B = 14846482, arrivals 181/143. -/
theorem cell2_arrivals :
    iter 181 14846482 = 1 ∧ iter 143 133618337 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14846482 ↔ P 133618337 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 180, value 2. -/
theorem cell2_meet : iter 180 14846482 = iter 180 133618337 := by
  decide +kernel
/-- Cell 3 at j = 3221: u = 11 + 3221*16 = 51547, B = 29691154, arrivals 144/117. -/
theorem cell3_arrivals :
    iter 144 29691154 = 1 ∧ iter 117 267220385 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29691154 ↔ P 267220385 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 29691154 ≠ iter k 267220385 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3221: u = 19 + 3221*32 = 103091, B = 59380498, arrivals 202/126. -/
theorem cell4_arrivals :
    iter 202 59380498 = 1 ∧ iter 126 534424481 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59380498 ↔ P 534424481 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 201, value 2. -/
theorem cell4_meet : iter 201 59380498 = iter 201 534424481 := by
  decide +kernel
/-- Cell 5 at j = 3221: u = 3 + 3221*64 = 206147, B = 118740754, arrivals 138/157. -/
theorem cell5_arrivals :
    iter 138 118740754 = 1 ∧ iter 157 1068666785 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118740754 ↔ P 1068666785 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 118740754 ≠ iter k 1068666785 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3221: u = 99 + 3221*128 = 412387, B = 237534994, arrivals 139/158. -/
theorem cell6_arrivals :
    iter 139 237534994 = 1 ∧ iter 158 2137814945 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 237534994 ↔ P 2137814945 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 237534994 ≠ iter k 2137814945 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3221: u = 35 + 3221*256 = 824611, B = 474976018, arrivals 132/132. -/
theorem cell7_arrivals :
    iter 132 474976018 = 1 ∧ iter 132 4274784161 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 474976018 ↔ P 4274784161 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 42, value 1129688. -/
theorem cell7_meet : iter 42 474976018 = iter 42 4274784161 := by
  decide +kernel
/-- Cell 8 at j = 3221: u = 419 + 3221*512 = 1649571, B = 950152978, arrivals 130/130. -/
theorem cell8_arrivals :
    iter 130 950152978 = 1 ∧ iter 130 8551376801 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 950152978 ↔ P 8551376801 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 40129841. -/
theorem cell8_meet : iter 22 950152978 = iter 22 8551376801 := by
  decide +kernel
/-- Cell 9 at j = 3221: u = 675 + 3221*1024 = 3298979, B = 1900211986, arrivals 104/131. -/
theorem cell9_arrivals :
    iter 104 1900211986 = 1 ∧ iter 131 17101907873 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1900211986 ↔ P 17101907873 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1900211986 ≠ iter k 17101907873 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3221: u = 163 + 3221*2048 = 6596771, B = 3799740178, arrivals 143/189. -/
theorem cell10_arrivals :
    iter 143 3799740178 = 1 ∧ iter 189 34197661601 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3799740178 ↔ P 34197661601 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 188, value 2. -/
theorem cell10_meet : iter 188 3799740178 = iter 188 34197661601 := by
  decide +kernel
/-- Cell 11 at j = 3221: u = 1187 + 3221*4096 = 13194403, B = 7599976210, arrivals 152/144. -/
theorem cell11_arrivals :
    iter 152 7599976210 = 1 ∧ iter 144 68399785889 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7599976210 ↔ P 68399785889 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 151, value 2. -/
theorem cell11_meet : iter 151 7599976210 = iter 151 68399785889 := by
  decide +kernel
/-- Cell 12 at j = 3221: u = 7331 + 3221*8192 = 26393763, B = 15202807570, arrivals 210/153. -/
theorem cell12_arrivals :
    iter 210 15202807570 = 1 ∧ iter 153 136825268129 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15202807570 ↔ P 136825268129 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15202807570 ≠ iter k 136825268129 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3221: u = 3235 + 3221*16384 = 52776099, B = 30399033106, arrivals 154/154. -/
theorem cell13_arrivals :
    iter 154 30399033106 = 1 ∧ iter 154 273591297953 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30399033106 ↔ P 273591297953 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 32, value 33853025. -/
theorem cell13_meet : iter 32 30399033106 = iter 32 273591297953 := by
  decide +kernel
/-- Cell 14 at j = 3221: u = 11427 + 3221*32768 = 105557155, B = 60800921362, arrivals 212/166. -/
theorem cell14_arrivals :
    iter 212 60800921362 = 1 ∧ iter 166 547208292257 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60800921362 ↔ P 547208292257 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 211, value 2. -/
theorem cell14_meet : iter 211 60800921362 = iter 211 547208292257 := by
  decide +kernel
/-- Cell 16 at j = 3221: u = 27811 + 3221*131072 = 422210723, B = 243193376530, arrivals 111/195. -/
theorem cell16_arrivals :
    iter 111 243193376530 = 1 ∧ iter 195 2188740388769 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 243193376530 ↔ P 2188740388769 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 194, value 2. -/
theorem cell16_meet : iter 194 243193376530 = iter 194 2188740388769 := by
  decide +kernel
/-- Cell 17 at j = 3221: u = 224419 + 3221*262144 = 844590243, B = 486483980050, arrivals 169/215. -/
theorem cell17_arrivals :
    iter 169 486483980050 = 1 ∧ iter 215 4378355820449 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 486483980050 ↔ P 4378355820449 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 214, value 2. -/
theorem cell17_meet : iter 214 486483980050 = iter 214 4378355820449 := by
  decide +kernel
/-- Cell 18 at j = 3221: u = 93347 + 3221*524288 = 1688824995, B = 972763197202, arrivals 159/197. -/
theorem cell18_arrivals :
    iter 159 972763197202 = 1 ∧ iter 197 8754868774817 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 972763197202 ↔ P 8754868774817 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 196, value 2. -/
theorem cell18_meet : iter 196 972763197202 = iter 196 8754868774817 := by
  decide +kernel
/-- Cell 28 at j = 3221: u = 409824419 + 3221*452984832 = 1459473968291, B = 840657005735698, arrivals 183/202. -/
theorem cell28_arrivals :
    iter 183 840657005735698 = 1 ∧ iter 202 7565913051621281 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 840657005735698 ↔ P 7565913051621281 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 840657005735698 ≠ iter k 7565913051621281 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 3221: [0, 3, 5, 6, 9, 12, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3710674 ≠ iter k 33396065 ∧
    iter k 29691154 ≠ iter k 267220385 ∧
    iter k 118740754 ≠ iter k 1068666785 ∧
    iter k 237534994 ≠ iter k 2137814945 ∧
    iter k 1900211986 ≠ iter k 17101907873 ∧
    iter k 15202807570 ≠ iter k 136825268129 ∧
    iter k 840657005735698 ≠ iter k 7565913051621281 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell12_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3221
