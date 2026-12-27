set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1152.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1152, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1152 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1152.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1152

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










/-- Cell 0 at j = 1152: u = 0 + 1152*2 = 2304, B = 1327186, arrivals 49/141. -/
theorem cell0_arrivals :
    iter 49 1327186 = 1 ∧ iter 141 11944673 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1327186 ↔ P 11944673 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 140, value 2. -/
theorem cell0_meet : iter 140 1327186 = iter 140 11944673 := by
  decide +kernel
/-- Cell 1 at j = 1152: u = 1 + 1152*4 = 4609, B = 2654866, arrivals 123/188. -/
theorem cell1_arrivals :
    iter 123 2654866 = 1 ∧ iter 188 23893793 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2654866 ↔ P 23893793 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2654866 ≠ iter k 23893793 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1152: u = 7 + 1152*8 = 9223, B = 5312530, arrivals 51/151. -/
theorem cell2_arrivals :
    iter 51 5312530 = 1 ∧ iter 151 47812769 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5312530 ↔ P 47812769 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 150, value 2. -/
theorem cell2_meet : iter 150 5312530 = iter 150 47812769 := by
  decide +kernel
/-- Cell 3 at j = 1152: u = 11 + 1152*16 = 18443, B = 10623250, arrivals 106/144. -/
theorem cell3_arrivals :
    iter 106 10623250 = 1 ∧ iter 144 95609249 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10623250 ↔ P 95609249 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 143, value 2. -/
theorem cell3_meet : iter 143 10623250 = iter 143 95609249 := by
  decide +kernel
/-- Cell 4 at j = 1152: u = 19 + 1152*32 = 36883, B = 21244690, arrivals 88/153. -/
theorem cell4_arrivals :
    iter 88 21244690 = 1 ∧ iter 153 191202209 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21244690 ↔ P 191202209 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 21244690 ≠ iter k 191202209 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1152: u = 3 + 1152*64 = 73731, B = 42469138, arrivals 146/165. -/
theorem cell5_arrivals :
    iter 146 42469138 = 1 ∧ iter 165 382222241 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42469138 ↔ P 382222241 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 42469138 ≠ iter k 382222241 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1152: u = 99 + 1152*128 = 147555, B = 84991762, arrivals 117/174. -/
theorem cell6_arrivals :
    iter 117 84991762 = 1 ∧ iter 174 764925857 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84991762 ↔ P 764925857 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 84991762 ≠ iter k 764925857 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1152: u = 35 + 1152*256 = 294947, B = 169889554, arrivals 148/148. -/
theorem cell7_arrivals :
    iter 148 169889554 = 1 ∧ iter 148 1529005985 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 169889554 ↔ P 1529005985 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 17008139. -/
theorem cell7_meet : iter 16 169889554 = iter 16 1529005985 := by
  decide +kernel
/-- Cell 8 at j = 1152: u = 419 + 1152*512 = 590243, B = 339980050, arrivals 57/57. -/
theorem cell8_arrivals :
    iter 57 339980050 = 1 ∧ iter 57 3059820449 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 339980050 ↔ P 3059820449 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 25527296. -/
theorem cell8_meet : iter 18 339980050 = iter 18 3059820449 := by
  decide +kernel
/-- Cell 9 at j = 1152: u = 675 + 1152*1024 = 1180323, B = 679866130, arrivals 131/196. -/
theorem cell9_arrivals :
    iter 131 679866130 = 1 ∧ iter 196 6118795169 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 679866130 ↔ P 6118795169 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 679866130 ≠ iter k 6118795169 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1152: u = 163 + 1152*2048 = 2359459, B = 1359048466, arrivals 75/159. -/
theorem cell10_arrivals :
    iter 75 1359048466 = 1 ∧ iter 159 12231436193 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1359048466 ↔ P 12231436193 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 158, value 2. -/
theorem cell10_meet : iter 158 1359048466 = iter 158 12231436193 := by
  decide +kernel
/-- Cell 11 at j = 1152: u = 1187 + 1152*4096 = 4719779, B = 2718592786, arrivals 198/122. -/
theorem cell11_arrivals :
    iter 198 2718592786 = 1 ∧ iter 122 24467335073 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2718592786 ↔ P 24467335073 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 197, value 2. -/
theorem cell11_meet : iter 197 2718592786 = iter 197 24467335073 := by
  decide +kernel
/-- Cell 12 at j = 1152: u = 7331 + 1152*8192 = 9444515, B = 5440040722, arrivals 161/237. -/
theorem cell12_arrivals :
    iter 161 5440040722 = 1 ∧ iter 237 48960366497 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5440040722 ↔ P 48960366497 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 236, value 2. -/
theorem cell12_meet : iter 236 5440040722 = iter 236 48960366497 := by
  decide +kernel
/-- Cell 13 at j = 1152: u = 3235 + 1152*16384 = 18877603, B = 10873499410, arrivals 154/127. -/
theorem cell13_arrivals :
    iter 154 10873499410 = 1 ∧ iter 127 97861494689 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10873499410 ↔ P 97861494689 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 10873499410 ≠ iter k 97861494689 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1152: u = 11427 + 1152*32768 = 37760163, B = 21749853970, arrivals 155/209. -/
theorem cell14_arrivals :
    iter 155 21749853970 = 1 ∧ iter 209 195748685729 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21749853970 ↔ P 195748685729 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 208, value 2. -/
theorem cell14_meet : iter 208 21749853970 = iter 208 195748685729 := by
  decide +kernel
/-- Cell 16 at j = 1152: u = 27811 + 1152*131072 = 151022755, B = 86989106962, arrivals 157/127. -/
theorem cell16_arrivals :
    iter 157 86989106962 = 1 ∧ iter 127 782901962657 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86989106962 ↔ P 782901962657 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 156, value 2. -/
theorem cell16_meet : iter 156 86989106962 = iter 156 782901962657 := by
  decide +kernel
/-- Cell 17 at j = 1152: u = 224419 + 1152*262144 = 302214307, B = 174075440914, arrivals 101/101. -/
theorem cell17_arrivals :
    iter 101 174075440914 = 1 ∧ iter 101 1566678968225 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 174075440914 ↔ P 1566678968225 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 42, value 46002512. -/
theorem cell17_meet : iter 42 174075440914 = iter 42 1566678968225 := by
  decide +kernel
/-- Cell 18 at j = 1152: u = 93347 + 1152*524288 = 604073123, B = 347946118930, arrivals 83/159. -/
theorem cell18_arrivals :
    iter 83 347946118930 = 1 ∧ iter 159 3131515070369 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 347946118930 ↔ P 3131515070369 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 158, value 2. -/
theorem cell18_meet : iter 158 347946118930 = iter 158 3131515070369 := by
  decide +kernel
/-- Cell 28 at j = 1152: u = 409824419 + 1152*452984832 = 522248350883, B = 300815050108690, arrivals 275/248. -/
theorem cell28_arrivals :
    iter 275 300815050108690 = 1 ∧ iter 248 2707335450978209 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 300815050108690 ↔ P 2707335450978209 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 300815050108690 ≠ iter k 2707335450978209 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 1152: [1, 4, 5, 6, 9, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2654866 ≠ iter k 23893793 ∧
    iter k 21244690 ≠ iter k 191202209 ∧
    iter k 42469138 ≠ iter k 382222241 ∧
    iter k 84991762 ≠ iter k 764925857 ∧
    iter k 679866130 ≠ iter k 6118795169 ∧
    iter k 10873499410 ≠ iter k 97861494689 ∧
    iter k 300815050108690 ≠ iter k 2707335450978209 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1152
