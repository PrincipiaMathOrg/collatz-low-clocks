set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1271.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1271, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1271 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1271.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1271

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










/-- Cell 0 at j = 1271: u = 0 + 1271*2 = 2542, B = 1464274, arrivals 119/81. -/
theorem cell0_arrivals :
    iter 119 1464274 = 1 ∧ iter 81 13178465 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1464274 ↔ P 13178465 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 118, value 2. -/
theorem cell0_meet : iter 118 1464274 = iter 118 13178465 := by
  decide +kernel
/-- Cell 1 at j = 1271: u = 1 + 1271*4 = 5085, B = 2929042, arrivals 120/101. -/
theorem cell1_arrivals :
    iter 120 2929042 = 1 ∧ iter 101 26361377 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2929042 ↔ P 26361377 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2929042 ≠ iter k 26361377 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1271: u = 7 + 1271*8 = 10175, B = 5860882, arrivals 129/129. -/
theorem cell2_arrivals :
    iter 129 5860882 = 1 ∧ iter 129 52747937 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5860882 ↔ P 52747937 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 68, value 2981. -/
theorem cell2_meet : iter 68 5860882 = iter 68 52747937 := by
  decide +kernel
/-- Cell 3 at j = 1271: u = 11 + 1271*16 = 20347, B = 11719954, arrivals 87/133. -/
theorem cell3_arrivals :
    iter 87 11719954 = 1 ∧ iter 133 105479585 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11719954 ↔ P 105479585 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 132, value 2. -/
theorem cell3_meet : iter 132 11719954 = iter 132 105479585 := by
  decide +kernel
/-- Cell 4 at j = 1271: u = 19 + 1271*32 = 40691, B = 23438098, arrivals 104/142. -/
theorem cell4_arrivals :
    iter 104 23438098 = 1 ∧ iter 142 210942881 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23438098 ↔ P 210942881 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 141, value 2. -/
theorem cell4_meet : iter 141 23438098 = iter 141 210942881 := by
  decide +kernel
/-- Cell 5 at j = 1271: u = 3 + 1271*64 = 81347, B = 46855954, arrivals 208/208. -/
theorem cell5_arrivals :
    iter 208 46855954 = 1 ∧ iter 208 421703585 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46855954 ↔ P 421703585 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 37, value 1188722. -/
theorem cell5_meet : iter 37 46855954 = iter 37 421703585 := by
  decide +kernel
/-- Cell 6 at j = 1271: u = 99 + 1271*128 = 162787, B = 93765394, arrivals 133/125. -/
theorem cell6_arrivals :
    iter 133 93765394 = 1 ∧ iter 125 843888545 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93765394 ↔ P 843888545 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 132, value 2. -/
theorem cell6_meet : iter 132 93765394 = iter 132 843888545 := by
  decide +kernel
/-- Cell 7 at j = 1271: u = 35 + 1271*256 = 325411, B = 187436818, arrivals 248/153. -/
theorem cell7_arrivals :
    iter 248 187436818 = 1 ∧ iter 153 1686931361 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 187436818 ↔ P 1686931361 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 187436818 ≠ iter k 1686931361 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1271: u = 419 + 1271*512 = 651171, B = 375074578, arrivals 146/89. -/
theorem cell8_arrivals :
    iter 146 375074578 = 1 ∧ iter 89 3375671201 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 375074578 ↔ P 3375671201 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 375074578 ≠ iter k 3375671201 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1271: u = 675 + 1271*1024 = 1302179, B = 750055186, arrivals 109/109. -/
theorem cell9_arrivals :
    iter 109 750055186 = 1 ∧ iter 109 6750496673 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 750055186 ↔ P 6750496673 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 25, value 11879507. -/
theorem cell9_meet : iter 25 750055186 = iter 25 6750496673 := by
  decide +kernel
/-- Cell 10 at j = 1271: u = 163 + 1271*2048 = 2603171, B = 1499426578, arrivals 148/156. -/
theorem cell10_arrivals :
    iter 148 1499426578 = 1 ∧ iter 156 13494839201 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1499426578 ↔ P 13494839201 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 155, value 2. -/
theorem cell10_meet : iter 155 1499426578 = iter 155 13494839201 := by
  decide +kernel
/-- Cell 11 at j = 1271: u = 1187 + 1271*4096 = 5207203, B = 2999349010, arrivals 141/141. -/
theorem cell11_arrivals :
    iter 141 2999349010 = 1 ∧ iter 141 26994141089 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2999349010 ↔ P 26994141089 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 95, value 6041. -/
theorem cell11_meet : iter 95 2999349010 = iter 95 26994141089 := by
  decide +kernel
/-- Cell 12 at j = 1271: u = 7331 + 1271*8192 = 10419363, B = 6001553170, arrivals 169/169. -/
theorem cell12_arrivals :
    iter 169 6001553170 = 1 ∧ iter 169 54013978529 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6001553170 ↔ P 54013978529 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 80, value 60356. -/
theorem cell12_meet : iter 80 6001553170 = iter 80 54013978529 := by
  decide +kernel
/-- Cell 13 at j = 1271: u = 3235 + 1271*16384 = 20827299, B = 11996524306, arrivals 159/159. -/
theorem cell13_arrivals :
    iter 159 11996524306 = 1 ∧ iter 159 107968718753 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11996524306 ↔ P 107968718753 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 135, value 692. -/
theorem cell13_meet : iter 135 11996524306 = iter 135 107968718753 := by
  decide +kernel
/-- Cell 14 at j = 1271: u = 11427 + 1271*32768 = 41659555, B = 23995903762, arrivals 144/209. -/
theorem cell14_arrivals :
    iter 144 23995903762 = 1 ∧ iter 209 215963133857 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23995903762 ↔ P 215963133857 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 23995903762 ≠ iter k 215963133857 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1271: u = 27811 + 1271*131072 = 166620323, B = 95973306130, arrivals 257/154. -/
theorem cell16_arrivals :
    iter 257 95973306130 = 1 ∧ iter 154 863759755169 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95973306130 ↔ P 863759755169 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 95973306130 ≠ iter k 863759755169 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1271: u = 224419 + 1271*262144 = 333409443, B = 192043839250, arrivals 155/117. -/
theorem cell17_arrivals :
    iter 155 192043839250 = 1 ∧ iter 117 1728394553249 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 192043839250 ↔ P 1728394553249 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 154, value 2. -/
theorem cell17_meet : iter 154 192043839250 = iter 154 1728394553249 := by
  decide +kernel
/-- Cell 18 at j = 1271: u = 93347 + 1271*524288 = 666463395, B = 383882915602, arrivals 118/132. -/
theorem cell18_arrivals :
    iter 118 383882915602 = 1 ∧ iter 132 3454946240417 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 383882915602 ↔ P 3454946240417 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 131, value 2. -/
theorem cell18_meet : iter 131 383882915602 = iter 131 3454946240417 := by
  decide +kernel
/-- Cell 28 at j = 1271: u = 409824419 + 1271*452984832 = 576153545891, B = 331864442433298, arrivals 218/218. -/
theorem cell28_arrivals :
    iter 218 331864442433298 = 1 ∧ iter 218 2986779981899681 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 331864442433298 ↔ P 2986779981899681 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 139, value 132446. -/
theorem cell28_meet : iter 139 331864442433298 = iter 139 2986779981899681 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1271: [1, 7, 8, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2929042 ≠ iter k 26361377 ∧
    iter k 187436818 ≠ iter k 1686931361 ∧
    iter k 375074578 ≠ iter k 3375671201 ∧
    iter k 23995903762 ≠ iter k 215963133857 ∧
    iter k 95973306130 ≠ iter k 863759755169 :=
  ⟨cell1_never_meet k, cell7_never_meet k, cell8_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1271
