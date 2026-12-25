set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2771.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2771, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2771 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2771.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2771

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










/-- Cell 0 at j = 2771: u = 0 + 2771*2 = 5542, B = 3192274, arrivals 82/98. -/
theorem cell0_arrivals :
    iter 82 3192274 = 1 ∧ iter 98 28730465 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3192274 ↔ P 28730465 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 97, value 2. -/
theorem cell0_meet : iter 97 3192274 = iter 97 28730465 := by
  decide +kernel
/-- Cell 1 at j = 2771: u = 1 + 2771*4 = 11085, B = 6385042, arrivals 99/156. -/
theorem cell1_arrivals :
    iter 99 6385042 = 1 ∧ iter 156 57465377 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6385042 ↔ P 57465377 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6385042 ≠ iter k 57465377 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2771: u = 7 + 2771*8 = 22175, B = 12772882, arrivals 130/214. -/
theorem cell2_arrivals :
    iter 130 12772882 = 1 ∧ iter 214 114955937 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12772882 ↔ P 114955937 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 213, value 2. -/
theorem cell2_meet : iter 213 12772882 = iter 213 114955937 := by
  decide +kernel
/-- Cell 3 at j = 2771: u = 11 + 2771*16 = 44347, B = 25543954, arrivals 158/104. -/
theorem cell3_arrivals :
    iter 158 25543954 = 1 ∧ iter 104 229895585 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25543954 ↔ P 229895585 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 157, value 2. -/
theorem cell3_meet : iter 157 25543954 = iter 157 229895585 := by
  decide +kernel
/-- Cell 4 at j = 2771: u = 19 + 2771*32 = 88691, B = 51086098, arrivals 197/154. -/
theorem cell4_arrivals :
    iter 197 51086098 = 1 ∧ iter 154 459774881 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51086098 ↔ P 459774881 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 51086098 ≠ iter k 459774881 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2771: u = 3 + 2771*64 = 177347, B = 102151954, arrivals 179/198. -/
theorem cell5_arrivals :
    iter 179 102151954 = 1 ∧ iter 198 919367585 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102151954 ↔ P 919367585 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 102151954 ≠ iter k 919367585 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2771: u = 99 + 2771*128 = 354787, B = 204357394, arrivals 180/107. -/
theorem cell6_arrivals :
    iter 180 204357394 = 1 ∧ iter 107 1839216545 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 204357394 ↔ P 1839216545 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 204357394 ≠ iter k 1839216545 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2771: u = 35 + 2771*256 = 709411, B = 408620818, arrivals 200/200. -/
theorem cell7_arrivals :
    iter 200 408620818 = 1 ∧ iter 200 3677587361 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 408620818 ↔ P 3677587361 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 138065249. -/
theorem cell7_meet : iter 19 408620818 = iter 19 3677587361 := by
  decide +kernel
/-- Cell 8 at j = 2771: u = 419 + 2771*512 = 1419171, B = 817442578, arrivals 79/220. -/
theorem cell8_arrivals :
    iter 79 817442578 = 1 ∧ iter 220 7356983201 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 817442578 ↔ P 7356983201 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 817442578 ≠ iter k 7356983201 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2771: u = 675 + 2771*1024 = 2838179, B = 1634791186, arrivals 202/137. -/
theorem cell9_arrivals :
    iter 202 1634791186 = 1 ∧ iter 137 14713120673 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1634791186 ↔ P 14713120673 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1634791186 ≠ iter k 14713120673 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2771: u = 163 + 2771*2048 = 5675171, B = 3268898578, arrivals 111/146. -/
theorem cell10_arrivals :
    iter 111 3268898578 = 1 ∧ iter 146 29420087201 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3268898578 ↔ P 29420087201 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3268898578 ≠ iter k 29420087201 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2771: u = 1187 + 2771*4096 = 11351203, B = 6538293010, arrivals 204/245. -/
theorem cell11_arrivals :
    iter 204 6538293010 = 1 ∧ iter 245 58844637089 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6538293010 ↔ P 58844637089 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6538293010 ≠ iter k 58844637089 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2771: u = 7331 + 2771*8192 = 22707363, B = 13079441170, arrivals 110/159. -/
theorem cell12_arrivals :
    iter 110 13079441170 = 1 ∧ iter 159 117714970529 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13079441170 ↔ P 117714970529 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13079441170 ≠ iter k 117714970529 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2771: u = 3235 + 2771*16384 = 45403299, B = 26152300306, arrivals 195/187. -/
theorem cell13_arrivals :
    iter 195 26152300306 = 1 ∧ iter 187 235370702753 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26152300306 ↔ P 235370702753 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 194, value 2. -/
theorem cell13_meet : iter 194 26152300306 = iter 194 235370702753 := by
  decide +kernel
/-- Cell 14 at j = 2771: u = 11427 + 2771*32768 = 90811555, B = 52307455762, arrivals 207/207. -/
theorem cell14_arrivals :
    iter 207 52307455762 = 1 ∧ iter 207 470767101857 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52307455762 ↔ P 470767101857 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 118, value 2225. -/
theorem cell14_meet : iter 118 52307455762 = iter 118 470767101857 := by
  decide +kernel
/-- Cell 16 at j = 2771: u = 27811 + 2771*131072 = 363228323, B = 209219514130, arrivals 171/171. -/
theorem cell16_arrivals :
    iter 171 209219514130 = 1 ∧ iter 171 1882975627169 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 209219514130 ↔ P 1882975627169 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 931965608. -/
theorem cell16_meet : iter 30 209219514130 = iter 30 1882975627169 := by
  decide +kernel
/-- Cell 17 at j = 2771: u = 224419 + 2771*262144 = 726625443, B = 418536255250, arrivals 167/229. -/
theorem cell17_arrivals :
    iter 167 418536255250 = 1 ∧ iter 229 3766826297249 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 418536255250 ↔ P 3766826297249 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 228, value 2. -/
theorem cell17_meet : iter 228 418536255250 = iter 228 3766826297249 := by
  decide +kernel
/-- Cell 18 at j = 2771: u = 93347 + 2771*524288 = 1452895395, B = 836867747602, arrivals 173/341. -/
theorem cell18_arrivals :
    iter 173 836867747602 = 1 ∧ iter 341 7531809728417 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 836867747602 ↔ P 7531809728417 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 340, value 2. -/
theorem cell18_meet : iter 340 836867747602 = iter 340 7531809728417 := by
  decide +kernel
/-- Cell 28 at j = 2771: u = 409824419 + 2771*452984832 = 1255630793891, B = 723243337281298, arrivals 197/308. -/
theorem cell28_arrivals :
    iter 197 723243337281298 = 1 ∧ iter 308 6509190035531681 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 723243337281298 ↔ P 6509190035531681 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 723243337281298 ≠ iter k 6509190035531681 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 2771: [1, 4, 5, 6, 8, 9, 10, 11, 12, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6385042 ≠ iter k 57465377 ∧
    iter k 51086098 ≠ iter k 459774881 ∧
    iter k 102151954 ≠ iter k 919367585 ∧
    iter k 204357394 ≠ iter k 1839216545 ∧
    iter k 817442578 ≠ iter k 7356983201 ∧
    iter k 1634791186 ≠ iter k 14713120673 ∧
    iter k 3268898578 ≠ iter k 29420087201 ∧
    iter k 6538293010 ≠ iter k 58844637089 ∧
    iter k 13079441170 ≠ iter k 117714970529 ∧
    iter k 723243337281298 ≠ iter k 6509190035531681 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2771
