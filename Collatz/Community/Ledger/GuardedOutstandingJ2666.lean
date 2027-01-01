set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2666.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2666, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2666 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2666.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2666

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










/-- Cell 0 at j = 2666: u = 0 + 2666*2 = 5332, B = 3071314, arrivals 147/193. -/
theorem cell0_arrivals :
    iter 147 3071314 = 1 ∧ iter 193 27641825 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3071314 ↔ P 27641825 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 192, value 2. -/
theorem cell0_meet : iter 192 3071314 = iter 192 27641825 := by
  decide +kernel
/-- Cell 1 at j = 2666: u = 1 + 2666*4 = 10665, B = 6143122, arrivals 167/110. -/
theorem cell1_arrivals :
    iter 167 6143122 = 1 ∧ iter 110 55288097 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6143122 ↔ P 55288097 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6143122 ≠ iter k 55288097 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2666: u = 7 + 2666*8 = 21335, B = 12289042, arrivals 149/168. -/
theorem cell2_arrivals :
    iter 149 12289042 = 1 ∧ iter 168 110601377 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12289042 ↔ P 110601377 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12289042 ≠ iter k 110601377 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2666: u = 11 + 2666*16 = 42667, B = 24576274, arrivals 77/169. -/
theorem cell3_arrivals :
    iter 77 24576274 = 1 ∧ iter 169 221186465 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24576274 ↔ P 221186465 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 168, value 2. -/
theorem cell3_meet : iter 168 24576274 = iter 168 221186465 := by
  decide +kernel
/-- Cell 4 at j = 2666: u = 19 + 2666*32 = 85331, B = 49150738, arrivals 132/127. -/
theorem cell4_arrivals :
    iter 132 49150738 = 1 ∧ iter 127 442356641 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49150738 ↔ P 442356641 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 49150738 ≠ iter k 442356641 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2666: u = 3 + 2666*64 = 170627, B = 98281234, arrivals 152/190. -/
theorem cell5_arrivals :
    iter 152 98281234 = 1 ∧ iter 190 884531105 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98281234 ↔ P 884531105 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 189, value 2. -/
theorem cell5_meet : iter 189 98281234 = iter 189 884531105 := by
  decide +kernel
/-- Cell 6 at j = 2666: u = 99 + 2666*128 = 341347, B = 196615954, arrivals 153/153. -/
theorem cell6_arrivals :
    iter 153 196615954 = 1 ∧ iter 153 1769543585 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 196615954 ↔ P 1769543585 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 147, value 20. -/
theorem cell6_meet : iter 147 196615954 = iter 147 1769543585 := by
  decide +kernel
/-- Cell 7 at j = 2666: u = 35 + 2666*256 = 682531, B = 393137938, arrivals 130/78. -/
theorem cell7_arrivals :
    iter 130 393137938 = 1 ∧ iter 78 3538241441 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 393137938 ↔ P 3538241441 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 129, value 2. -/
theorem cell7_meet : iter 129 393137938 = iter 129 3538241441 := by
  decide +kernel
/-- Cell 8 at j = 2666: u = 419 + 2666*512 = 1365411, B = 786476818, arrivals 82/82. -/
theorem cell8_arrivals :
    iter 82 786476818 = 1 ∧ iter 82 7078291361 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 786476818 ↔ P 7078291361 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 199301735. -/
theorem cell8_meet : iter 21 786476818 = iter 21 7078291361 := by
  decide +kernel
/-- Cell 9 at j = 2666: u = 675 + 2666*1024 = 2730659, B = 1572859666, arrivals 194/80. -/
theorem cell9_arrivals :
    iter 194 1572859666 = 1 ∧ iter 80 14155736993 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1572859666 ↔ P 14155736993 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 193, value 2. -/
theorem cell9_meet : iter 193 1572859666 = iter 193 14155736993 := by
  decide +kernel
/-- Cell 10 at j = 2666: u = 163 + 2666*2048 = 5460131, B = 3145035538, arrivals 157/157. -/
theorem cell10_arrivals :
    iter 157 3145035538 = 1 ∧ iter 157 28305319841 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3145035538 ↔ P 28305319841 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 80, value 1172. -/
theorem cell10_meet : iter 80 3145035538 = iter 80 28305319841 := by
  decide +kernel
/-- Cell 11 at j = 2666: u = 1187 + 2666*4096 = 10921123, B = 6290566930, arrivals 85/134. -/
theorem cell11_arrivals :
    iter 85 6290566930 = 1 ∧ iter 134 56615102369 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6290566930 ↔ P 56615102369 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6290566930 ≠ iter k 56615102369 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2666: u = 7331 + 2666*8192 = 21847203, B = 12583989010, arrivals 178/135. -/
theorem cell12_arrivals :
    iter 178 12583989010 = 1 ∧ iter 135 113255901089 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12583989010 ↔ P 113255901089 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12583989010 ≠ iter k 113255901089 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2666: u = 3235 + 2666*16384 = 43682979, B = 25161395986, arrivals 136/171. -/
theorem cell13_arrivals :
    iter 136 25161395986 = 1 ∧ iter 171 226452563873 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25161395986 ↔ P 226452563873 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 25161395986 ≠ iter k 226452563873 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2666: u = 11427 + 2666*32768 = 87370915, B = 50325647122, arrivals 137/137. -/
theorem cell14_arrivals :
    iter 137 50325647122 = 1 ∧ iter 137 452930824097 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50325647122 ↔ P 452930824097 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 40, value 159593294. -/
theorem cell14_meet : iter 40 50325647122 = iter 40 452930824097 := by
  decide +kernel
/-- Cell 16 at j = 2666: u = 27811 + 2666*131072 = 349465763, B = 201292279570, arrivals 163/163. -/
theorem cell16_arrivals :
    iter 163 201292279570 = 1 ∧ iter 163 1811630516129 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 201292279570 ↔ P 1811630516129 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 78, value 11108. -/
theorem cell16_meet : iter 78 201292279570 = iter 78 1811630516129 := by
  decide +kernel
/-- Cell 17 at j = 2666: u = 224419 + 2666*262144 = 699100323, B = 402681786130, arrivals 183/183. -/
theorem cell17_arrivals :
    iter 183 402681786130 = 1 ∧ iter 183 3624136075169 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 402681786130 ↔ P 3624136075169 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 101, value 470. -/
theorem cell17_meet : iter 101 402681786130 = iter 101 3624136075169 := by
  decide +kernel
/-- Cell 18 at j = 2666: u = 93347 + 2666*524288 = 1397845155, B = 805158809362, arrivals 192/173. -/
theorem cell18_arrivals :
    iter 192 805158809362 = 1 ∧ iter 173 7246429284257 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 805158809362 ↔ P 7246429284257 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 805158809362 ≠ iter k 7246429284257 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2666: u = 409824419 + 2666*452984832 = 1208067386531, B = 695846814641938, arrivals 254/208. -/
theorem cell28_arrivals :
    iter 254 695846814641938 = 1 ∧ iter 208 6262621331777441 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 695846814641938 ↔ P 6262621331777441 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 253, value 2. -/
theorem cell28_meet : iter 253 695846814641938 = iter 253 6262621331777441 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2666: [1, 2, 4, 11, 12, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6143122 ≠ iter k 55288097 ∧
    iter k 12289042 ≠ iter k 110601377 ∧
    iter k 49150738 ≠ iter k 442356641 ∧
    iter k 6290566930 ≠ iter k 56615102369 ∧
    iter k 12583989010 ≠ iter k 113255901089 ∧
    iter k 25161395986 ≠ iter k 226452563873 ∧
    iter k 805158809362 ≠ iter k 7246429284257 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2666
