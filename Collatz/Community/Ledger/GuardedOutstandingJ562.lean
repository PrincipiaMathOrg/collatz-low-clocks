set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 562.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 562, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 562 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 562.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ562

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










/-- Cell 0 at j = 562: u = 0 + 562*2 = 1124, B = 647506, arrivals 102/132. -/
theorem cell0_arrivals :
    iter 102 647506 = 1 ∧ iter 132 5827553 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 647506 ↔ P 5827553 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 131, value 2. -/
theorem cell0_meet : iter 131 647506 = iter 131 5827553 := by
  decide +kernel
/-- Cell 1 at j = 562: u = 1 + 562*4 = 2249, B = 1295506, arrivals 68/103. -/
theorem cell1_arrivals :
    iter 68 1295506 = 1 ∧ iter 103 11659553 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1295506 ↔ P 11659553 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1295506 ≠ iter k 11659553 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 562: u = 7 + 562*8 = 4503, B = 2593810, arrivals 69/169. -/
theorem cell2_arrivals :
    iter 69 2593810 = 1 ∧ iter 169 23344289 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2593810 ↔ P 23344289 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 168, value 2. -/
theorem cell2_meet : iter 168 2593810 = iter 168 23344289 := by
  decide +kernel
/-- Cell 3 at j = 562: u = 11 + 562*16 = 9003, B = 5185810, arrivals 162/162. -/
theorem cell3_arrivals :
    iter 162 5185810 = 1 ∧ iter 162 46672289 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5185810 ↔ P 46672289 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 90, value 3008. -/
theorem cell3_meet : iter 90 5185810 = iter 90 46672289 := by
  decide +kernel
/-- Cell 4 at j = 562: u = 19 + 562*32 = 18003, B = 10369810, arrivals 163/204. -/
theorem cell4_arrivals :
    iter 163 10369810 = 1 ∧ iter 204 93328289 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10369810 ↔ P 93328289 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 10369810 ≠ iter k 93328289 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 562: u = 3 + 562*64 = 35971, B = 20719378, arrivals 145/107. -/
theorem cell5_arrivals :
    iter 145 20719378 = 1 ∧ iter 107 186474401 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20719378 ↔ P 186474401 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 144, value 2. -/
theorem cell5_meet : iter 144 20719378 = iter 144 186474401 := by
  decide +kernel
/-- Cell 6 at j = 562: u = 99 + 562*128 = 72035, B = 41492242, arrivals 138/165. -/
theorem cell6_arrivals :
    iter 138 41492242 = 1 ∧ iter 165 373430177 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41492242 ↔ P 373430177 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 41492242 ≠ iter k 373430177 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 562: u = 35 + 562*256 = 143907, B = 82890514, arrivals 193/74. -/
theorem cell7_arrivals :
    iter 193 82890514 = 1 ∧ iter 74 746014625 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82890514 ↔ P 746014625 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 82890514 ≠ iter k 746014625 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 562: u = 419 + 562*512 = 288163, B = 165981970, arrivals 140/140. -/
theorem cell8_arrivals :
    iter 140 165981970 = 1 ∧ iter 140 1493837729 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 165981970 ↔ P 1493837729 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 28041086. -/
theorem cell8_meet : iter 20 165981970 = iter 20 1493837729 := by
  decide +kernel
/-- Cell 9 at j = 562: u = 675 + 562*1024 = 576163, B = 331869970, arrivals 141/149. -/
theorem cell9_arrivals :
    iter 141 331869970 = 1 ∧ iter 149 2986829729 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 331869970 ↔ P 2986829729 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 148, value 2. -/
theorem cell9_meet : iter 148 331869970 = iter 148 2986829729 := by
  decide +kernel
/-- Cell 10 at j = 562: u = 163 + 562*2048 = 1151139, B = 663056146, arrivals 150/112. -/
theorem cell10_arrivals :
    iter 150 663056146 = 1 ∧ iter 112 5967505313 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 663056146 ↔ P 5967505313 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 149, value 2. -/
theorem cell10_meet : iter 149 663056146 = iter 149 5967505313 := by
  decide +kernel
/-- Cell 11 at j = 562: u = 1187 + 562*4096 = 2303139, B = 1326608146, arrivals 208/159. -/
theorem cell11_arrivals :
    iter 208 1326608146 = 1 ∧ iter 159 11939473313 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1326608146 ↔ P 11939473313 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1326608146 ≠ iter k 11939473313 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 562: u = 7331 + 562*8192 = 4611235, B = 2656071442, arrivals 152/144. -/
theorem cell12_arrivals :
    iter 152 2656071442 = 1 ∧ iter 144 23904642977 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2656071442 ↔ P 23904642977 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 151, value 2. -/
theorem cell12_meet : iter 151 2656071442 = iter 151 23904642977 := by
  decide +kernel
/-- Cell 13 at j = 562: u = 3235 + 562*16384 = 9211043, B = 5305560850, arrivals 161/153. -/
theorem cell13_arrivals :
    iter 161 5305560850 = 1 ∧ iter 153 47750047649 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5305560850 ↔ P 47750047649 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 160, value 2. -/
theorem cell13_meet : iter 160 5305560850 = iter 160 47750047649 := by
  decide +kernel
/-- Cell 14 at j = 562: u = 11427 + 562*32768 = 18427043, B = 10613976850, arrivals 154/130. -/
theorem cell14_arrivals :
    iter 154 10613976850 = 1 ∧ iter 130 95525791649 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10613976850 ↔ P 95525791649 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 153, value 2. -/
theorem cell14_meet : iter 153 10613976850 = iter 153 95525791649 := by
  decide +kernel
/-- Cell 16 at j = 562: u = 27811 + 562*131072 = 73690275, B = 42445598482, arrivals 194/118. -/
theorem cell16_arrivals :
    iter 194 42445598482 = 1 ∧ iter 118 382010386337 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42445598482 ↔ P 382010386337 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 193, value 2. -/
theorem cell16_meet : iter 193 42445598482 = iter 193 382010386337 := by
  decide +kernel
/-- Cell 17 at j = 562: u = 224419 + 562*262144 = 147549347, B = 84988423954, arrivals 130/176. -/
theorem cell17_arrivals :
    iter 130 84988423954 = 1 ∧ iter 176 764895815585 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84988423954 ↔ P 764895815585 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 175, value 2. -/
theorem cell17_meet : iter 175 84988423954 = iter 175 764895815585 := by
  decide +kernel
/-- Cell 18 at j = 562: u = 93347 + 562*524288 = 294743203, B = 169772085010, arrivals 196/158. -/
theorem cell18_arrivals :
    iter 196 169772085010 = 1 ∧ iter 158 1527948765089 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 169772085010 ↔ P 1527948765089 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 195, value 2. -/
theorem cell18_meet : iter 195 169772085010 = iter 195 1527948765089 := by
  decide +kernel
/-- Cell 28 at j = 562: u = 409824419 + 562*452984832 = 254987300003, B = 146872684801810, arrivals 228/228. -/
theorem cell28_arrivals :
    iter 228 146872684801810 = 1 ∧ iter 228 1321854163216289 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146872684801810 ↔ P 1321854163216289 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 46, value 21832706792. -/
theorem cell28_meet : iter 46 146872684801810 = iter 46 1321854163216289 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 562: [1, 4, 6, 7, 11]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1295506 ≠ iter k 11659553 ∧
    iter k 10369810 ≠ iter k 93328289 ∧
    iter k 41492242 ≠ iter k 373430177 ∧
    iter k 82890514 ≠ iter k 746014625 ∧
    iter k 1326608146 ≠ iter k 11939473313 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell11_never_meet k⟩

end GuardedOutstandingJ562
