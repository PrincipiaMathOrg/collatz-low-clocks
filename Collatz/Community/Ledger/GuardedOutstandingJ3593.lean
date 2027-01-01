set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3593.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3593, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3593 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3593.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3593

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










/-- Cell 0 at j = 3593: u = 0 + 3593*2 = 7186, B = 4139218, arrivals 76/168. -/
theorem cell0_arrivals :
    iter 76 4139218 = 1 ∧ iter 168 37252961 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4139218 ↔ P 37252961 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 167, value 2. -/
theorem cell0_meet : iter 167 4139218 = iter 167 37252961 := by
  decide +kernel
/-- Cell 1 at j = 3593: u = 1 + 3593*4 = 14373, B = 8278930, arrivals 196/215. -/
theorem cell1_arrivals :
    iter 196 8278930 = 1 ∧ iter 215 74510369 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8278930 ↔ P 74510369 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8278930 ≠ iter k 74510369 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3593: u = 7 + 3593*8 = 28751, B = 16560658, arrivals 170/132. -/
theorem cell2_arrivals :
    iter 170 16560658 = 1 ∧ iter 132 149045921 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16560658 ↔ P 149045921 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 169, value 2. -/
theorem cell2_meet : iter 169 16560658 = iter 169 149045921 := by
  decide +kernel
/-- Cell 3 at j = 3593: u = 11 + 3593*16 = 57499, B = 33119506, arrivals 217/95. -/
theorem cell3_arrivals :
    iter 217 33119506 = 1 ∧ iter 95 298075553 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33119506 ↔ P 298075553 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 216, value 2. -/
theorem cell3_meet : iter 216 33119506 = iter 216 298075553 := by
  decide +kernel
/-- Cell 4 at j = 3593: u = 19 + 3593*32 = 114995, B = 66237202, arrivals 134/96. -/
theorem cell4_arrivals :
    iter 134 66237202 = 1 ∧ iter 96 596134817 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66237202 ↔ P 596134817 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 133, value 2. -/
theorem cell4_meet : iter 133 66237202 = iter 133 596134817 := by
  decide +kernel
/-- Cell 5 at j = 3593: u = 3 + 3593*64 = 229955, B = 132454162, arrivals 97/97. -/
theorem cell5_arrivals :
    iter 97 132454162 = 1 ∧ iter 97 1192087457 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132454162 ↔ P 1192087457 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 20, value 22376879. -/
theorem cell5_meet : iter 20 132454162 = iter 20 1192087457 := by
  decide +kernel
/-- Cell 6 at j = 3593: u = 99 + 3593*128 = 460003, B = 264961810, arrivals 117/109. -/
theorem cell6_arrivals :
    iter 117 264961810 = 1 ∧ iter 109 2384656289 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 264961810 ↔ P 2384656289 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 116, value 2. -/
theorem cell6_meet : iter 116 264961810 = iter 116 2384656289 := by
  decide +kernel
/-- Cell 7 at j = 3593: u = 35 + 3593*256 = 919843, B = 529829650, arrivals 259/259. -/
theorem cell7_arrivals :
    iter 259 529829650 = 1 ∧ iter 259 4768466849 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 529829650 ↔ P 4768466849 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 79564187. -/
theorem cell7_meet : iter 17 529829650 = iter 17 4768466849 := by
  decide +kernel
/-- Cell 8 at j = 3593: u = 419 + 3593*512 = 1840035, B = 1059860242, arrivals 111/111. -/
theorem cell8_arrivals :
    iter 111 1059860242 = 1 ∧ iter 111 9538742177 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1059860242 ↔ P 9538742177 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 59684456. -/
theorem cell8_meet : iter 20 1059860242 = iter 20 9538742177 := by
  decide +kernel
/-- Cell 9 at j = 3593: u = 675 + 3593*1024 = 3679907, B = 2119626514, arrivals 139/139. -/
theorem cell9_arrivals :
    iter 139 2119626514 = 1 ∧ iter 139 19076638625 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2119626514 ↔ P 19076638625 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 59681810. -/
theorem cell9_meet : iter 21 2119626514 = iter 21 19076638625 := by
  decide +kernel
/-- Cell 10 at j = 3593: u = 163 + 3593*2048 = 7358627, B = 4238569234, arrivals 148/121. -/
theorem cell10_arrivals :
    iter 148 4238569234 = 1 ∧ iter 121 38147123105 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4238569234 ↔ P 38147123105 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4238569234 ≠ iter k 38147123105 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3593: u = 1187 + 3593*4096 = 14718115, B = 8477634322, arrivals 87/87. -/
theorem cell11_arrivals :
    iter 87 8477634322 = 1 ∧ iter 87 76298708897 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8477634322 ↔ P 76298708897 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 43, value 3360548. -/
theorem cell11_meet : iter 43 8477634322 = iter 43 76298708897 := by
  decide +kernel
/-- Cell 12 at j = 3593: u = 7331 + 3593*8192 = 29441187, B = 16958123794, arrivals 207/226. -/
theorem cell12_arrivals :
    iter 207 16958123794 = 1 ∧ iter 226 152623114145 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16958123794 ↔ P 152623114145 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16958123794 ≠ iter k 152623114145 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3593: u = 3235 + 3593*16384 = 58870947, B = 33909665554, arrivals 151/143. -/
theorem cell13_arrivals :
    iter 151 33909665554 = 1 ∧ iter 143 305186989985 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33909665554 ↔ P 305186989985 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 150, value 2. -/
theorem cell13_meet : iter 150 33909665554 = iter 150 305186989985 := by
  decide +kernel
/-- Cell 14 at j = 3593: u = 11427 + 3593*32768 = 117746851, B = 67822186258, arrivals 190/190. -/
theorem cell14_arrivals :
    iter 190 67822186258 = 1 ∧ iter 190 610399676321 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67822186258 ↔ P 610399676321 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 150, value 2342. -/
theorem cell14_meet : iter 150 67822186258 = iter 150 610399676321 := by
  decide +kernel
/-- Cell 16 at j = 3593: u = 27811 + 3593*131072 = 470969507, B = 271278436114, arrivals 127/127. -/
theorem cell16_arrivals :
    iter 127 271278436114 = 1 ∧ iter 127 2441505925025 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 271278436114 ↔ P 2441505925025 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 59, value 3588554. -/
theorem cell16_meet : iter 59 271278436114 = iter 59 2441505925025 := by
  decide +kernel
/-- Cell 17 at j = 3593: u = 224419 + 3593*262144 = 942107811, B = 542654099218, arrivals 212/193. -/
theorem cell17_arrivals :
    iter 212 542654099218 = 1 ∧ iter 193 4883886892961 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 542654099218 ↔ P 4883886892961 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 542654099218 ≠ iter k 4883886892961 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3593: u = 93347 + 3593*524288 = 1883860131, B = 1085103435538, arrivals 186/194. -/
theorem cell18_arrivals :
    iter 186 1085103435538 = 1 ∧ iter 194 9765930919841 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1085103435538 ↔ P 9765930919841 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 193, value 2. -/
theorem cell18_meet : iter 193 1085103435538 = iter 193 9765930919841 := by
  decide +kernel
/-- Cell 28 at j = 3593: u = 409824419 + 3593*452984832 = 1627984325795, B = 937718971658002, arrivals 199/199. -/
theorem cell28_arrivals :
    iter 199 937718971658002 = 1 ∧ iter 199 8439470744922017 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 937718971658002 ↔ P 8439470744922017 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 73, value 4967374853. -/
theorem cell28_meet : iter 73 937718971658002 = iter 73 8439470744922017 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3593: [1, 10, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8278930 ≠ iter k 74510369 ∧
    iter k 4238569234 ≠ iter k 38147123105 ∧
    iter k 16958123794 ≠ iter k 152623114145 ∧
    iter k 542654099218 ≠ iter k 4883886892961 :=
  ⟨cell1_never_meet k, cell10_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3593
