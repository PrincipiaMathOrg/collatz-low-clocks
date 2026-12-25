set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1251.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1251, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1251 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1251.  For the 12 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1251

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










/-- Cell 0 at j = 1251: u = 0 + 1251*2 = 2502, B = 1441234, arrivals 130/81. -/
theorem cell0_arrivals :
    iter 130 1441234 = 1 ∧ iter 81 12971105 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1441234 ↔ P 12971105 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1441234 ≠ iter k 12971105 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1251: u = 1 + 1251*4 = 5005, B = 2882962, arrivals 139/50. -/
theorem cell1_arrivals :
    iter 139 2882962 = 1 ∧ iter 50 25946657 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2882962 ↔ P 25946657 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2882962 ≠ iter k 25946657 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1251: u = 7 + 1251*8 = 10015, B = 5768722, arrivals 86/121. -/
theorem cell2_arrivals :
    iter 86 5768722 = 1 ∧ iter 121 51918497 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5768722 ↔ P 51918497 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5768722 ≠ iter k 51918497 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1251: u = 11 + 1251*16 = 20027, B = 11535634, arrivals 87/152. -/
theorem cell3_arrivals :
    iter 87 11535634 = 1 ∧ iter 152 103820705 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11535634 ↔ P 103820705 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 11535634 ≠ iter k 103820705 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1251: u = 19 + 1251*32 = 40051, B = 23069458, arrivals 137/161. -/
theorem cell4_arrivals :
    iter 137 23069458 = 1 ∧ iter 161 207625121 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23069458 ↔ P 207625121 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 160, value 2. -/
theorem cell4_meet : iter 160 23069458 = iter 160 207625121 := by
  decide +kernel
/-- Cell 5 at j = 1251: u = 3 + 1251*64 = 80067, B = 46118674, arrivals 227/170. -/
theorem cell5_arrivals :
    iter 227 46118674 = 1 ∧ iter 170 415068065 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46118674 ↔ P 415068065 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 46118674 ≠ iter k 415068065 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1251: u = 99 + 1251*128 = 160227, B = 92290834, arrivals 182/125. -/
theorem cell6_arrivals :
    iter 182 92290834 = 1 ∧ iter 125 830617505 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92290834 ↔ P 830617505 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 92290834 ≠ iter k 830617505 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1251: u = 35 + 1251*256 = 320291, B = 184487698, arrivals 91/172. -/
theorem cell7_arrivals :
    iter 91 184487698 = 1 ∧ iter 172 1660389281 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 184487698 ↔ P 1660389281 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 184487698 ≠ iter k 1660389281 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1251: u = 419 + 1251*512 = 640931, B = 369176338, arrivals 89/127. -/
theorem cell8_arrivals :
    iter 89 369176338 = 1 ∧ iter 127 3322587041 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 369176338 ↔ P 3322587041 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 126, value 2. -/
theorem cell8_meet : iter 126 369176338 = iter 126 3322587041 := by
  decide +kernel
/-- Cell 9 at j = 1251: u = 675 + 1251*1024 = 1281699, B = 738258706, arrivals 166/250. -/
theorem cell9_arrivals :
    iter 166 738258706 = 1 ∧ iter 250 6644328353 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 738258706 ↔ P 6644328353 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 249, value 2. -/
theorem cell9_meet : iter 249 738258706 = iter 249 6644328353 := by
  decide +kernel
/-- Cell 10 at j = 1251: u = 163 + 1251*2048 = 2562211, B = 1475833618, arrivals 232/197. -/
theorem cell10_arrivals :
    iter 232 1475833618 = 1 ∧ iter 197 13282502561 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1475833618 ↔ P 13282502561 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1475833618 ≠ iter k 13282502561 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1251: u = 1187 + 1251*4096 = 5125283, B = 2952163090, arrivals 130/141. -/
theorem cell11_arrivals :
    iter 130 2952163090 = 1 ∧ iter 141 26569467809 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2952163090 ↔ P 26569467809 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2952163090 ≠ iter k 26569467809 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1251: u = 7331 + 1251*8192 = 10255523, B = 5907181330, arrivals 188/169. -/
theorem cell12_arrivals :
    iter 188 5907181330 = 1 ∧ iter 169 53164631969 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5907181330 ↔ P 53164631969 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5907181330 ≠ iter k 53164631969 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1251: u = 3235 + 1251*16384 = 20499619, B = 11807780626, arrivals 143/143. -/
theorem cell13_arrivals :
    iter 143 11807780626 = 1 ∧ iter 143 106270025633 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11807780626 ↔ P 106270025633 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 65, value 5337542. -/
theorem cell13_meet : iter 65 11807780626 = iter 65 106270025633 := by
  decide +kernel
/-- Cell 14 at j = 1251: u = 11427 + 1251*32768 = 41004195, B = 23618416402, arrivals 274/179. -/
theorem cell14_arrivals :
    iter 274 23618416402 = 1 ∧ iter 179 212565747617 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23618416402 ↔ P 212565747617 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 23618416402 ≠ iter k 212565747617 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1251: u = 27811 + 1251*131072 = 163998883, B = 94463356690, arrivals 154/154. -/
theorem cell16_arrivals :
    iter 154 94463356690 = 1 ∧ iter 154 850170210209 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94463356690 ↔ P 850170210209 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 29, value 280523864. -/
theorem cell16_meet : iter 29 94463356690 = iter 29 850170210209 := by
  decide +kernel
/-- Cell 17 at j = 1251: u = 224419 + 1251*262144 = 328166563, B = 189023940370, arrivals 150/201. -/
theorem cell17_arrivals :
    iter 150 189023940370 = 1 ∧ iter 201 1701215463329 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 189023940370 ↔ P 1701215463329 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 189023940370 ≠ iter k 1701215463329 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1251: u = 93347 + 1251*524288 = 655977635, B = 377843117842, arrivals 99/205. -/
theorem cell18_arrivals :
    iter 99 377843117842 = 1 ∧ iter 205 3400588060577 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 377843117842 ↔ P 3400588060577 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 204, value 2. -/
theorem cell18_meet : iter 204 377843117842 = iter 204 3400588060577 := by
  decide +kernel
/-- Cell 28 at j = 1251: u = 409824419 + 1251*452984832 = 567093849251, B = 326646057168658, arrivals 245/245. -/
theorem cell28_arrivals :
    iter 245 326646057168658 = 1 ∧ iter 245 2939814514517921 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 326646057168658 ↔ P 2939814514517921 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 123, value 144686. -/
theorem cell28_meet : iter 123 326646057168658 = iter 123 2939814514517921 := by
  decide +kernel
/-- The 12 opposite-parity cells at j = 1251: [0, 1, 2, 3, 5, 6, 7, 10, 11, 12, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1441234 ≠ iter k 12971105 ∧
    iter k 2882962 ≠ iter k 25946657 ∧
    iter k 5768722 ≠ iter k 51918497 ∧
    iter k 11535634 ≠ iter k 103820705 ∧
    iter k 46118674 ≠ iter k 415068065 ∧
    iter k 92290834 ≠ iter k 830617505 ∧
    iter k 184487698 ≠ iter k 1660389281 ∧
    iter k 1475833618 ≠ iter k 13282502561 ∧
    iter k 2952163090 ≠ iter k 26569467809 ∧
    iter k 5907181330 ≠ iter k 53164631969 ∧
    iter k 23618416402 ≠ iter k 212565747617 ∧
    iter k 189023940370 ≠ iter k 1701215463329 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1251
