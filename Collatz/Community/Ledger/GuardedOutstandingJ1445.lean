set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1445.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1445, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1445 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1445.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1445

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










/-- Cell 0 at j = 1445: u = 0 + 1445*2 = 2890, B = 1664722, arrivals 92/181. -/
theorem cell0_arrivals :
    iter 92 1664722 = 1 ∧ iter 181 14982497 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1664722 ↔ P 14982497 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1664722 ≠ iter k 14982497 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1445: u = 1 + 1445*4 = 5781, B = 3329938, arrivals 109/109. -/
theorem cell1_arrivals :
    iter 109 3329938 = 1 ∧ iter 109 29969441 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3329938 ↔ P 29969441 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 39, value 63362. -/
theorem cell1_meet : iter 39 3329938 = iter 39 29969441 := by
  decide +kernel
/-- Cell 2 at j = 1445: u = 7 + 1445*8 = 11567, B = 6662674, arrivals 210/210. -/
theorem cell2_arrivals :
    iter 210 6662674 = 1 ∧ iter 210 59964065 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6662674 ↔ P 59964065 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 59, value 64253. -/
theorem cell2_meet : iter 59 6662674 = iter 59 59964065 := by
  decide +kernel
/-- Cell 3 at j = 1445: u = 11 + 1445*16 = 23131, B = 13323538, arrivals 81/111. -/
theorem cell3_arrivals :
    iter 81 13323538 = 1 ∧ iter 111 119911841 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13323538 ↔ P 119911841 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 110, value 2. -/
theorem cell3_meet : iter 110 13323538 = iter 110 119911841 := by
  decide +kernel
/-- Cell 4 at j = 1445: u = 19 + 1445*32 = 46259, B = 26645266, arrivals 101/180. -/
theorem cell4_arrivals :
    iter 101 26645266 = 1 ∧ iter 180 239807393 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26645266 ↔ P 239807393 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 26645266 ≠ iter k 239807393 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1445: u = 3 + 1445*64 = 92483, B = 53270290, arrivals 289/97. -/
theorem cell5_arrivals :
    iter 289 53270290 = 1 ∧ iter 97 479432609 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53270290 ↔ P 479432609 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 288, value 2. -/
theorem cell5_meet : iter 288 53270290 = iter 288 479432609 := by
  decide +kernel
/-- Cell 6 at j = 1445: u = 99 + 1445*128 = 185059, B = 106594066, arrivals 206/98. -/
theorem cell6_arrivals :
    iter 206 106594066 = 1 ∧ iter 98 959346593 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106594066 ↔ P 959346593 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 205, value 2. -/
theorem cell6_meet : iter 205 106594066 = iter 205 959346593 := by
  decide +kernel
/-- Cell 7 at j = 1445: u = 35 + 1445*256 = 369955, B = 213094162, arrivals 99/99. -/
theorem cell7_arrivals :
    iter 99 213094162 = 1 ∧ iter 99 1917847457 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 213094162 ↔ P 1917847457 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 31, value 12814544. -/
theorem cell7_meet : iter 31 213094162 = iter 31 1917847457 := by
  decide +kernel
/-- Cell 8 at j = 1445: u = 419 + 1445*512 = 740259, B = 426389266, arrivals 100/100. -/
theorem cell8_arrivals :
    iter 100 426389266 = 1 ∧ iter 100 3837503393 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 426389266 ↔ P 3837503393 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 25, value 20259686. -/
theorem cell8_meet : iter 25 426389266 = iter 25 3837503393 := by
  decide +kernel
/-- Cell 9 at j = 1445: u = 675 + 1445*1024 = 1480355, B = 852684562, arrivals 228/228. -/
theorem cell9_arrivals :
    iter 228 852684562 = 1 ∧ iter 228 7674161057 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 852684562 ↔ P 7674161057 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 32, value 8546114. -/
theorem cell9_meet : iter 32 852684562 = iter 32 7674161057 := by
  decide +kernel
/-- Cell 10 at j = 1445: u = 163 + 1445*2048 = 2959523, B = 1704685330, arrivals 172/118. -/
theorem cell10_arrivals :
    iter 172 1704685330 = 1 ∧ iter 118 15342167969 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1704685330 ↔ P 15342167969 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 171, value 2. -/
theorem cell10_meet : iter 171 1704685330 = iter 171 15342167969 := by
  decide +kernel
/-- Cell 11 at j = 1445: u = 1187 + 1445*4096 = 5919907, B = 3409866514, arrivals 192/192. -/
theorem cell11_arrivals :
    iter 192 3409866514 = 1 ∧ iter 192 30688798625 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3409866514 ↔ P 30688798625 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 99, value 3863. -/
theorem cell11_meet : iter 99 3409866514 = iter 99 30688798625 := by
  decide +kernel
/-- Cell 12 at j = 1445: u = 7331 + 1445*8192 = 11844771, B = 6822588178, arrivals 128/220. -/
theorem cell12_arrivals :
    iter 128 6822588178 = 1 ∧ iter 220 61403293601 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6822588178 ↔ P 61403293601 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 219, value 2. -/
theorem cell12_meet : iter 219 6822588178 = iter 219 61403293601 := by
  decide +kernel
/-- Cell 13 at j = 1445: u = 3235 + 1445*16384 = 23678115, B = 13638594322, arrivals 105/105. -/
theorem cell13_arrivals :
    iter 105 13638594322 = 1 ∧ iter 105 122747348897 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13638594322 ↔ P 122747348897 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 80, value 1694. -/
theorem cell13_meet : iter 80 13638594322 = iter 80 122747348897 := by
  decide +kernel
/-- Cell 14 at j = 1445: u = 11427 + 1445*32768 = 47361187, B = 27280043794, arrivals 111/111. -/
theorem cell14_arrivals :
    iter 111 27280043794 = 1 ∧ iter 111 245520394145 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27280043794 ↔ P 245520394145 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 65, value 456725. -/
theorem cell14_meet : iter 65 27280043794 = iter 65 245520394145 := by
  decide +kernel
/-- Cell 16 at j = 1445: u = 27811 + 1445*131072 = 189426851, B = 109109866258, arrivals 197/224. -/
theorem cell16_arrivals :
    iter 197 109109866258 = 1 ∧ iter 224 981988796321 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109109866258 ↔ P 981988796321 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 109109866258 ≠ iter k 981988796321 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1445: u = 224419 + 1445*262144 = 379022499, B = 218316959506, arrivals 225/163. -/
theorem cell17_arrivals :
    iter 225 218316959506 = 1 ∧ iter 163 1964852635553 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 218316959506 ↔ P 1964852635553 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 224, value 2. -/
theorem cell17_meet : iter 224 218316959506 = iter 224 1964852635553 := by
  decide +kernel
/-- Cell 18 at j = 1445: u = 93347 + 1445*524288 = 757689507, B = 436429156114, arrivals 199/199. -/
theorem cell18_arrivals :
    iter 199 436429156114 = 1 ∧ iter 199 3927862405025 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 436429156114 ↔ P 3927862405025 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 55, value 92371475. -/
theorem cell18_meet : iter 55 436429156114 = iter 55 3927862405025 := by
  decide +kernel
/-- Cell 28 at j = 1445: u = 409824419 + 1445*452984832 = 654972906659, B = 377264394235666, arrivals 139/169. -/
theorem cell28_arrivals :
    iter 139 377264394235666 = 1 ∧ iter 169 3395379548120993 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 377264394235666 ↔ P 3395379548120993 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 168, value 2. -/
theorem cell28_meet : iter 168 377264394235666 = iter 168 3395379548120993 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 1445: [0, 4, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1664722 ≠ iter k 14982497 ∧
    iter k 26645266 ≠ iter k 239807393 ∧
    iter k 109109866258 ≠ iter k 981988796321 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1445
