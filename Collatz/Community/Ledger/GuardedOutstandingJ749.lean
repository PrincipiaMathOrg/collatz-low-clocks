set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 749.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 749, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 749 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 749.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ749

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










/-- Cell 0 at j = 749: u = 0 + 749*2 = 1498, B = 862930, arrivals 123/104. -/
theorem cell0_arrivals :
    iter 123 862930 = 1 ∧ iter 104 7766369 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 862930 ↔ P 7766369 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 862930 ≠ iter k 7766369 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 749: u = 1 + 749*4 = 2997, B = 1726354, arrivals 119/119. -/
theorem cell1_arrivals :
    iter 119 1726354 = 1 ∧ iter 119 15537185 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1726354 ↔ P 15537185 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 29, value 138422. -/
theorem cell1_meet : iter 29 1726354 = iter 29 15537185 := by
  decide +kernel
/-- Cell 2 at j = 749: u = 7 + 749*8 = 5999, B = 3455506, arrivals 163/71. -/
theorem cell2_arrivals :
    iter 163 3455506 = 1 ∧ iter 71 31099553 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3455506 ↔ P 31099553 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 162, value 2. -/
theorem cell2_meet : iter 162 3455506 = iter 162 31099553 := by
  decide +kernel
/-- Cell 3 at j = 749: u = 11 + 749*16 = 11995, B = 6909202, arrivals 121/126. -/
theorem cell3_arrivals :
    iter 121 6909202 = 1 ∧ iter 126 62182817 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6909202 ↔ P 62182817 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 6909202 ≠ iter k 62182817 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 749: u = 19 + 749*32 = 23987, B = 13816594, arrivals 127/192. -/
theorem cell4_arrivals :
    iter 127 13816594 = 1 ∧ iter 192 124349345 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13816594 ↔ P 124349345 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 13816594 ≠ iter k 124349345 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 749: u = 3 + 749*64 = 47939, B = 27612946, arrivals 147/193. -/
theorem cell5_arrivals :
    iter 147 27612946 = 1 ∧ iter 193 248516513 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27612946 ↔ P 248516513 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 192, value 2. -/
theorem cell5_meet : iter 192 27612946 = iter 192 248516513 := by
  decide +kernel
/-- Cell 6 at j = 749: u = 99 + 749*128 = 95971, B = 55279378, arrivals 148/148. -/
theorem cell6_arrivals :
    iter 148 55279378 = 1 ∧ iter 148 497514401 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55279378 ↔ P 497514401 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 82, value 47. -/
theorem cell6_meet : iter 82 55279378 = iter 82 497514401 := by
  decide +kernel
/-- Cell 7 at j = 749: u = 35 + 749*256 = 191779, B = 110464786, arrivals 103/149. -/
theorem cell7_arrivals :
    iter 103 110464786 = 1 ∧ iter 149 994183073 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110464786 ↔ P 994183073 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 148, value 2. -/
theorem cell7_meet : iter 148 110464786 = iter 148 994183073 := by
  decide +kernel
/-- Cell 8 at j = 749: u = 419 + 749*512 = 383907, B = 221130514, arrivals 150/158. -/
theorem cell8_arrivals :
    iter 150 221130514 = 1 ∧ iter 158 1990174625 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 221130514 ↔ P 1990174625 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 157, value 2. -/
theorem cell8_meet : iter 157 221130514 = iter 157 1990174625 := by
  decide +kernel
/-- Cell 9 at j = 749: u = 675 + 749*1024 = 767651, B = 442167058, arrivals 151/113. -/
theorem cell9_arrivals :
    iter 151 442167058 = 1 ∧ iter 113 3979503521 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 442167058 ↔ P 3979503521 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 150, value 2. -/
theorem cell9_meet : iter 150 442167058 = iter 150 3979503521 := by
  decide +kernel
/-- Cell 10 at j = 749: u = 163 + 749*2048 = 1534115, B = 883650322, arrivals 144/144. -/
theorem cell10_arrivals :
    iter 144 883650322 = 1 ∧ iter 144 7952852897 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 883650322 ↔ P 7952852897 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 57, value 420815. -/
theorem cell10_meet : iter 57 883650322 = iter 57 7952852897 := by
  decide +kernel
/-- Cell 11 at j = 749: u = 1187 + 749*4096 = 3069091, B = 1767796498, arrivals 145/145. -/
theorem cell11_arrivals :
    iter 145 1767796498 = 1 ∧ iter 145 15910168481 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1767796498 ↔ P 15910168481 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 68, value 8090966. -/
theorem cell11_meet : iter 68 1767796498 = iter 68 15910168481 := by
  decide +kernel
/-- Cell 12 at j = 749: u = 7331 + 749*8192 = 6143139, B = 3538448146, arrivals 192/230. -/
theorem cell12_arrivals :
    iter 192 3538448146 = 1 ∧ iter 230 31846033313 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3538448146 ↔ P 31846033313 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 229, value 2. -/
theorem cell12_meet : iter 229 3538448146 = iter 229 31846033313 := by
  decide +kernel
/-- Cell 13 at j = 749: u = 3235 + 749*16384 = 12274851, B = 7070314258, arrivals 155/109. -/
theorem cell13_arrivals :
    iter 155 7070314258 = 1 ∧ iter 109 63632828321 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7070314258 ↔ P 63632828321 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 154, value 2. -/
theorem cell13_meet : iter 154 7070314258 = iter 154 63632828321 := by
  decide +kernel
/-- Cell 14 at j = 749: u = 11427 + 749*32768 = 24554659, B = 14143483666, arrivals 118/137. -/
theorem cell14_arrivals :
    iter 118 14143483666 = 1 ∧ iter 137 127291352993 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14143483666 ↔ P 127291352993 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 14143483666 ≠ iter k 127291352993 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 749: u = 27811 + 749*131072 = 98200739, B = 56563625746, arrivals 120/134. -/
theorem cell16_arrivals :
    iter 120 56563625746 = 1 ∧ iter 134 509072631713 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56563625746 ↔ P 509072631713 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 133, value 2. -/
theorem cell16_meet : iter 133 56563625746 = iter 133 509072631713 := by
  decide +kernel
/-- Cell 17 at j = 749: u = 224419 + 749*262144 = 196570275, B = 113224478482, arrivals 159/186. -/
theorem cell17_arrivals :
    iter 159 113224478482 = 1 ∧ iter 186 1019020306337 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113224478482 ↔ P 1019020306337 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 113224478482 ≠ iter k 1019020306337 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 749: u = 93347 + 749*524288 = 392785059, B = 226244194066, arrivals 122/198. -/
theorem cell18_arrivals :
    iter 122 226244194066 = 1 ∧ iter 198 2036197746593 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 226244194066 ↔ P 2036197746593 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 197, value 2. -/
theorem cell18_meet : iter 197 226244194066 = iter 197 2036197746593 := by
  decide +kernel
/-- Cell 28 at j = 749: u = 409824419 + 749*452984832 = 339695463587, B = 195664587026194, arrivals 249/249. -/
theorem cell28_arrivals :
    iter 249 195664587026194 = 1 ∧ iter 249 1760981283235745 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 195664587026194 ↔ P 1760981283235745 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 124, value 1170011. -/
theorem cell28_meet : iter 124 195664587026194 = iter 124 1760981283235745 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 749: [0, 3, 4, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 862930 ≠ iter k 7766369 ∧
    iter k 6909202 ≠ iter k 62182817 ∧
    iter k 13816594 ≠ iter k 124349345 ∧
    iter k 14143483666 ≠ iter k 127291352993 ∧
    iter k 113224478482 ≠ iter k 1019020306337 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ749
