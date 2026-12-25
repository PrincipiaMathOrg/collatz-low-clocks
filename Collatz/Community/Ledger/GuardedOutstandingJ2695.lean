set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2695.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2695, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2695 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2695.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2695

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










/-- Cell 0 at j = 2695: u = 0 + 2695*2 = 5390, B = 3104722, arrivals 212/109. -/
theorem cell0_arrivals :
    iter 212 3104722 = 1 ∧ iter 109 27942497 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3104722 ↔ P 27942497 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3104722 ≠ iter k 27942497 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2695: u = 1 + 2695*4 = 10781, B = 6209938, arrivals 129/91. -/
theorem cell1_arrivals :
    iter 129 6209938 = 1 ∧ iter 91 55889441 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6209938 ↔ P 55889441 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 128, value 2. -/
theorem cell1_meet : iter 128 6209938 = iter 128 55889441 := by
  decide +kernel
/-- Cell 2 at j = 2695: u = 7 + 2695*8 = 21567, B = 12422674, arrivals 92/92. -/
theorem cell2_arrivals :
    iter 92 12422674 = 1 ∧ iter 92 111804065 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12422674 ↔ P 111804065 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 65, value 209. -/
theorem cell2_meet : iter 65 12422674 = iter 65 111804065 := by
  decide +kernel
/-- Cell 3 at j = 2695: u = 11 + 2695*16 = 43131, B = 24843538, arrivals 150/93. -/
theorem cell3_arrivals :
    iter 150 24843538 = 1 ∧ iter 93 223591841 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24843538 ↔ P 223591841 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 24843538 ≠ iter k 223591841 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2695: u = 19 + 2695*32 = 86259, B = 49685266, arrivals 67/216. -/
theorem cell4_arrivals :
    iter 67 49685266 = 1 ∧ iter 216 447167393 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49685266 ↔ P 447167393 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 49685266 ≠ iter k 447167393 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2695: u = 3 + 2695*64 = 172483, B = 99350290, arrivals 133/114. -/
theorem cell5_arrivals :
    iter 133 99350290 = 1 ∧ iter 114 894152609 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99350290 ↔ P 894152609 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 99350290 ≠ iter k 894152609 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2695: u = 99 + 2695*128 = 345059, B = 198754066, arrivals 80/80. -/
theorem cell6_arrivals :
    iter 80 198754066 = 1 ∧ iter 80 1788786593 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 198754066 ↔ P 1788786593 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 34, value 4482074. -/
theorem cell6_meet : iter 34 198754066 = iter 34 1788786593 := by
  decide +kernel
/-- Cell 7 at j = 2695: u = 35 + 2695*256 = 689955, B = 397414162, arrivals 219/70. -/
theorem cell7_arrivals :
    iter 219 397414162 = 1 ∧ iter 70 3576727457 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 397414162 ↔ P 3576727457 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 397414162 ≠ iter k 3576727457 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2695: u = 419 + 2695*512 = 1380259, B = 795029266, arrivals 136/136. -/
theorem cell8_arrivals :
    iter 136 795029266 = 1 ∧ iter 136 7155263393 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 795029266 ↔ P 7155263393 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 45, value 2127269. -/
theorem cell8_meet : iter 45 795029266 = iter 45 7155263393 := by
  decide +kernel
/-- Cell 9 at j = 2695: u = 675 + 2695*1024 = 2760355, B = 1589964562, arrivals 118/156. -/
theorem cell9_arrivals :
    iter 118 1589964562 = 1 ∧ iter 156 14309681057 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1589964562 ↔ P 14309681057 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 155, value 2. -/
theorem cell9_meet : iter 155 1589964562 = iter 155 14309681057 := by
  decide +kernel
/-- Cell 10 at j = 2695: u = 163 + 2695*2048 = 5519523, B = 3179245330, arrivals 149/203. -/
theorem cell10_arrivals :
    iter 149 3179245330 = 1 ∧ iter 203 28613207969 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3179245330 ↔ P 28613207969 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 202, value 2. -/
theorem cell10_meet : iter 202 3179245330 = iter 202 28613207969 := by
  decide +kernel
/-- Cell 11 at j = 2695: u = 1187 + 2695*4096 = 11039907, B = 6358986514, arrivals 223/120. -/
theorem cell11_arrivals :
    iter 223 6358986514 = 1 ∧ iter 120 57230878625 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6358986514 ↔ P 57230878625 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6358986514 ≠ iter k 57230878625 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2695: u = 7331 + 2695*8192 = 22084771, B = 12720828178, arrivals 121/121. -/
theorem cell12_arrivals :
    iter 121 12720828178 = 1 ∧ iter 121 114487453601 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12720828178 ↔ P 114487453601 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 54, value 48463193. -/
theorem cell12_meet : iter 54 12720828178 = iter 54 114487453601 := by
  decide +kernel
/-- Cell 13 at j = 2695: u = 3235 + 2695*16384 = 44158115, B = 25435074322, arrivals 141/244. -/
theorem cell13_arrivals :
    iter 141 25435074322 = 1 ∧ iter 244 228915668897 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25435074322 ↔ P 228915668897 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 25435074322 ≠ iter k 228915668897 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2695: u = 11427 + 2695*32768 = 88321187, B = 50873003794, arrivals 207/188. -/
theorem cell14_arrivals :
    iter 207 50873003794 = 1 ∧ iter 188 457857034145 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50873003794 ↔ P 457857034145 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 50873003794 ≠ iter k 457857034145 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2695: u = 27811 + 2695*131072 = 353266851, B = 203481706258, arrivals 144/144. -/
theorem cell16_arrivals :
    iter 144 203481706258 = 1 ∧ iter 144 1831335356321 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 203481706258 ↔ P 1831335356321 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 453203309. -/
theorem cell16_meet : iter 31 203481706258 = iter 31 1831335356321 := by
  decide +kernel
/-- Cell 17 at j = 2695: u = 224419 + 2695*262144 = 706702499, B = 407060639506, arrivals 145/286. -/
theorem cell17_arrivals :
    iter 145 407060639506 = 1 ∧ iter 286 3663545755553 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 407060639506 ↔ P 3663545755553 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 407060639506 ≠ iter k 3663545755553 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2695: u = 93347 + 2695*524288 = 1413049507, B = 813916516114, arrivals 268/157. -/
theorem cell18_arrivals :
    iter 268 813916516114 = 1 ∧ iter 157 7325248645025 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 813916516114 ↔ P 7325248645025 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 813916516114 ≠ iter k 7325248645025 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2695: u = 409824419 + 2695*452984832 = 1221203946659, B = 703413473275666, arrivals 281/292. -/
theorem cell28_arrivals :
    iter 281 703413473275666 = 1 ∧ iter 292 6330721259480993 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 703413473275666 ↔ P 6330721259480993 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 703413473275666 ≠ iter k 6330721259480993 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 2695: [0, 3, 4, 5, 7, 11, 13, 14, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3104722 ≠ iter k 27942497 ∧
    iter k 24843538 ≠ iter k 223591841 ∧
    iter k 49685266 ≠ iter k 447167393 ∧
    iter k 99350290 ≠ iter k 894152609 ∧
    iter k 397414162 ≠ iter k 3576727457 ∧
    iter k 6358986514 ≠ iter k 57230878625 ∧
    iter k 25435074322 ≠ iter k 228915668897 ∧
    iter k 50873003794 ≠ iter k 457857034145 ∧
    iter k 407060639506 ≠ iter k 3663545755553 ∧
    iter k 813916516114 ≠ iter k 7325248645025 ∧
    iter k 703413473275666 ≠ iter k 6330721259480993 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2695
