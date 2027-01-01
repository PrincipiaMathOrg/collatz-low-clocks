set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 322.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 322, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 322 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 322.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ322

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










/-- Cell 0 at j = 322: u = 0 + 322*2 = 644, B = 371026, arrivals 63/117. -/
theorem cell0_arrivals :
    iter 63 371026 = 1 ∧ iter 117 3339233 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 371026 ↔ P 3339233 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 116, value 2. -/
theorem cell0_meet : iter 116 371026 = iter 116 3339233 := by
  decide +kernel
/-- Cell 1 at j = 322: u = 1 + 322*4 = 1289, B = 742546, arrivals 118/61. -/
theorem cell1_arrivals :
    iter 118 742546 = 1 ∧ iter 61 6682913 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 742546 ↔ P 6682913 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 742546 ≠ iter k 6682913 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 322: u = 7 + 322*8 = 2583, B = 1487890, arrivals 111/165. -/
theorem cell2_arrivals :
    iter 111 1487890 = 1 ∧ iter 165 13391009 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1487890 ↔ P 13391009 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 164, value 2. -/
theorem cell2_meet : iter 164 1487890 = iter 164 13391009 := by
  decide +kernel
/-- Cell 3 at j = 322: u = 11 + 322*16 = 5163, B = 2973970, arrivals 139/185. -/
theorem cell3_arrivals :
    iter 139 2973970 = 1 ∧ iter 185 26765729 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2973970 ↔ P 26765729 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 184, value 2. -/
theorem cell3_meet : iter 184 2973970 = iter 184 26765729 := by
  decide +kernel
/-- Cell 4 at j = 322: u = 19 + 322*32 = 10323, B = 5946130, arrivals 110/129. -/
theorem cell4_arrivals :
    iter 110 5946130 = 1 ∧ iter 129 53515169 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5946130 ↔ P 53515169 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 5946130 ≠ iter k 53515169 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 322: u = 3 + 322*64 = 20611, B = 11872018, arrivals 130/141. -/
theorem cell5_arrivals :
    iter 130 11872018 = 1 ∧ iter 141 106848161 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11872018 ↔ P 106848161 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 11872018 ≠ iter k 106848161 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 322: u = 99 + 322*128 = 41315, B = 23797522, arrivals 134/169. -/
theorem cell6_arrivals :
    iter 134 23797522 = 1 ∧ iter 169 214177697 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23797522 ↔ P 214177697 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 23797522 ≠ iter k 214177697 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 322: u = 35 + 322*256 = 82467, B = 47501074, arrivals 143/132. -/
theorem cell7_arrivals :
    iter 143 47501074 = 1 ∧ iter 132 427509665 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47501074 ↔ P 427509665 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 47501074 ≠ iter k 427509665 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 322: u = 419 + 322*512 = 165283, B = 95203090, arrivals 171/144. -/
theorem cell8_arrivals :
    iter 171 95203090 = 1 ∧ iter 144 856827809 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95203090 ↔ P 856827809 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 95203090 ≠ iter k 856827809 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 322: u = 675 + 322*1024 = 330403, B = 190312210, arrivals 118/145. -/
theorem cell9_arrivals :
    iter 118 190312210 = 1 ∧ iter 145 1712809889 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 190312210 ↔ P 1712809889 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 190312210 ≠ iter k 1712809889 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 322: u = 163 + 322*2048 = 659619, B = 379940626, arrivals 146/146. -/
theorem cell10_arrivals :
    iter 146 379940626 = 1 ∧ iter 146 3419465633 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 379940626 ↔ P 3419465633 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 63, value 2828. -/
theorem cell10_meet : iter 63 379940626 = iter 63 3419465633 := by
  decide +kernel
/-- Cell 11 at j = 322: u = 1187 + 322*4096 = 1320099, B = 760377106, arrivals 212/90. -/
theorem cell11_arrivals :
    iter 212 760377106 = 1 ∧ iter 90 6843393953 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 760377106 ↔ P 6843393953 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 211, value 2. -/
theorem cell11_meet : iter 211 760377106 = iter 211 6843393953 := by
  decide +kernel
/-- Cell 12 at j = 322: u = 7331 + 322*8192 = 2645155, B = 1523609362, arrivals 121/121. -/
theorem cell12_arrivals :
    iter 121 1523609362 = 1 ∧ iter 121 13712484257 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1523609362 ↔ P 13712484257 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 67, value 57395. -/
theorem cell12_meet : iter 67 1523609362 = iter 67 13712484257 := by
  decide +kernel
/-- Cell 13 at j = 322: u = 3235 + 322*16384 = 5278883, B = 3040636690, arrivals 122/122. -/
theorem cell13_arrivals :
    iter 122 3040636690 = 1 ∧ iter 122 27365730209 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3040636690 ↔ P 27365730209 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 59, value 40223. -/
theorem cell13_meet : iter 59 3040636690 = iter 59 27365730209 := by
  decide +kernel
/-- Cell 14 at j = 322: u = 11427 + 322*32768 = 10562723, B = 6084128530, arrivals 188/77. -/
theorem cell14_arrivals :
    iter 188 6084128530 = 1 ∧ iter 77 54757156769 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6084128530 ↔ P 54757156769 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 6084128530 ≠ iter k 54757156769 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 322: u = 27811 + 322*131072 = 42232995, B = 24326205202, arrivals 141/141. -/
theorem cell16_arrivals :
    iter 141 24326205202 = 1 ∧ iter 141 218935846817 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24326205202 ↔ P 218935846817 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 70, value 12728. -/
theorem cell16_meet : iter 70 24326205202 = iter 70 218935846817 := by
  decide +kernel
/-- Cell 17 at j = 322: u = 224419 + 322*262144 = 84634787, B = 48749637394, arrivals 126/191. -/
theorem cell17_arrivals :
    iter 126 48749637394 = 1 ∧ iter 191 438746736545 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48749637394 ↔ P 438746736545 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 48749637394 ≠ iter k 438746736545 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 322: u = 93347 + 322*524288 = 168914083, B = 97294511890, arrivals 181/192. -/
theorem cell18_arrivals :
    iter 181 97294511890 = 1 ∧ iter 192 875650607009 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97294511890 ↔ P 875650607009 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 97294511890 ≠ iter k 875650607009 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 322: u = 409824419 + 322*452984832 = 146270940323, B = 84252061626130, arrivals 186/213. -/
theorem cell28_arrivals :
    iter 186 84252061626130 = 1 ∧ iter 213 758268554635169 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84252061626130 ↔ P 758268554635169 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 84252061626130 ≠ iter k 758268554635169 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 322: [1, 4, 5, 6, 7, 8, 9, 14, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 742546 ≠ iter k 6682913 ∧
    iter k 5946130 ≠ iter k 53515169 ∧
    iter k 11872018 ≠ iter k 106848161 ∧
    iter k 23797522 ≠ iter k 214177697 ∧
    iter k 47501074 ≠ iter k 427509665 ∧
    iter k 95203090 ≠ iter k 856827809 ∧
    iter k 190312210 ≠ iter k 1712809889 ∧
    iter k 6084128530 ≠ iter k 54757156769 ∧
    iter k 48749637394 ≠ iter k 438746736545 ∧
    iter k 97294511890 ≠ iter k 875650607009 ∧
    iter k 84252061626130 ≠ iter k 758268554635169 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ322
