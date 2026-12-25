set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2122.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2122, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2122 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2122.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2122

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










/-- Cell 0 at j = 2122: u = 0 + 2122*2 = 4244, B = 2444626, arrivals 115/172. -/
theorem cell0_arrivals :
    iter 115 2444626 = 1 ∧ iter 172 22001633 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2444626 ↔ P 22001633 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2444626 ≠ iter k 22001633 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2122: u = 1 + 2122*4 = 8489, B = 4889746, arrivals 143/70. -/
theorem cell1_arrivals :
    iter 143 4889746 = 1 ∧ iter 70 44007713 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4889746 ↔ P 44007713 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4889746 ≠ iter k 44007713 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2122: u = 7 + 2122*8 = 16983, B = 9782290, arrivals 136/117. -/
theorem cell2_arrivals :
    iter 136 9782290 = 1 ∧ iter 117 88040609 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9782290 ↔ P 88040609 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9782290 ≠ iter k 88040609 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2122: u = 11 + 2122*16 = 33963, B = 19562770, arrivals 137/137. -/
theorem cell3_arrivals :
    iter 137 19562770 = 1 ∧ iter 137 176064929 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19562770 ↔ P 176064929 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 45, value 52346. -/
theorem cell3_meet : iter 45 19562770 = iter 45 176064929 := by
  decide +kernel
/-- Cell 4 at j = 2122: u = 19 + 2122*32 = 67923, B = 39123730, arrivals 176/157. -/
theorem cell4_arrivals :
    iter 176 39123730 = 1 ∧ iter 157 352113569 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39123730 ↔ P 352113569 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 39123730 ≠ iter k 352113569 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2122: u = 3 + 2122*64 = 135811, B = 78227218, arrivals 82/120. -/
theorem cell5_arrivals :
    iter 82 78227218 = 1 ∧ iter 120 704044961 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78227218 ↔ P 704044961 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 119, value 2. -/
theorem cell5_meet : iter 119 78227218 = iter 119 704044961 := by
  decide +kernel
/-- Cell 6 at j = 2122: u = 99 + 2122*128 = 271715, B = 156507922, arrivals 151/151. -/
theorem cell6_arrivals :
    iter 151 156507922 = 1 ∧ iter 151 1408571297 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 156507922 ↔ P 1408571297 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 25, value 22309202. -/
theorem cell6_meet : iter 25 156507922 = iter 25 1408571297 := by
  decide +kernel
/-- Cell 7 at j = 2122: u = 35 + 2122*256 = 543267, B = 312921874, arrivals 133/133. -/
theorem cell7_arrivals :
    iter 133 312921874 = 1 ∧ iter 133 2816296865 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 312921874 ↔ P 2816296865 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 70, value 4421. -/
theorem cell7_meet : iter 70 312921874 = iter 70 2816296865 := by
  decide +kernel
/-- Cell 8 at j = 2122: u = 419 + 2122*512 = 1086883, B = 626044690, arrivals 85/161. -/
theorem cell8_arrivals :
    iter 85 626044690 = 1 ∧ iter 161 5634402209 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 626044690 ↔ P 5634402209 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 160, value 2. -/
theorem cell8_meet : iter 160 626044690 = iter 160 5634402209 := by
  decide +kernel
/-- Cell 9 at j = 2122: u = 675 + 2122*1024 = 2173603, B = 1251995410, arrivals 151/124. -/
theorem cell9_arrivals :
    iter 151 1251995410 = 1 ∧ iter 124 11267958689 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1251995410 ↔ P 11267958689 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1251995410 ≠ iter k 11267958689 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2122: u = 163 + 2122*2048 = 4346019, B = 2503307026, arrivals 144/125. -/
theorem cell10_arrivals :
    iter 144 2503307026 = 1 ∧ iter 125 22529763233 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2503307026 ↔ P 22529763233 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2503307026 ≠ iter k 22529763233 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2122: u = 1187 + 2122*4096 = 8692899, B = 5007109906, arrivals 156/164. -/
theorem cell11_arrivals :
    iter 156 5007109906 = 1 ∧ iter 164 45063989153 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5007109906 ↔ P 45063989153 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 163, value 2. -/
theorem cell11_meet : iter 163 5007109906 = iter 163 45063989153 := by
  decide +kernel
/-- Cell 12 at j = 2122: u = 7331 + 2122*8192 = 17390755, B = 10017074962, arrivals 127/127. -/
theorem cell12_arrivals :
    iter 127 10017074962 = 1 ∧ iter 127 90153674657 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10017074962 ↔ P 90153674657 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 98, value 2522. -/
theorem cell12_meet : iter 98 10017074962 = iter 98 90153674657 := by
  decide +kernel
/-- Cell 13 at j = 2122: u = 3235 + 2122*16384 = 34770083, B = 20027567890, arrivals 147/239. -/
theorem cell13_arrivals :
    iter 147 20027567890 = 1 ∧ iter 239 180248111009 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20027567890 ↔ P 180248111009 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 238, value 2. -/
theorem cell13_meet : iter 238 20027567890 = iter 238 180248111009 := by
  decide +kernel
/-- Cell 14 at j = 2122: u = 11427 + 2122*32768 = 69545123, B = 40057990930, arrivals 240/156. -/
theorem cell14_arrivals :
    iter 240 40057990930 = 1 ∧ iter 156 360521918369 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40057990930 ↔ P 360521918369 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 239, value 2. -/
theorem cell14_meet : iter 239 40057990930 = iter 239 360521918369 := by
  decide +kernel
/-- Cell 16 at j = 2122: u = 27811 + 2122*131072 = 278162595, B = 160221654802, arrivals 158/158. -/
theorem cell16_arrivals :
    iter 158 160221654802 = 1 ∧ iter 158 1441994893217 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 160221654802 ↔ P 1441994893217 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 113, value 2693. -/
theorem cell16_meet : iter 113 160221654802 = iter 113 1441994893217 := by
  decide +kernel
/-- Cell 17 at j = 2122: u = 224419 + 2122*262144 = 556493987, B = 320540536594, arrivals 216/132. -/
theorem cell17_arrivals :
    iter 216 320540536594 = 1 ∧ iter 132 2884864829345 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 320540536594 ↔ P 2884864829345 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 215, value 2. -/
theorem cell17_meet : iter 215 320540536594 = iter 215 2884864829345 := by
  decide +kernel
/-- Cell 18 at j = 2122: u = 93347 + 2122*524288 = 1112632483, B = 640876310290, arrivals 160/163. -/
theorem cell18_arrivals :
    iter 160 640876310290 = 1 ∧ iter 163 5767886792609 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 640876310290 ↔ P 5767886792609 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 640876310290 ≠ iter k 5767886792609 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2122: u = 409824419 + 2122*452984832 = 961643637923, B = 553906735443730, arrivals 168/306. -/
theorem cell28_arrivals :
    iter 168 553906735443730 = 1 ∧ iter 306 4985160618993569 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 553906735443730 ↔ P 4985160618993569 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 305, value 2. -/
theorem cell28_meet : iter 305 553906735443730 = iter 305 4985160618993569 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2122: [0, 1, 2, 4, 9, 10, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2444626 ≠ iter k 22001633 ∧
    iter k 4889746 ≠ iter k 44007713 ∧
    iter k 9782290 ≠ iter k 88040609 ∧
    iter k 39123730 ≠ iter k 352113569 ∧
    iter k 1251995410 ≠ iter k 11267958689 ∧
    iter k 2503307026 ≠ iter k 22529763233 ∧
    iter k 640876310290 ≠ iter k 5767886792609 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2122
