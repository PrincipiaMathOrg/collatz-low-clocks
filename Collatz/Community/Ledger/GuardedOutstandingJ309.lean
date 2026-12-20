set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 309.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 309, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 309 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 309.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ309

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










/-- Cell 0 at j = 309: u = 0 + 309*2 = 618, B = 356050, arrivals 52/66. -/
theorem cell0_arrivals :
    iter 52 356050 = 1 ∧ iter 66 3204449 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 356050 ↔ P 3204449 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 65, value 2. -/
theorem cell0_meet : iter 65 356050 = iter 65 3204449 := by
  decide +kernel
/-- Cell 1 at j = 309: u = 1 + 309*4 = 1237, B = 712594, arrivals 83/99. -/
theorem cell1_arrivals :
    iter 83 712594 = 1 ∧ iter 99 6413345 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 712594 ↔ P 6413345 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 98, value 2. -/
theorem cell1_meet : iter 98 712594 = iter 98 6413345 := by
  decide +kernel
/-- Cell 2 at j = 309: u = 7 + 309*8 = 2479, B = 1427986, arrivals 92/100. -/
theorem cell2_arrivals :
    iter 92 1427986 = 1 ∧ iter 100 12851873 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1427986 ↔ P 12851873 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 99, value 2. -/
theorem cell2_meet : iter 99 1427986 = iter 99 12851873 := by
  decide +kernel
/-- Cell 3 at j = 309: u = 11 + 309*16 = 4955, B = 2854162, arrivals 101/85. -/
theorem cell3_arrivals :
    iter 101 2854162 = 1 ∧ iter 85 25687457 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2854162 ↔ P 25687457 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 100, value 2. -/
theorem cell3_meet : iter 100 2854162 = iter 100 25687457 := by
  decide +kernel
/-- Cell 4 at j = 309: u = 19 + 309*32 = 9907, B = 5706514, arrivals 132/167. -/
theorem cell4_arrivals :
    iter 132 5706514 = 1 ∧ iter 167 51358625 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5706514 ↔ P 51358625 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 5706514 ≠ iter k 51358625 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 309: u = 3 + 309*64 = 19779, B = 11392786, arrivals 76/141. -/
theorem cell5_arrivals :
    iter 76 11392786 = 1 ∧ iter 141 102535073 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11392786 ↔ P 102535073 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 11392786 ≠ iter k 102535073 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 309: u = 99 + 309*128 = 39651, B = 22839058, arrivals 180/72. -/
theorem cell6_arrivals :
    iter 180 22839058 = 1 ∧ iter 72 205551521 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22839058 ↔ P 205551521 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 179, value 2. -/
theorem cell6_meet : iter 179 22839058 = iter 179 205551521 := by
  decide +kernel
/-- Cell 7 at j = 309: u = 35 + 309*256 = 79139, B = 45584146, arrivals 127/73. -/
theorem cell7_arrivals :
    iter 127 45584146 = 1 ∧ iter 73 410257313 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45584146 ↔ P 410257313 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 126, value 2. -/
theorem cell7_meet : iter 126 45584146 = iter 126 410257313 := by
  decide +kernel
/-- Cell 8 at j = 309: u = 419 + 309*512 = 158627, B = 91369234, arrivals 74/74. -/
theorem cell8_arrivals :
    iter 74 91369234 = 1 ∧ iter 74 822323105 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91369234 ↔ P 822323105 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 24, value 8682734. -/
theorem cell8_meet : iter 24 91369234 = iter 24 822323105 := by
  decide +kernel
/-- Cell 9 at j = 309: u = 675 + 309*1024 = 317091, B = 182644498, arrivals 107/107. -/
theorem cell9_arrivals :
    iter 107 182644498 = 1 ∧ iter 107 1643800481 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 182644498 ↔ P 1643800481 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 60, value 10874. -/
theorem cell9_meet : iter 60 182644498 = iter 60 1643800481 := by
  decide +kernel
/-- Cell 10 at j = 309: u = 163 + 309*2048 = 632995, B = 364605202, arrivals 111/127. -/
theorem cell10_arrivals :
    iter 111 364605202 = 1 ∧ iter 127 3281446817 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 364605202 ↔ P 3281446817 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 126, value 2. -/
theorem cell10_meet : iter 126 364605202 = iter 126 3281446817 := by
  decide +kernel
/-- Cell 11 at j = 309: u = 1187 + 309*4096 = 1266851, B = 729706258, arrivals 109/109. -/
theorem cell11_arrivals :
    iter 109 729706258 = 1 ∧ iter 109 6567356321 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 729706258 ↔ P 6567356321 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 90, value 65. -/
theorem cell11_meet : iter 90 729706258 = iter 90 6567356321 := by
  decide +kernel
/-- Cell 12 at j = 309: u = 7331 + 309*8192 = 2538659, B = 1462267666, arrivals 110/132. -/
theorem cell12_arrivals :
    iter 110 1462267666 = 1 ∧ iter 132 13160408993 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1462267666 ↔ P 13160408993 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 131, value 2. -/
theorem cell12_meet : iter 131 1462267666 = iter 131 13160408993 := by
  decide +kernel
/-- Cell 13 at j = 309: u = 3235 + 309*16384 = 5065891, B = 2917953298, arrivals 111/168. -/
theorem cell13_arrivals :
    iter 111 2917953298 = 1 ∧ iter 168 26261579681 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2917953298 ↔ P 26261579681 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 2917953298 ≠ iter k 26261579681 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 309: u = 11427 + 309*32768 = 10136739, B = 5838761746, arrivals 188/188. -/
theorem cell14_arrivals :
    iter 188 5838761746 = 1 ∧ iter 188 52548855713 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5838761746 ↔ P 52548855713 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 46, value 632724797. -/
theorem cell14_meet : iter 46 5838761746 = iter 46 52548855713 := by
  decide +kernel
/-- Cell 16 at j = 309: u = 27811 + 309*131072 = 40529059, B = 23344738066, arrivals 171/171. -/
theorem cell16_arrivals :
    iter 171 23344738066 = 1 ∧ iter 171 210102642593 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23344738066 ↔ P 210102642593 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 75, value 10307. -/
theorem cell16_meet : iter 75 23344738066 = iter 75 210102642593 := by
  decide +kernel
/-- Cell 17 at j = 309: u = 224419 + 309*262144 = 81226915, B = 46786703122, arrivals 115/183. -/
theorem cell17_arrivals :
    iter 115 46786703122 = 1 ∧ iter 183 421080328097 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46786703122 ↔ P 421080328097 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 182, value 2. -/
theorem cell17_meet : iter 182 46786703122 = iter 182 421080328097 := by
  decide +kernel
/-- Cell 18 at j = 309: u = 93347 + 309*524288 = 162098339, B = 93368643346, arrivals 108/168. -/
theorem cell18_arrivals :
    iter 108 93368643346 = 1 ∧ iter 168 840317790113 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93368643346 ↔ P 840317790113 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 167, value 2. -/
theorem cell18_meet : iter 167 93368643346 = iter 167 840317790113 := by
  decide +kernel
/-- Cell 28 at j = 309: u = 409824419 + 309*452984832 = 140382137507, B = 80860111204114, arrivals 159/159. -/
theorem cell28_arrivals :
    iter 159 80860111204114 = 1 ∧ iter 159 727741000837025 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80860111204114 ↔ P 727741000837025 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 43, value 32053068758. -/
theorem cell28_meet : iter 43 80860111204114 = iter 43 727741000837025 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 309: [4, 5, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5706514 ≠ iter k 51358625 ∧
    iter k 11392786 ≠ iter k 102535073 ∧
    iter k 2917953298 ≠ iter k 26261579681 :=
  ⟨cell4_never_meet k, cell5_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ309
