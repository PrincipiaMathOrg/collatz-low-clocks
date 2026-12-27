set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2163.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2163, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2163 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2163.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2163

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










/-- Cell 0 at j = 2163: u = 0 + 2163*2 = 4326, B = 2491858, arrivals 134/77. -/
theorem cell0_arrivals :
    iter 134 2491858 = 1 ∧ iter 77 22426721 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2491858 ↔ P 22426721 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2491858 ≠ iter k 22426721 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2163: u = 1 + 2163*4 = 8653, B = 4984210, arrivals 78/176. -/
theorem cell1_arrivals :
    iter 78 4984210 = 1 ∧ iter 176 44857889 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4984210 ↔ P 44857889 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 175, value 2. -/
theorem cell1_meet : iter 175 4984210 = iter 175 44857889 := by
  decide +kernel
/-- Cell 2 at j = 2163: u = 7 + 2163*8 = 17311, B = 9971218, arrivals 163/155. -/
theorem cell2_arrivals :
    iter 163 9971218 = 1 ∧ iter 155 89740961 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9971218 ↔ P 89740961 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 162, value 2. -/
theorem cell2_meet : iter 162 9971218 = iter 162 89740961 := by
  decide +kernel
/-- Cell 3 at j = 2163: u = 11 + 2163*16 = 34619, B = 19940626, arrivals 80/175. -/
theorem cell3_arrivals :
    iter 80 19940626 = 1 ∧ iter 175 179465633 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19940626 ↔ P 179465633 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 19940626 ≠ iter k 179465633 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2163: u = 19 + 2163*32 = 69235, B = 39879442, arrivals 95/127. -/
theorem cell4_arrivals :
    iter 95 39879442 = 1 ∧ iter 127 358914977 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39879442 ↔ P 358914977 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 126, value 2. -/
theorem cell4_meet : iter 126 39879442 = iter 126 358914977 := by
  decide +kernel
/-- Cell 5 at j = 2163: u = 3 + 2163*64 = 138435, B = 79738642, arrivals 139/177. -/
theorem cell5_arrivals :
    iter 139 79738642 = 1 ∧ iter 177 717647777 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79738642 ↔ P 717647777 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 176, value 2. -/
theorem cell5_meet : iter 176 79738642 = iter 176 717647777 := by
  decide +kernel
/-- Cell 6 at j = 2163: u = 99 + 2163*128 = 276963, B = 159530770, arrivals 167/129. -/
theorem cell6_arrivals :
    iter 167 159530770 = 1 ∧ iter 129 1435776929 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 159530770 ↔ P 1435776929 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 166, value 2. -/
theorem cell6_meet : iter 166 159530770 = iter 166 1435776929 := by
  decide +kernel
/-- Cell 7 at j = 2163: u = 35 + 2163*256 = 553763, B = 318967570, arrivals 130/130. -/
theorem cell7_arrivals :
    iter 130 318967570 = 1 ∧ iter 130 2870708129 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 318967570 ↔ P 2870708129 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 107773112. -/
theorem cell7_meet : iter 19 318967570 = iter 19 2870708129 := by
  decide +kernel
/-- Cell 8 at j = 2163: u = 419 + 2163*512 = 1107875, B = 638136082, arrivals 169/131. -/
theorem cell8_arrivals :
    iter 169 638136082 = 1 ∧ iter 131 5743224737 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 638136082 ↔ P 5743224737 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 168, value 2. -/
theorem cell8_meet : iter 168 638136082 = iter 168 5743224737 := by
  decide +kernel
/-- Cell 9 at j = 2163: u = 675 + 2163*1024 = 2215587, B = 1276178194, arrivals 162/219. -/
theorem cell9_arrivals :
    iter 162 1276178194 = 1 ∧ iter 219 11485603745 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1276178194 ↔ P 11485603745 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1276178194 ≠ iter k 11485603745 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2163: u = 163 + 2163*2048 = 4429987, B = 2551672594, arrivals 144/133. -/
theorem cell10_arrivals :
    iter 144 2551672594 = 1 ∧ iter 133 22965053345 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2551672594 ↔ P 22965053345 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2551672594 ≠ iter k 22965053345 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2163: u = 1187 + 2163*4096 = 8860835, B = 5103841042, arrivals 202/107. -/
theorem cell11_arrivals :
    iter 202 5103841042 = 1 ∧ iter 107 45934569377 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5103841042 ↔ P 45934569377 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5103841042 ≠ iter k 45934569377 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2163: u = 7331 + 2163*8192 = 17726627, B = 10210537234, arrivals 173/192. -/
theorem cell12_arrivals :
    iter 173 10210537234 = 1 ∧ iter 192 91894835105 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10210537234 ↔ P 91894835105 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10210537234 ≠ iter k 91894835105 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2163: u = 3235 + 2163*16384 = 35441827, B = 20414492434, arrivals 166/136. -/
theorem cell13_arrivals :
    iter 166 20414492434 = 1 ∧ iter 136 183730431905 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20414492434 ↔ P 183730431905 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 165, value 2. -/
theorem cell13_meet : iter 165 20414492434 = iter 165 183730431905 := by
  decide +kernel
/-- Cell 14 at j = 2163: u = 11427 + 2163*32768 = 70888611, B = 40831840018, arrivals 137/205. -/
theorem cell14_arrivals :
    iter 137 40831840018 = 1 ∧ iter 205 367486560161 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40831840018 ↔ P 367486560161 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 204, value 2. -/
theorem cell14_meet : iter 204 40831840018 = iter 204 367486560161 := by
  decide +kernel
/-- Cell 16 at j = 2163: u = 27811 + 2163*131072 = 283536547, B = 163317051154, arrivals 150/150. -/
theorem cell16_arrivals :
    iter 150 163317051154 = 1 ∧ iter 150 1469853460385 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 163317051154 ↔ P 1469853460385 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 1091240525. -/
theorem cell16_meet : iter 31 163317051154 = iter 31 1469853460385 := by
  decide +kernel
/-- Cell 17 at j = 2163: u = 224419 + 2163*262144 = 567241891, B = 326731329298, arrivals 178/108. -/
theorem cell17_arrivals :
    iter 178 326731329298 = 1 ∧ iter 108 2940581963681 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 326731329298 ↔ P 2940581963681 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 177, value 2. -/
theorem cell17_meet : iter 177 326731329298 = iter 177 2940581963681 := by
  decide +kernel
/-- Cell 18 at j = 2163: u = 93347 + 2163*524288 = 1134128291, B = 653257895698, arrivals 217/217. -/
theorem cell18_arrivals :
    iter 217 653257895698 = 1 ∧ iter 217 5879321061281 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 653257895698 ↔ P 5879321061281 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 96, value 219233. -/
theorem cell18_meet : iter 96 653257895698 = iter 96 5879321061281 := by
  decide +kernel
/-- Cell 28 at j = 2163: u = 409824419 + 2163*452984832 = 980216016035, B = 564604425236242, arrivals 203/198. -/
theorem cell28_arrivals :
    iter 203 564604425236242 = 1 ∧ iter 198 5081439827126177 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 564604425236242 ↔ P 5081439827126177 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 564604425236242 ≠ iter k 5081439827126177 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 2163: [0, 3, 9, 10, 11, 12, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2491858 ≠ iter k 22426721 ∧
    iter k 19940626 ≠ iter k 179465633 ∧
    iter k 1276178194 ≠ iter k 11485603745 ∧
    iter k 2551672594 ≠ iter k 22965053345 ∧
    iter k 5103841042 ≠ iter k 45934569377 ∧
    iter k 10210537234 ≠ iter k 91894835105 ∧
    iter k 564604425236242 ≠ iter k 5081439827126177 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2163
