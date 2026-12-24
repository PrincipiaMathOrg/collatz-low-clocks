set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1310.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1310, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1310 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1310.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1310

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










/-- Cell 0 at j = 1310: u = 0 + 1310*2 = 2620, B = 1509202, arrivals 146/119. -/
theorem cell0_arrivals :
    iter 146 1509202 = 1 ∧ iter 119 13582817 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1509202 ↔ P 13582817 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1509202 ≠ iter k 13582817 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1310: u = 1 + 1310*4 = 5241, B = 3018898, arrivals 93/63. -/
theorem cell1_arrivals :
    iter 93 3018898 = 1 ∧ iter 63 27170081 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3018898 ↔ P 27170081 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 92, value 2. -/
theorem cell1_meet : iter 92 3018898 = iter 92 27170081 := by
  decide +kernel
/-- Cell 2 at j = 1310: u = 7 + 1310*8 = 10487, B = 6040594, arrivals 67/167. -/
theorem cell2_arrivals :
    iter 67 6040594 = 1 ∧ iter 167 54365345 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6040594 ↔ P 54365345 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 166, value 2. -/
theorem cell2_meet : iter 166 6040594 = iter 166 54365345 := by
  decide +kernel
/-- Cell 3 at j = 1310: u = 11 + 1310*16 = 20971, B = 12079378, arrivals 141/176. -/
theorem cell3_arrivals :
    iter 141 12079378 = 1 ∧ iter 176 108714401 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12079378 ↔ P 108714401 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 12079378 ≠ iter k 108714401 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1310: u = 19 + 1310*32 = 41939, B = 24156946, arrivals 66/123. -/
theorem cell4_arrivals :
    iter 66 24156946 = 1 ∧ iter 123 217412513 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24156946 ↔ P 217412513 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 24156946 ≠ iter k 217412513 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1310: u = 3 + 1310*64 = 83843, B = 48293650, arrivals 94/170. -/
theorem cell5_arrivals :
    iter 94 48293650 = 1 ∧ iter 170 434642849 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48293650 ↔ P 434642849 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 169, value 2. -/
theorem cell5_meet : iter 169 48293650 = iter 169 434642849 := by
  decide +kernel
/-- Cell 6 at j = 1310: u = 99 + 1310*128 = 167779, B = 96640786, arrivals 190/190. -/
theorem cell6_arrivals :
    iter 190 96640786 = 1 ∧ iter 190 869767073 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96640786 ↔ P 869767073 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 38, value 11032868. -/
theorem cell6_meet : iter 38 96640786 = iter 38 869767073 := by
  decide +kernel
/-- Cell 7 at j = 1310: u = 35 + 1310*256 = 335395, B = 193187602, arrivals 99/96. -/
theorem cell7_arrivals :
    iter 99 193187602 = 1 ∧ iter 96 1738688417 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 193187602 ↔ P 1738688417 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 193187602 ≠ iter k 1738688417 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1310: u = 419 + 1310*512 = 671139, B = 386576146, arrivals 116/116. -/
theorem cell8_arrivals :
    iter 116 386576146 = 1 ∧ iter 116 3479185313 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 386576146 ↔ P 3479185313 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 43538924. -/
theorem cell8_meet : iter 19 386576146 = iter 19 3479185313 := by
  decide +kernel
/-- Cell 9 at j = 1310: u = 675 + 1310*1024 = 1342115, B = 773058322, arrivals 71/155. -/
theorem cell9_arrivals :
    iter 71 773058322 = 1 ∧ iter 155 6957524897 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 773058322 ↔ P 6957524897 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 154, value 2. -/
theorem cell9_meet : iter 154 773058322 = iter 154 6957524897 := by
  decide +kernel
/-- Cell 10 at j = 1310: u = 163 + 1310*2048 = 2683043, B = 1545432850, arrivals 129/175. -/
theorem cell10_arrivals :
    iter 129 1545432850 = 1 ∧ iter 175 13908895649 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1545432850 ↔ P 13908895649 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 174, value 2. -/
theorem cell10_meet : iter 174 1545432850 = iter 174 13908895649 := by
  decide +kernel
/-- Cell 11 at j = 1310: u = 1187 + 1310*4096 = 5366947, B = 3091361554, arrivals 122/122. -/
theorem cell11_arrivals :
    iter 122 3091361554 = 1 ∧ iter 122 27822253985 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3091361554 ↔ P 27822253985 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 28, value 55081721. -/
theorem cell11_meet : iter 28 3091361554 = iter 28 27822253985 := by
  decide +kernel
/-- Cell 12 at j = 1310: u = 7331 + 1310*8192 = 10738851, B = 6185578258, arrivals 158/150. -/
theorem cell12_arrivals :
    iter 158 6185578258 = 1 ∧ iter 150 55670204321 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6185578258 ↔ P 55670204321 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 157, value 2. -/
theorem cell12_meet : iter 157 6185578258 = iter 157 55670204321 := by
  decide +kernel
/-- Cell 13 at j = 1310: u = 3235 + 1310*16384 = 21466275, B = 12364574482, arrivals 216/262. -/
theorem cell13_arrivals :
    iter 216 12364574482 = 1 ∧ iter 262 111281170337 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12364574482 ↔ P 111281170337 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 261, value 2. -/
theorem cell13_meet : iter 261 12364574482 = iter 261 111281170337 := by
  decide +kernel
/-- Cell 14 at j = 1310: u = 11427 + 1310*32768 = 42937507, B = 24732004114, arrivals 125/125. -/
theorem cell14_arrivals :
    iter 125 24732004114 = 1 ∧ iter 125 222588037025 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24732004114 ↔ P 222588037025 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 59, value 981488. -/
theorem cell14_meet : iter 59 24732004114 = iter 59 222588037025 := by
  decide +kernel
/-- Cell 16 at j = 1310: u = 27811 + 1310*131072 = 171732131, B = 98917707538, arrivals 127/265. -/
theorem cell16_arrivals :
    iter 127 98917707538 = 1 ∧ iter 265 890259367841 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98917707538 ↔ P 890259367841 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 264, value 2. -/
theorem cell16_meet : iter 264 98917707538 = iter 264 890259367841 := by
  decide +kernel
/-- Cell 17 at j = 1310: u = 224419 + 1310*262144 = 343633059, B = 197932642066, arrivals 82/220. -/
theorem cell17_arrivals :
    iter 82 197932642066 = 1 ∧ iter 220 1781393778593 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 197932642066 ↔ P 1781393778593 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 219, value 2. -/
theorem cell17_meet : iter 219 197932642066 = iter 219 1781393778593 := by
  decide +kernel
/-- Cell 18 at j = 1310: u = 93347 + 1310*524288 = 686910627, B = 395660521234, arrivals 221/164. -/
theorem cell18_arrivals :
    iter 221 395660521234 = 1 ∧ iter 164 3560944691105 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 395660521234 ↔ P 3560944691105 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 395660521234 ≠ iter k 3560944691105 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1310: u = 409824419 + 1310*452984832 = 593819954339, B = 342040293699346, arrivals 199/196. -/
theorem cell28_arrivals :
    iter 199 342040293699346 = 1 ∧ iter 196 3078362643294113 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 342040293699346 ↔ P 3078362643294113 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 342040293699346 ≠ iter k 3078362643294113 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 1310: [0, 3, 4, 7, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1509202 ≠ iter k 13582817 ∧
    iter k 12079378 ≠ iter k 108714401 ∧
    iter k 24156946 ≠ iter k 217412513 ∧
    iter k 193187602 ≠ iter k 1738688417 ∧
    iter k 395660521234 ≠ iter k 3560944691105 ∧
    iter k 342040293699346 ≠ iter k 3078362643294113 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell7_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1310
