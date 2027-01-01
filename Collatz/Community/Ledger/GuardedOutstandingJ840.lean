set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 840.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 840, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 840 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 840.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ840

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










/-- Cell 0 at j = 840: u = 0 + 840*2 = 1680, B = 967762, arrivals 120/85. -/
theorem cell0_arrivals :
    iter 120 967762 = 1 ∧ iter 85 8709857 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 967762 ↔ P 8709857 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 967762 ≠ iter k 8709857 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 840: u = 1 + 840*4 = 3361, B = 1936018, arrivals 83/121. -/
theorem cell1_arrivals :
    iter 83 1936018 = 1 ∧ iter 121 17424161 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1936018 ↔ P 17424161 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 120, value 2. -/
theorem cell1_meet : iter 120 1936018 = iter 120 17424161 := by
  decide +kernel
/-- Cell 2 at j = 840: u = 7 + 840*8 = 6727, B = 3874834, arrivals 103/187. -/
theorem cell2_arrivals :
    iter 103 3874834 = 1 ∧ iter 187 34873505 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3874834 ↔ P 34873505 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 186, value 2. -/
theorem cell2_meet : iter 186 3874834 = iter 186 34873505 := by
  decide +kernel
/-- Cell 3 at j = 840: u = 11 + 840*16 = 13451, B = 7747858, arrivals 77/150. -/
theorem cell3_arrivals :
    iter 77 7747858 = 1 ∧ iter 150 69730721 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7747858 ↔ P 69730721 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 7747858 ≠ iter k 69730721 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 840: u = 19 + 840*32 = 26899, B = 15493906, arrivals 78/151. -/
theorem cell4_arrivals :
    iter 78 15493906 = 1 ∧ iter 151 139445153 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15493906 ↔ P 139445153 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 15493906 ≠ iter k 139445153 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 840: u = 3 + 840*64 = 53763, B = 30967570, arrivals 90/152. -/
theorem cell5_arrivals :
    iter 90 30967570 = 1 ∧ iter 152 278708129 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30967570 ↔ P 278708129 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 151, value 2. -/
theorem cell5_meet : iter 151 30967570 = iter 151 278708129 := by
  decide +kernel
/-- Cell 6 at j = 840: u = 99 + 840*128 = 107619, B = 61988626, arrivals 191/191. -/
theorem cell6_arrivals :
    iter 191 61988626 = 1 ∧ iter 191 557897633 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61988626 ↔ P 557897633 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 50, value 3778589. -/
theorem cell6_meet : iter 50 61988626 = iter 50 557897633 := by
  decide +kernel
/-- Cell 7 at j = 840: u = 35 + 840*256 = 215075, B = 123883282, arrivals 146/146. -/
theorem cell7_arrivals :
    iter 146 123883282 = 1 ∧ iter 146 1114949537 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123883282 ↔ P 1114949537 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 12402317. -/
theorem cell7_meet : iter 16 123883282 = iter 16 1114949537 := by
  decide +kernel
/-- Cell 8 at j = 840: u = 419 + 840*512 = 430499, B = 247967506, arrivals 128/128. -/
theorem cell8_arrivals :
    iter 128 247967506 = 1 ∧ iter 128 2231707553 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 247967506 ↔ P 2231707553 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 18618563. -/
theorem cell8_meet : iter 18 247967506 = iter 18 2231707553 := by
  decide +kernel
/-- Cell 9 at j = 840: u = 675 + 840*1024 = 860835, B = 495841042, arrivals 94/94. -/
theorem cell9_arrivals :
    iter 94 495841042 = 1 ∧ iter 94 4462569377 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 495841042 ↔ P 4462569377 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 49, value 248762. -/
theorem cell9_meet : iter 49 495841042 = iter 49 4462569377 := by
  decide +kernel
/-- Cell 10 at j = 840: u = 163 + 840*2048 = 1720483, B = 990998290, arrivals 130/92. -/
theorem cell10_arrivals :
    iter 130 990998290 = 1 ∧ iter 92 8918984609 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 990998290 ↔ P 8918984609 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 129, value 2. -/
theorem cell10_meet : iter 129 990998290 = iter 129 8918984609 := by
  decide +kernel
/-- Cell 11 at j = 840: u = 1187 + 840*4096 = 3441827, B = 1982492434, arrivals 131/85. -/
theorem cell11_arrivals :
    iter 131 1982492434 = 1 ∧ iter 85 17842431905 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1982492434 ↔ P 17842431905 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 130, value 2. -/
theorem cell11_meet : iter 130 1982492434 = iter 130 17842431905 := by
  decide +kernel
/-- Cell 12 at j = 840: u = 7331 + 840*8192 = 6888611, B = 3967840018, arrivals 189/197. -/
theorem cell12_arrivals :
    iter 189 3967840018 = 1 ∧ iter 197 35710560161 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3967840018 ↔ P 35710560161 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 196, value 2. -/
theorem cell12_meet : iter 196 3967840018 = iter 196 35710560161 := by
  decide +kernel
/-- Cell 13 at j = 840: u = 3235 + 840*16384 = 13765795, B = 7929098002, arrivals 98/358. -/
theorem cell13_arrivals :
    iter 98 7929098002 = 1 ∧ iter 358 71361882017 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7929098002 ↔ P 71361882017 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 357, value 2. -/
theorem cell13_meet : iter 357 7929098002 = iter 357 71361882017 := by
  decide +kernel
/-- Cell 14 at j = 840: u = 11427 + 840*32768 = 27536547, B = 15861051154, arrivals 96/96. -/
theorem cell14_arrivals :
    iter 96 15861051154 = 1 ∧ iter 96 142749460385 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15861051154 ↔ P 142749460385 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 29, value 47101898. -/
theorem cell14_meet : iter 29 15861051154 = iter 29 142749460385 := by
  decide +kernel
/-- Cell 16 at j = 840: u = 27811 + 840*131072 = 110128291, B = 63433895698, arrivals 136/163. -/
theorem cell16_arrivals :
    iter 136 63433895698 = 1 ∧ iter 163 570905061281 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63433895698 ↔ P 570905061281 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 63433895698 ≠ iter k 570905061281 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 840: u = 224419 + 840*262144 = 220425379, B = 126965018386, arrivals 156/156. -/
theorem cell17_arrivals :
    iter 156 126965018386 = 1 ∧ iter 156 1142685165473 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126965018386 ↔ P 1142685165473 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 62, value 153047333. -/
theorem cell17_meet : iter 62 126965018386 = iter 62 1142685165473 := by
  decide +kernel
/-- Cell 18 at j = 840: u = 93347 + 840*524288 = 440495267, B = 253725273874, arrivals 287/138. -/
theorem cell18_arrivals :
    iter 287 253725273874 = 1 ∧ iter 138 2283527464865 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 253725273874 ↔ P 2283527464865 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 253725273874 ≠ iter k 2283527464865 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 840: u = 409824419 + 840*452984832 = 380917083299, B = 219408239980306, arrivals 162/162. -/
theorem cell28_arrivals :
    iter 162 219408239980306 = 1 ∧ iter 162 1974674159822753 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 219408239980306 ↔ P 1974674159822753 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 37, value 68720002976. -/
theorem cell28_meet : iter 37 219408239980306 = iter 37 1974674159822753 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 840: [0, 3, 4, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 967762 ≠ iter k 8709857 ∧
    iter k 7747858 ≠ iter k 69730721 ∧
    iter k 15493906 ≠ iter k 139445153 ∧
    iter k 63433895698 ≠ iter k 570905061281 ∧
    iter k 253725273874 ≠ iter k 2283527464865 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ840
