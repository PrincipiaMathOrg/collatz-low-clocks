set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1117.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1117, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1117 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1117.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1117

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










/-- Cell 0 at j = 1117: u = 0 + 1117*2 = 2234, B = 1286866, arrivals 76/122. -/
theorem cell0_arrivals :
    iter 76 1286866 = 1 ∧ iter 122 11581793 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1286866 ↔ P 11581793 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 121, value 2. -/
theorem cell0_meet : iter 121 1286866 = iter 121 11581793 := by
  decide +kernel
/-- Cell 1 at j = 1117: u = 1 + 1117*4 = 4469, B = 2574226, arrivals 53/123. -/
theorem cell1_arrivals :
    iter 53 2574226 = 1 ∧ iter 123 23168033 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2574226 ↔ P 23168033 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 122, value 2. -/
theorem cell1_meet : iter 122 2574226 = iter 122 23168033 := by
  decide +kernel
/-- Cell 2 at j = 1117: u = 7 + 1117*8 = 8943, B = 5151250, arrivals 105/135. -/
theorem cell2_arrivals :
    iter 105 5151250 = 1 ∧ iter 135 46361249 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5151250 ↔ P 46361249 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 134, value 2. -/
theorem cell2_meet : iter 134 5151250 = iter 134 46361249 := by
  decide +kernel
/-- Cell 3 at j = 1117: u = 11 + 1117*16 = 17883, B = 10300690, arrivals 144/144. -/
theorem cell3_arrivals :
    iter 144 10300690 = 1 ∧ iter 144 92706209 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10300690 ↔ P 92706209 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 31, value 206480. -/
theorem cell3_meet : iter 31 10300690 = iter 31 92706209 := by
  decide +kernel
/-- Cell 4 at j = 1117: u = 19 + 1117*32 = 35763, B = 20599570, arrivals 118/88. -/
theorem cell4_arrivals :
    iter 118 20599570 = 1 ∧ iter 88 185396129 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20599570 ↔ P 185396129 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 117, value 2. -/
theorem cell4_meet : iter 117 20599570 = iter 117 185396129 := by
  decide +kernel
/-- Cell 5 at j = 1117: u = 3 + 1117*64 = 71491, B = 41178898, arrivals 127/89. -/
theorem cell5_arrivals :
    iter 127 41178898 = 1 ∧ iter 89 370610081 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41178898 ↔ P 370610081 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 126, value 2. -/
theorem cell5_meet : iter 126 41178898 = iter 126 370610081 := by
  decide +kernel
/-- Cell 6 at j = 1117: u = 99 + 1117*128 = 143075, B = 82411282, arrivals 139/155. -/
theorem cell6_arrivals :
    iter 139 82411282 = 1 ∧ iter 155 741701537 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82411282 ↔ P 741701537 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 154, value 2. -/
theorem cell6_meet : iter 154 82411282 = iter 154 741701537 := by
  decide +kernel
/-- Cell 7 at j = 1117: u = 35 + 1117*256 = 285987, B = 164728594, arrivals 129/83. -/
theorem cell7_arrivals :
    iter 129 164728594 = 1 ∧ iter 83 1482557345 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 164728594 ↔ P 1482557345 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 128, value 2. -/
theorem cell7_meet : iter 128 164728594 = iter 128 1482557345 := by
  decide +kernel
/-- Cell 8 at j = 1117: u = 419 + 1117*512 = 572323, B = 329658130, arrivals 92/130. -/
theorem cell8_arrivals :
    iter 92 329658130 = 1 ∧ iter 130 2966923169 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 329658130 ↔ P 2966923169 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 129, value 2. -/
theorem cell8_meet : iter 129 329658130 = iter 129 2966923169 := by
  decide +kernel
/-- Cell 9 at j = 1117: u = 675 + 1117*1024 = 1144483, B = 659222290, arrivals 161/169. -/
theorem cell9_arrivals :
    iter 161 659222290 = 1 ∧ iter 169 5933000609 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 659222290 ↔ P 5933000609 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 168, value 2. -/
theorem cell9_meet : iter 168 659222290 = iter 168 5933000609 := by
  decide +kernel
/-- Cell 10 at j = 1117: u = 163 + 1117*2048 = 2287779, B = 1317760786, arrivals 189/132. -/
theorem cell10_arrivals :
    iter 189 1317760786 = 1 ∧ iter 132 11859847073 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1317760786 ↔ P 11859847073 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1317760786 ≠ iter k 11859847073 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1117: u = 1187 + 1117*4096 = 4576419, B = 2636017426, arrivals 171/133. -/
theorem cell11_arrivals :
    iter 171 2636017426 = 1 ∧ iter 133 23724156833 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2636017426 ↔ P 23724156833 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 170, value 2. -/
theorem cell11_meet : iter 170 2636017426 = iter 170 23724156833 := by
  decide +kernel
/-- Cell 12 at j = 1117: u = 7331 + 1117*8192 = 9157795, B = 5274890002, arrivals 161/161. -/
theorem cell12_arrivals :
    iter 161 5274890002 = 1 ∧ iter 161 47474010017 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5274890002 ↔ P 47474010017 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 119, value 1010. -/
theorem cell12_meet : iter 119 5274890002 = iter 119 47474010017 := by
  decide +kernel
/-- Cell 13 at j = 1117: u = 3235 + 1117*16384 = 18304163, B = 10543197970, arrivals 97/97. -/
theorem cell13_arrivals :
    iter 97 10543197970 = 1 ∧ iter 97 94888781729 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10543197970 ↔ P 94888781729 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 42, value 8358680. -/
theorem cell13_meet : iter 42 10543197970 = iter 42 94888781729 := by
  decide +kernel
/-- Cell 14 at j = 1117: u = 11427 + 1117*32768 = 36613283, B = 21089251090, arrivals 120/185. -/
theorem cell14_arrivals :
    iter 120 21089251090 = 1 ∧ iter 185 189803259809 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21089251090 ↔ P 189803259809 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 21089251090 ≠ iter k 189803259809 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1117: u = 27811 + 1117*131072 = 146435235, B = 84346695442, arrivals 138/138. -/
theorem cell16_arrivals :
    iter 138 84346695442 = 1 ∧ iter 138 759120258977 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84346695442 ↔ P 759120258977 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 88, value 3314. -/
theorem cell16_meet : iter 88 84346695442 = iter 88 759120258977 := by
  decide +kernel
/-- Cell 17 at j = 1117: u = 224419 + 1117*262144 = 293039267, B = 168790617874, arrivals 158/166. -/
theorem cell17_arrivals :
    iter 158 168790617874 = 1 ∧ iter 166 1519115560865 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 168790617874 ↔ P 1519115560865 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 165, value 2. -/
theorem cell17_meet : iter 165 168790617874 = iter 165 1519115560865 := by
  decide +kernel
/-- Cell 18 at j = 1117: u = 93347 + 1117*524288 = 585723043, B = 337376472850, arrivals 140/281. -/
theorem cell18_arrivals :
    iter 140 337376472850 = 1 ∧ iter 281 3036388255649 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 337376472850 ↔ P 3036388255649 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 337376472850 ≠ iter k 3036388255649 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1117: u = 409824419 + 1117*452984832 = 506393881763, B = 291682875895570, arrivals 145/145. -/
theorem cell28_arrivals :
    iter 145 291682875895570 = 1 ∧ iter 145 2625145883060129 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 291682875895570 ↔ P 2625145883060129 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 50, value 8129779265. -/
theorem cell28_meet : iter 50 291682875895570 = iter 50 2625145883060129 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 1117: [10, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1317760786 ≠ iter k 11859847073 ∧
    iter k 21089251090 ≠ iter k 189803259809 ∧
    iter k 337376472850 ≠ iter k 3036388255649 :=
  ⟨cell10_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1117
