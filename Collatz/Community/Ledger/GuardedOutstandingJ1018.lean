set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1018.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1018, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1018 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1018.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1018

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










/-- Cell 0 at j = 1018: u = 0 + 1018*2 = 2036, B = 1172818, arrivals 71/125. -/
theorem cell0_arrivals :
    iter 71 1172818 = 1 ∧ iter 125 10555361 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1172818 ↔ P 10555361 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 124, value 2. -/
theorem cell0_meet : iter 124 1172818 = iter 124 10555361 := by
  decide +kernel
/-- Cell 1 at j = 1018: u = 1 + 1018*4 = 4073, B = 2346130, arrivals 115/115. -/
theorem cell1_arrivals :
    iter 115 2346130 = 1 ∧ iter 115 21115169 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2346130 ↔ P 21115169 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 18, value 176159. -/
theorem cell1_meet : iter 18 2346130 = iter 18 21115169 := by
  decide +kernel
/-- Cell 2 at j = 1018: u = 7 + 1018*8 = 8151, B = 4695058, arrivals 127/108. -/
theorem cell2_arrivals :
    iter 127 4695058 = 1 ∧ iter 108 42255521 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4695058 ↔ P 42255521 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4695058 ≠ iter k 42255521 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1018: u = 11 + 1018*16 = 16299, B = 9388306, arrivals 117/117. -/
theorem cell3_arrivals :
    iter 117 9388306 = 1 ∧ iter 117 84494753 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9388306 ↔ P 84494753 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 28, value 501842. -/
theorem cell3_meet : iter 28 9388306 = iter 28 84494753 := by
  decide +kernel
/-- Cell 4 at j = 1018: u = 19 + 1018*32 = 32595, B = 18774802, arrivals 110/129. -/
theorem cell4_arrivals :
    iter 110 18774802 = 1 ∧ iter 129 168973217 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18774802 ↔ P 168973217 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 18774802 ≠ iter k 168973217 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1018: u = 3 + 1018*64 = 65155, B = 37529362, arrivals 73/149. -/
theorem cell5_arrivals :
    iter 73 37529362 = 1 ∧ iter 149 337764257 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37529362 ↔ P 337764257 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 148, value 2. -/
theorem cell5_meet : iter 148 37529362 = iter 148 337764257 := by
  decide +kernel
/-- Cell 6 at j = 1018: u = 99 + 1018*128 = 130403, B = 75112210, arrivals 158/74. -/
theorem cell6_arrivals :
    iter 158 75112210 = 1 ∧ iter 74 676009889 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75112210 ↔ P 676009889 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 157, value 2. -/
theorem cell6_meet : iter 157 75112210 = iter 157 676009889 := by
  decide +kernel
/-- Cell 7 at j = 1018: u = 35 + 1018*256 = 260643, B = 150130450, arrivals 78/78. -/
theorem cell7_arrivals :
    iter 78 150130450 = 1 ∧ iter 78 1351174049 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150130450 ↔ P 1351174049 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 61, value 497. -/
theorem cell7_meet : iter 61 150130450 = iter 61 1351174049 := by
  decide +kernel
/-- Cell 8 at j = 1018: u = 419 + 1018*512 = 521635, B = 300461842, arrivals 114/114. -/
theorem cell8_arrivals :
    iter 114 300461842 = 1 ∧ iter 114 2704156577 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 300461842 ↔ P 2704156577 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 114210425. -/
theorem cell8_meet : iter 22 300461842 = iter 22 2704156577 := by
  decide +kernel
/-- Cell 9 at j = 1018: u = 675 + 1018*1024 = 1043107, B = 600829714, arrivals 172/172. -/
theorem cell9_arrivals :
    iter 172 600829714 = 1 ∧ iter 172 5407467425 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 600829714 ↔ P 5407467425 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 41, value 77167019. -/
theorem cell9_meet : iter 41 600829714 = iter 41 5407467425 := by
  decide +kernel
/-- Cell 10 at j = 1018: u = 163 + 1018*2048 = 2085027, B = 1200975634, arrivals 81/154. -/
theorem cell10_arrivals :
    iter 81 1200975634 = 1 ∧ iter 154 10808780705 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1200975634 ↔ P 10808780705 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1200975634 ≠ iter k 10808780705 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1018: u = 1187 + 1018*4096 = 4170915, B = 2402447122, arrivals 125/220. -/
theorem cell11_arrivals :
    iter 125 2402447122 = 1 ∧ iter 220 21622024097 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2402447122 ↔ P 21622024097 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2402447122 ≠ iter k 21622024097 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1018: u = 7331 + 1018*8192 = 8346787, B = 4807749394, arrivals 80/164. -/
theorem cell12_arrivals :
    iter 80 4807749394 = 1 ∧ iter 164 43269744545 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4807749394 ↔ P 43269744545 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 163, value 2. -/
theorem cell12_meet : iter 163 4807749394 = iter 163 43269744545 := by
  decide +kernel
/-- Cell 13 at j = 1018: u = 3235 + 1018*16384 = 16682147, B = 9608916754, arrivals 157/157. -/
theorem cell13_arrivals :
    iter 157 9608916754 = 1 ∧ iter 157 86480250785 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9608916754 ↔ P 86480250785 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 62, value 428996. -/
theorem cell13_meet : iter 62 9608916754 = iter 62 86480250785 := by
  decide +kernel
/-- Cell 14 at j = 1018: u = 11427 + 1018*32768 = 33369251, B = 19220688658, arrivals 147/131. -/
theorem cell14_arrivals :
    iter 147 19220688658 = 1 ∧ iter 131 172986197921 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19220688658 ↔ P 172986197921 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 146, value 2. -/
theorem cell14_meet : iter 146 19220688658 = iter 146 172986197921 := by
  decide +kernel
/-- Cell 16 at j = 1018: u = 27811 + 1018*131072 = 133459107, B = 76872445714, arrivals 214/217. -/
theorem cell16_arrivals :
    iter 214 76872445714 = 1 ∧ iter 217 691852011425 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76872445714 ↔ P 691852011425 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 76872445714 ≠ iter k 691852011425 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1018: u = 224419 + 1018*262144 = 267087011, B = 153842118418, arrivals 215/272. -/
theorem cell17_arrivals :
    iter 215 153842118418 = 1 ∧ iter 272 1384579065761 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153842118418 ↔ P 1384579065761 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 153842118418 ≠ iter k 1384579065761 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1018: u = 93347 + 1018*524288 = 533818531, B = 307479473938, arrivals 219/135. -/
theorem cell18_arrivals :
    iter 219 307479473938 = 1 ∧ iter 135 2767315265441 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 307479473938 ↔ P 2767315265441 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 218, value 2. -/
theorem cell18_meet : iter 218 307479473938 = iter 218 2767315265441 := by
  decide +kernel
/-- Cell 28 at j = 1018: u = 409824419 + 1018*452984832 = 461548383395, B = 265851868835602, arrivals 232/232. -/
theorem cell28_arrivals :
    iter 232 265851868835602 = 1 ∧ iter 232 2392666819520417 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 265851868835602 ↔ P 2392666819520417 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 57, value 4689025424. -/
theorem cell28_meet : iter 57 265851868835602 = iter 57 2392666819520417 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1018: [2, 4, 10, 11, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4695058 ≠ iter k 42255521 ∧
    iter k 18774802 ≠ iter k 168973217 ∧
    iter k 1200975634 ≠ iter k 10808780705 ∧
    iter k 2402447122 ≠ iter k 21622024097 ∧
    iter k 76872445714 ≠ iter k 691852011425 ∧
    iter k 153842118418 ≠ iter k 1384579065761 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell10_never_meet k, cell11_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1018
