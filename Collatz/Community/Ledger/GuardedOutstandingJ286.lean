set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 286.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 286, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 286 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 286.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ286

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










/-- Cell 0 at j = 286: u = 0 + 286*2 = 572, B = 329554, arrivals 120/82. -/
theorem cell0_arrivals :
    iter 120 329554 = 1 ∧ iter 82 2965985 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 329554 ↔ P 2965985 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 119, value 2. -/
theorem cell0_meet : iter 119 329554 = iter 119 2965985 := by
  decide +kernel
/-- Cell 1 at j = 286: u = 1 + 286*4 = 1145, B = 659602, arrivals 67/67. -/
theorem cell1_arrivals :
    iter 67 659602 = 1 ∧ iter 67 5936417 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 659602 ↔ P 5936417 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 26, value 15671. -/
theorem cell1_meet : iter 26 659602 = iter 26 5936417 := by
  decide +kernel
/-- Cell 2 at j = 286: u = 7 + 286*8 = 2295, B = 1322002, arrivals 114/141. -/
theorem cell2_arrivals :
    iter 114 1322002 = 1 ∧ iter 141 11898017 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1322002 ↔ P 11898017 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1322002 ≠ iter k 11898017 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 286: u = 11 + 286*16 = 4587, B = 2642194, arrivals 112/142. -/
theorem cell3_arrivals :
    iter 112 2642194 = 1 ∧ iter 142 23779745 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2642194 ↔ P 23779745 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 141, value 2. -/
theorem cell3_meet : iter 141 2642194 = iter 141 23779745 := by
  decide +kernel
/-- Cell 4 at j = 286: u = 19 + 286*32 = 9171, B = 5282578, arrivals 143/124. -/
theorem cell4_arrivals :
    iter 143 5282578 = 1 ∧ iter 124 47543201 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5282578 ↔ P 47543201 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 5282578 ≠ iter k 47543201 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 286: u = 3 + 286*64 = 18307, B = 10544914, arrivals 87/87. -/
theorem cell5_arrivals :
    iter 87 10544914 = 1 ∧ iter 87 94904225 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10544914 ↔ P 94904225 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 27, value 375779. -/
theorem cell5_meet : iter 27 10544914 = iter 27 94904225 := by
  decide +kernel
/-- Cell 6 at j = 286: u = 99 + 286*128 = 36707, B = 21143314, arrivals 134/134. -/
theorem cell6_arrivals :
    iter 134 21143314 = 1 ∧ iter 134 190289825 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21143314 ↔ P 190289825 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 83, value 19379. -/
theorem cell6_meet : iter 83 21143314 = iter 83 190289825 := by
  decide +kernel
/-- Cell 7 at j = 286: u = 35 + 286*256 = 73251, B = 42192658, arrivals 70/100. -/
theorem cell7_arrivals :
    iter 70 42192658 = 1 ∧ iter 100 379733921 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42192658 ↔ P 379733921 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 99, value 2. -/
theorem cell7_meet : iter 99 42192658 = iter 99 379733921 := by
  decide +kernel
/-- Cell 8 at j = 286: u = 419 + 286*512 = 146851, B = 84586258, arrivals 185/185. -/
theorem cell8_arrivals :
    iter 185 84586258 = 1 ∧ iter 185 761276321 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84586258 ↔ P 761276321 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 9526700. -/
theorem cell8_meet : iter 19 84586258 = iter 19 761276321 := by
  decide +kernel
/-- Cell 9 at j = 286: u = 675 + 286*1024 = 293539, B = 169078546, arrivals 72/156. -/
theorem cell9_arrivals :
    iter 72 169078546 = 1 ∧ iter 156 1521706913 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 169078546 ↔ P 1521706913 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 155, value 2. -/
theorem cell9_meet : iter 155 169078546 = iter 155 1521706913 := by
  decide +kernel
/-- Cell 10 at j = 286: u = 163 + 286*2048 = 585891, B = 337473298, arrivals 122/106. -/
theorem cell10_arrivals :
    iter 122 337473298 = 1 ∧ iter 106 3037259681 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 337473298 ↔ P 3037259681 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 121, value 2. -/
theorem cell10_meet : iter 121 337473298 = iter 121 3037259681 := by
  decide +kernel
/-- Cell 11 at j = 286: u = 1187 + 286*4096 = 1172643, B = 675442450, arrivals 123/123. -/
theorem cell11_arrivals :
    iter 123 675442450 = 1 ∧ iter 123 6078982049 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 675442450 ↔ P 6078982049 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 28, value 12035000. -/
theorem cell11_meet : iter 28 675442450 = iter 28 6078982049 := by
  decide +kernel
/-- Cell 12 at j = 286: u = 7331 + 286*8192 = 2350243, B = 1353740050, arrivals 94/94. -/
theorem cell12_arrivals :
    iter 94 1353740050 = 1 ∧ iter 94 12183660449 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1353740050 ↔ P 12183660449 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 36, value 848000. -/
theorem cell12_meet : iter 36 1353740050 = iter 36 12183660449 := by
  decide +kernel
/-- Cell 13 at j = 286: u = 3235 + 286*16384 = 4689059, B = 2700898066, arrivals 152/217. -/
theorem cell13_arrivals :
    iter 152 2700898066 = 1 ∧ iter 217 24308082593 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2700898066 ↔ P 24308082593 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 2700898066 ≠ iter k 24308082593 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 286: u = 11427 + 286*32768 = 9383075, B = 5404651282, arrivals 110/126. -/
theorem cell14_arrivals :
    iter 110 5404651282 = 1 ∧ iter 126 48641861537 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5404651282 ↔ P 48641861537 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 125, value 2. -/
theorem cell14_meet : iter 125 5404651282 = iter 125 48641861537 := by
  decide +kernel
/-- Cell 16 at j = 286: u = 27811 + 286*131072 = 37514403, B = 21608296210, arrivals 201/128. -/
theorem cell16_arrivals :
    iter 201 21608296210 = 1 ∧ iter 128 194474665889 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21608296210 ↔ P 194474665889 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 21608296210 ≠ iter k 194474665889 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 286: u = 224419 + 286*262144 = 75197603, B = 43313819410, arrivals 80/148. -/
theorem cell17_arrivals :
    iter 80 43313819410 = 1 ∧ iter 148 389824374689 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43313819410 ↔ P 389824374689 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 147, value 2. -/
theorem cell17_meet : iter 147 43313819410 = iter 147 389824374689 := by
  decide +kernel
/-- Cell 18 at j = 286: u = 93347 + 286*524288 = 150039715, B = 86422875922, arrivals 211/287. -/
theorem cell18_arrivals :
    iter 211 86422875922 = 1 ∧ iter 287 777805883297 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86422875922 ↔ P 777805883297 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 286, value 2. -/
theorem cell18_meet : iter 286 86422875922 = iter 286 777805883297 := by
  decide +kernel
/-- Cell 28 at j = 286: u = 409824419 + 286*452984832 = 129963486371, B = 74858968149778, arrivals 135/265. -/
theorem cell28_arrivals :
    iter 135 74858968149778 = 1 ∧ iter 265 673730713348001 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74858968149778 ↔ P 673730713348001 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 264, value 2. -/
theorem cell28_meet : iter 264 74858968149778 = iter 264 673730713348001 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 286: [2, 4, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1322002 ≠ iter k 11898017 ∧
    iter k 5282578 ≠ iter k 47543201 ∧
    iter k 2700898066 ≠ iter k 24308082593 ∧
    iter k 21608296210 ≠ iter k 194474665889 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ286
