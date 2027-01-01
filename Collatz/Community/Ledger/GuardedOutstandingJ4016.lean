set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4016.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4016, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4016 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4016.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4016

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










/-- Cell 0 at j = 4016: u = 0 + 4016*2 = 8032, B = 4626514, arrivals 108/154. -/
theorem cell0_arrivals :
    iter 108 4626514 = 1 ∧ iter 154 41638625 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4626514 ↔ P 41638625 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 153, value 2. -/
theorem cell0_meet : iter 153 4626514 = iter 153 41638625 := by
  decide +kernel
/-- Cell 1 at j = 4016: u = 1 + 4016*4 = 16065, B = 9253522, arrivals 74/93. -/
theorem cell1_arrivals :
    iter 74 9253522 = 1 ∧ iter 93 83281697 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9253522 ↔ P 83281697 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9253522 ≠ iter k 83281697 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4016: u = 7 + 4016*8 = 32135, B = 18509842, arrivals 129/148. -/
theorem cell2_arrivals :
    iter 129 18509842 = 1 ∧ iter 148 166588577 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18509842 ↔ P 166588577 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18509842 ≠ iter k 166588577 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4016: u = 11 + 4016*16 = 64267, B = 37017874, arrivals 149/157. -/
theorem cell3_arrivals :
    iter 149 37017874 = 1 ∧ iter 157 333160865 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37017874 ↔ P 333160865 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 156, value 2. -/
theorem cell3_meet : iter 156 37017874 = iter 156 333160865 := by
  decide +kernel
/-- Cell 4 at j = 4016: u = 19 + 4016*32 = 128531, B = 74033938, arrivals 131/126. -/
theorem cell4_arrivals :
    iter 131 74033938 = 1 ∧ iter 126 666305441 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74033938 ↔ P 666305441 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 74033938 ≠ iter k 666305441 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4016: u = 3 + 4016*64 = 257027, B = 148047634, arrivals 113/143. -/
theorem cell5_arrivals :
    iter 113 148047634 = 1 ∧ iter 143 1332428705 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148047634 ↔ P 1332428705 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 142, value 2. -/
theorem cell5_meet : iter 142 148047634 = iter 142 1332428705 := by
  decide +kernel
/-- Cell 6 at j = 4016: u = 99 + 4016*128 = 514147, B = 296148754, arrivals 98/98. -/
theorem cell6_arrivals :
    iter 98 296148754 = 1 ∧ iter 98 2665338785 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 296148754 ↔ P 2665338785 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 23, value 18761825. -/
theorem cell6_meet : iter 23 296148754 = iter 23 2665338785 := by
  decide +kernel
/-- Cell 7 at j = 4016: u = 35 + 4016*256 = 1028131, B = 592203538, arrivals 115/115. -/
theorem cell7_arrivals :
    iter 115 592203538 = 1 ∧ iter 115 5329831841 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 592203538 ↔ P 5329831841 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 59287223. -/
theorem cell7_meet : iter 16 592203538 = iter 16 5329831841 := by
  decide +kernel
/-- Cell 8 at j = 4016: u = 419 + 4016*512 = 2056611, B = 1184608018, arrivals 100/100. -/
theorem cell8_arrivals :
    iter 100 1184608018 = 1 ∧ iter 100 10661472161 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1184608018 ↔ P 10661472161 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 88945922. -/
theorem cell8_meet : iter 18 1184608018 = iter 18 10661472161 := by
  decide +kernel
/-- Cell 9 at j = 4016: u = 675 + 4016*1024 = 4113059, B = 2369122066, arrivals 101/163. -/
theorem cell9_arrivals :
    iter 101 2369122066 = 1 ∧ iter 163 21322098593 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2369122066 ↔ P 21322098593 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 162, value 2. -/
theorem cell9_meet : iter 162 2369122066 = iter 162 21322098593 := by
  decide +kernel
/-- Cell 10 at j = 4016: u = 163 + 4016*2048 = 8224931, B = 4737560338, arrivals 175/132. -/
theorem cell10_arrivals :
    iter 175 4737560338 = 1 ∧ iter 132 42638043041 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4737560338 ↔ P 42638043041 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4737560338 ≠ iter k 42638043041 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4016: u = 1187 + 4016*4096 = 16450723, B = 9475616530, arrivals 103/103. -/
theorem cell11_arrivals :
    iter 103 9475616530 = 1 ∧ iter 103 85280548769 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9475616530 ↔ P 85280548769 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 82, value 2648. -/
theorem cell11_meet : iter 82 9475616530 = iter 82 85280548769 := by
  decide +kernel
/-- Cell 12 at j = 4016: u = 7331 + 4016*8192 = 32906403, B = 18954088210, arrivals 104/158. -/
theorem cell12_arrivals :
    iter 104 18954088210 = 1 ∧ iter 158 170586793889 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18954088210 ↔ P 170586793889 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 157, value 2. -/
theorem cell12_meet : iter 157 18954088210 = iter 157 170586793889 := by
  decide +kernel
/-- Cell 13 at j = 4016: u = 3235 + 4016*16384 = 65801379, B = 37901594386, arrivals 135/151. -/
theorem cell13_arrivals :
    iter 135 37901594386 = 1 ∧ iter 151 341114349473 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37901594386 ↔ P 341114349473 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 150, value 2. -/
theorem cell13_meet : iter 150 37901594386 = iter 150 341114349473 := by
  decide +kernel
/-- Cell 14 at j = 4016: u = 11427 + 4016*32768 = 131607715, B = 75806043922, arrivals 206/206. -/
theorem cell14_arrivals :
    iter 206 75806043922 = 1 ∧ iter 206 682254395297 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75806043922 ↔ P 682254395297 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 32, value 253257779. -/
theorem cell14_meet : iter 32 75806043922 = iter 32 682254395297 := by
  decide +kernel
/-- Cell 16 at j = 4016: u = 27811 + 4016*131072 = 526412963, B = 303213866770, arrivals 108/265. -/
theorem cell16_arrivals :
    iter 108 303213866770 = 1 ∧ iter 265 2728924800929 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 303213866770 ↔ P 2728924800929 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 303213866770 ≠ iter k 2728924800929 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4016: u = 224419 + 4016*262144 = 1052994723, B = 606524960530, arrivals 163/109. -/
theorem cell17_arrivals :
    iter 163 606524960530 = 1 ∧ iter 109 5458724644769 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 606524960530 ↔ P 5458724644769 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 162, value 2. -/
theorem cell17_meet : iter 162 606524960530 = iter 162 5458724644769 := by
  decide +kernel
/-- Cell 18 at j = 4016: u = 93347 + 4016*524288 = 2105633955, B = 1212845158162, arrivals 110/107. -/
theorem cell18_arrivals :
    iter 110 1212845158162 = 1 ∧ iter 107 10915606423457 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1212845158162 ↔ P 10915606423457 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1212845158162 ≠ iter k 10915606423457 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4016: u = 409824419 + 4016*452984832 = 1819596909731, B = 1048087820005138, arrivals 161/226. -/
theorem cell28_arrivals :
    iter 161 1048087820005138 = 1 ∧ iter 226 9432790380046241 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1048087820005138 ↔ P 9432790380046241 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1048087820005138 ≠ iter k 9432790380046241 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 4016: [1, 2, 4, 10, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9253522 ≠ iter k 83281697 ∧
    iter k 18509842 ≠ iter k 166588577 ∧
    iter k 74033938 ≠ iter k 666305441 ∧
    iter k 4737560338 ≠ iter k 42638043041 ∧
    iter k 303213866770 ≠ iter k 2728924800929 ∧
    iter k 1212845158162 ≠ iter k 10915606423457 ∧
    iter k 1048087820005138 ≠ iter k 9432790380046241 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell10_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ4016
