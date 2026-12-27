set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3077.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3077, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3077 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3077.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3077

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










/-- Cell 0 at j = 3077: u = 0 + 3077*2 = 6154, B = 3544786, arrivals 106/163. -/
theorem cell0_arrivals :
    iter 106 3544786 = 1 ∧ iter 163 31903073 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3544786 ↔ P 31903073 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3544786 ≠ iter k 31903073 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3077: u = 1 + 3077*4 = 12309, B = 7090066, arrivals 61/107. -/
theorem cell1_arrivals :
    iter 61 7090066 = 1 ∧ iter 107 63810593 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7090066 ↔ P 63810593 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 106, value 2. -/
theorem cell1_meet : iter 106 7090066 = iter 106 63810593 := by
  decide +kernel
/-- Cell 2 at j = 3077: u = 7 + 3077*8 = 24623, B = 14182930, arrivals 84/100. -/
theorem cell2_arrivals :
    iter 84 14182930 = 1 ∧ iter 100 127646369 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14182930 ↔ P 127646369 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 99, value 2. -/
theorem cell2_meet : iter 99 14182930 = iter 99 127646369 := by
  decide +kernel
/-- Cell 3 at j = 3077: u = 11 + 3077*16 = 49243, B = 28364050, arrivals 147/147. -/
theorem cell3_arrivals :
    iter 147 28364050 = 1 ∧ iter 147 255276449 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28364050 ↔ P 255276449 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 79, value 1712. -/
theorem cell3_meet : iter 79 28364050 = iter 79 255276449 := by
  decide +kernel
/-- Cell 4 at j = 3077: u = 19 + 3077*32 = 98483, B = 56726290, arrivals 148/148. -/
theorem cell4_arrivals :
    iter 148 56726290 = 1 ∧ iter 148 510536609 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56726290 ↔ P 510536609 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 43, value 607133. -/
theorem cell4_meet : iter 43 56726290 = iter 43 510536609 := by
  decide +kernel
/-- Cell 5 at j = 3077: u = 3 + 3077*64 = 196931, B = 113432338, arrivals 171/87. -/
theorem cell5_arrivals :
    iter 171 113432338 = 1 ∧ iter 87 1020891041 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113432338 ↔ P 1020891041 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 170, value 2. -/
theorem cell5_meet : iter 170 113432338 = iter 170 1020891041 := by
  decide +kernel
/-- Cell 6 at j = 3077: u = 99 + 3077*128 = 393955, B = 226918162, arrivals 234/177. -/
theorem cell6_arrivals :
    iter 234 226918162 = 1 ∧ iter 177 2042263457 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 226918162 ↔ P 2042263457 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 226918162 ≠ iter k 2042263457 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3077: u = 35 + 3077*256 = 787747, B = 453742354, arrivals 173/151. -/
theorem cell7_arrivals :
    iter 173 453742354 = 1 ∧ iter 151 4083681185 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 453742354 ↔ P 4083681185 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 172, value 2. -/
theorem cell7_meet : iter 172 453742354 = iter 172 4083681185 := by
  decide +kernel
/-- Cell 8 at j = 3077: u = 419 + 3077*512 = 1575843, B = 907685650, arrivals 106/106. -/
theorem cell8_arrivals :
    iter 106 907685650 = 1 ∧ iter 106 8169170849 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 907685650 ↔ P 8169170849 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 36, value 568586. -/
theorem cell8_meet : iter 36 907685650 = iter 36 8169170849 := by
  decide +kernel
/-- Cell 9 at j = 3077: u = 675 + 3077*1024 = 3151523, B = 1815277330, arrivals 172/172. -/
theorem cell9_arrivals :
    iter 172 1815277330 = 1 ∧ iter 172 16337495969 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1815277330 ↔ P 16337495969 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 105, value 2603. -/
theorem cell9_meet : iter 105 1815277330 = iter 105 16337495969 := by
  decide +kernel
/-- Cell 10 at j = 3077: u = 163 + 3077*2048 = 6301859, B = 3629870866, arrivals 176/176. -/
theorem cell10_arrivals :
    iter 176 3629870866 = 1 ∧ iter 176 32668837793 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3629870866 ↔ P 32668837793 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 87, value 69302. -/
theorem cell10_meet : iter 87 3629870866 = iter 87 32668837793 := by
  decide +kernel
/-- Cell 11 at j = 3077: u = 1187 + 3077*4096 = 12604579, B = 7260237586, arrivals 182/155. -/
theorem cell11_arrivals :
    iter 182 7260237586 = 1 ∧ iter 155 65342138273 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7260237586 ↔ P 65342138273 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7260237586 ≠ iter k 65342138273 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3077: u = 7331 + 3077*8192 = 25214115, B = 14523330322, arrivals 110/240. -/
theorem cell12_arrivals :
    iter 110 14523330322 = 1 ∧ iter 240 130709972897 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14523330322 ↔ P 130709972897 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 239, value 2. -/
theorem cell12_meet : iter 239 14523330322 = iter 239 130709972897 := by
  decide +kernel
/-- Cell 13 at j = 3077: u = 3235 + 3077*16384 = 50416803, B = 29040078610, arrivals 100/130. -/
theorem cell13_arrivals :
    iter 100 29040078610 = 1 ∧ iter 130 261360707489 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29040078610 ↔ P 261360707489 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 129, value 2. -/
theorem cell13_meet : iter 129 29040078610 = iter 129 261360707489 := by
  decide +kernel
/-- Cell 14 at j = 3077: u = 11427 + 3077*32768 = 100838563, B = 58083012370, arrivals 250/185. -/
theorem cell14_arrivals :
    iter 250 58083012370 = 1 ∧ iter 185 522747111329 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58083012370 ↔ P 522747111329 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 58083012370 ≠ iter k 522747111329 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3077: u = 27811 + 3077*131072 = 403336355, B = 232321740562, arrivals 122/187. -/
theorem cell16_arrivals :
    iter 122 232321740562 = 1 ∧ iter 187 2090895665057 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 232321740562 ↔ P 2090895665057 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 232321740562 ≠ iter k 2090895665057 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3077: u = 224419 + 3077*262144 = 806841507, B = 464740708114, arrivals 115/183. -/
theorem cell17_arrivals :
    iter 115 464740708114 = 1 ∧ iter 183 4182666373025 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 464740708114 ↔ P 4182666373025 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 182, value 2. -/
theorem cell17_meet : iter 182 464740708114 = iter 182 4182666373025 := by
  decide +kernel
/-- Cell 18 at j = 3077: u = 93347 + 3077*524288 = 1613327523, B = 929276653330, arrivals 246/181. -/
theorem cell18_arrivals :
    iter 246 929276653330 = 1 ∧ iter 181 8363489879969 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 929276653330 ↔ P 8363489879969 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 929276653330 ≠ iter k 8363489879969 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3077: u = 409824419 + 3077*452984832 = 1394244152483, B = 803084631830290, arrivals 232/232. -/
theorem cell28_arrivals :
    iter 232 803084631830290 = 1 ∧ iter 232 7227761686472609 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 803084631830290 ↔ P 7227761686472609 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 43, value 106114648853. -/
theorem cell28_meet : iter 43 803084631830290 = iter 43 7227761686472609 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3077: [0, 6, 11, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3544786 ≠ iter k 31903073 ∧
    iter k 226918162 ≠ iter k 2042263457 ∧
    iter k 7260237586 ≠ iter k 65342138273 ∧
    iter k 58083012370 ≠ iter k 522747111329 ∧
    iter k 232321740562 ≠ iter k 2090895665057 ∧
    iter k 929276653330 ≠ iter k 8363489879969 :=
  ⟨cell0_never_meet k, cell6_never_meet k, cell11_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3077
