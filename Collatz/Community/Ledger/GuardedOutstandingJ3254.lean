set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3254.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3254, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3254 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3254.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3254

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










/-- Cell 0 at j = 3254: u = 0 + 3254*2 = 6508, B = 3748690, arrivals 106/122. -/
theorem cell0_arrivals :
    iter 106 3748690 = 1 ∧ iter 122 33738209 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3748690 ↔ P 33738209 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 121, value 2. -/
theorem cell0_meet : iter 121 3748690 = iter 121 33738209 := by
  decide +kernel
/-- Cell 1 at j = 3254: u = 1 + 3254*4 = 13017, B = 7497874, arrivals 180/180. -/
theorem cell1_arrivals :
    iter 180 7497874 = 1 ∧ iter 180 67480865 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7497874 ↔ P 67480865 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 87, value 34787. -/
theorem cell1_meet : iter 87 7497874 = iter 87 67480865 := by
  decide +kernel
/-- Cell 2 at j = 3254: u = 7 + 3254*8 = 26039, B = 14998546, arrivals 108/181. -/
theorem cell2_arrivals :
    iter 108 14998546 = 1 ∧ iter 181 134986913 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14998546 ↔ P 134986913 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14998546 ≠ iter k 134986913 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3254: u = 11 + 3254*16 = 52075, B = 29995282, arrivals 82/82. -/
theorem cell3_arrivals :
    iter 82 29995282 = 1 ∧ iter 82 269957537 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29995282 ↔ P 269957537 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 69, value 848. -/
theorem cell3_meet : iter 69 29995282 = iter 69 269957537 := by
  decide +kernel
/-- Cell 4 at j = 3254: u = 19 + 3254*32 = 104147, B = 59988754, arrivals 83/83. -/
theorem cell4_arrivals :
    iter 83 59988754 = 1 ∧ iter 83 539898785 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59988754 ↔ P 539898785 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 56, value 19046. -/
theorem cell4_meet : iter 56 59988754 = iter 56 539898785 := by
  decide +kernel
/-- Cell 5 at j = 3254: u = 3 + 3254*64 = 208259, B = 119957266, arrivals 184/127. -/
theorem cell5_arrivals :
    iter 184 119957266 = 1 ∧ iter 127 1079615393 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119957266 ↔ P 1079615393 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 119957266 ≠ iter k 1079615393 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3254: u = 99 + 3254*128 = 416611, B = 239968018, arrivals 177/177. -/
theorem cell6_arrivals :
    iter 177 239968018 = 1 ∧ iter 177 2159712161 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 239968018 ↔ P 2159712161 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 43, value 7705019. -/
theorem cell6_meet : iter 43 239968018 = iter 43 2159712161 := by
  decide +kernel
/-- Cell 7 at j = 3254: u = 35 + 3254*256 = 833059, B = 479842066, arrivals 151/83. -/
theorem cell7_arrivals :
    iter 151 479842066 = 1 ∧ iter 83 4318578593 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 479842066 ↔ P 4318578593 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 150, value 2. -/
theorem cell7_meet : iter 150 479842066 = iter 150 4318578593 := by
  decide +kernel
/-- Cell 8 at j = 3254: u = 419 + 3254*512 = 1666467, B = 959885074, arrivals 187/84. -/
theorem cell8_arrivals :
    iter 187 959885074 = 1 ∧ iter 84 8638965665 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 959885074 ↔ P 8638965665 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 959885074 ≠ iter k 8638965665 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3254: u = 675 + 3254*1024 = 3332771, B = 1919676178, arrivals 115/131. -/
theorem cell9_arrivals :
    iter 115 1919676178 = 1 ∧ iter 131 17277085601 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1919676178 ↔ P 17277085601 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 130, value 2. -/
theorem cell9_meet : iter 130 1919676178 = iter 130 17277085601 := by
  decide +kernel
/-- Cell 10 at j = 3254: u = 163 + 3254*2048 = 6664355, B = 3838668562, arrivals 132/135. -/
theorem cell10_arrivals :
    iter 132 3838668562 = 1 ∧ iter 135 34548017057 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3838668562 ↔ P 34548017057 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3838668562 ≠ iter k 34548017057 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3254: u = 1187 + 3254*4096 = 13329571, B = 7677832978, arrivals 87/87. -/
theorem cell11_arrivals :
    iter 87 7677832978 = 1 ∧ iter 87 69100496801 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7677832978 ↔ P 69100496801 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 35, value 86570795. -/
theorem cell11_meet : iter 35 7677832978 = iter 35 69100496801 := by
  decide +kernel
/-- Cell 12 at j = 3254: u = 7331 + 3254*8192 = 26664099, B = 15358521106, arrivals 102/118. -/
theorem cell12_arrivals :
    iter 102 15358521106 = 1 ∧ iter 118 138226689953 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15358521106 ↔ P 138226689953 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 117, value 2. -/
theorem cell12_meet : iter 117 15358521106 = iter 117 138226689953 := by
  decide +kernel
/-- Cell 13 at j = 3254: u = 3235 + 3254*16384 = 53316771, B = 30710460178, arrivals 135/219. -/
theorem cell13_arrivals :
    iter 135 30710460178 = 1 ∧ iter 219 276394141601 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30710460178 ↔ P 276394141601 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 218, value 2. -/
theorem cell13_meet : iter 218 30710460178 = iter 218 276394141601 := by
  decide +kernel
/-- Cell 14 at j = 3254: u = 11427 + 3254*32768 = 106638499, B = 61423775506, arrivals 193/220. -/
theorem cell14_arrivals :
    iter 193 61423775506 = 1 ∧ iter 220 552813979553 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61423775506 ↔ P 552813979553 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 61423775506 ≠ iter k 552813979553 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3254: u = 27811 + 3254*131072 = 426536099, B = 245684793106, arrivals 95/95. -/
theorem cell16_arrivals :
    iter 95 245684793106 = 1 ∧ iter 95 2211163137953 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 245684793106 ↔ P 2211163137953 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 32, value 273599930. -/
theorem cell16_meet : iter 32 245684793106 = iter 32 2211163137953 := by
  decide +kernel
/-- Cell 17 at j = 3254: u = 224419 + 3254*262144 = 853240995, B = 491466813202, arrivals 96/96. -/
theorem cell17_arrivals :
    iter 96 491466813202 = 1 ∧ iter 96 4423201318817 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 491466813202 ↔ P 4423201318817 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 48, value 54792614. -/
theorem cell17_meet : iter 48 491466813202 = iter 48 4423201318817 := by
  decide +kernel
/-- Cell 18 at j = 3254: u = 93347 + 3254*524288 = 1706126499, B = 982728863506, arrivals 162/246. -/
theorem cell18_arrivals :
    iter 162 982728863506 = 1 ∧ iter 246 8844559771553 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 982728863506 ↔ P 8844559771553 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 245, value 2. -/
theorem cell18_meet : iter 245 982728863506 = iter 245 8844559771553 := by
  decide +kernel
/-- Cell 28 at j = 3254: u = 409824419 + 3254*452984832 = 1474422467747, B = 849267341422354, arrivals 183/167. -/
theorem cell28_arrivals :
    iter 183 849267341422354 = 1 ∧ iter 167 7643406072801185 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 849267341422354 ↔ P 7643406072801185 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 182, value 2. -/
theorem cell28_meet : iter 182 849267341422354 = iter 182 7643406072801185 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3254: [2, 5, 8, 10, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 14998546 ≠ iter k 134986913 ∧
    iter k 119957266 ≠ iter k 1079615393 ∧
    iter k 959885074 ≠ iter k 8638965665 ∧
    iter k 3838668562 ≠ iter k 34548017057 ∧
    iter k 61423775506 ≠ iter k 552813979553 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell8_never_meet k, cell10_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3254
