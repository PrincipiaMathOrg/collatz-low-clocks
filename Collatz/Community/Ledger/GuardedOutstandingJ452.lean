set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 452.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 452, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 452 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 452.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ452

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










/-- Cell 0 at j = 452: u = 0 + 452*2 = 904, B = 520786, arrivals 51/103. -/
theorem cell0_arrivals :
    iter 51 520786 = 1 ∧ iter 103 4687073 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 520786 ↔ P 4687073 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 102, value 2. -/
theorem cell0_meet : iter 102 520786 = iter 102 4687073 := by
  decide +kernel
/-- Cell 1 at j = 452: u = 1 + 452*4 = 1809, B = 1042066, arrivals 74/74. -/
theorem cell1_arrivals :
    iter 74 1042066 = 1 ∧ iter 74 9378593 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1042066 ↔ P 9378593 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 25, value 16505. -/
theorem cell1_meet : iter 25 1042066 = iter 25 9378593 := by
  decide +kernel
/-- Cell 2 at j = 452: u = 7 + 452*8 = 3623, B = 2086930, arrivals 148/148. -/
theorem cell2_arrivals :
    iter 148 2086930 = 1 ∧ iter 148 18782369 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2086930 ↔ P 18782369 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 24, value 66107. -/
theorem cell2_meet : iter 24 2086930 = iter 24 18782369 := by
  decide +kernel
/-- Cell 3 at j = 452: u = 11 + 452*16 = 7243, B = 4172050, arrivals 119/187. -/
theorem cell3_arrivals :
    iter 119 4172050 = 1 ∧ iter 187 37548449 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4172050 ↔ P 37548449 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 186, value 2. -/
theorem cell3_meet : iter 186 4172050 = iter 186 37548449 := by
  decide +kernel
/-- Cell 4 at j = 452: u = 19 + 452*32 = 14483, B = 8342290, arrivals 150/150. -/
theorem cell4_arrivals :
    iter 150 8342290 = 1 ∧ iter 150 75080609 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8342290 ↔ P 75080609 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 24, value 88085. -/
theorem cell4_meet : iter 24 8342290 = iter 24 75080609 := by
  decide +kernel
/-- Cell 5 at j = 452: u = 3 + 452*64 = 28931, B = 16664338, arrivals 124/124. -/
theorem cell5_arrivals :
    iter 124 16664338 = 1 ∧ iter 124 149979041 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16664338 ↔ P 149979041 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 46, value 200657. -/
theorem cell5_meet : iter 46 16664338 = iter 46 149979041 := by
  decide +kernel
/-- Cell 6 at j = 452: u = 99 + 452*128 = 57955, B = 33382162, arrivals 76/76. -/
theorem cell6_arrivals :
    iter 76 33382162 = 1 ∧ iter 76 300439457 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33382162 ↔ P 300439457 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 32, value 334577. -/
theorem cell6_meet : iter 32 33382162 = iter 32 300439457 := by
  decide +kernel
/-- Cell 7 at j = 452: u = 35 + 452*256 = 115747, B = 66670354, arrivals 107/107. -/
theorem cell7_arrivals :
    iter 107 66670354 = 1 ∧ iter 107 600033185 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66670354 ↔ P 600033185 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 6674564. -/
theorem cell7_meet : iter 16 66670354 = iter 16 600033185 := by
  decide +kernel
/-- Cell 8 at j = 452: u = 419 + 452*512 = 231843, B = 133541650, arrivals 162/162. -/
theorem cell8_arrivals :
    iter 162 133541650 = 1 ∧ iter 162 1201874849 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133541650 ↔ P 1201874849 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 49, value 66998. -/
theorem cell8_meet : iter 49 133541650 = iter 49 1201874849 := by
  decide +kernel
/-- Cell 9 at j = 452: u = 675 + 452*1024 = 463523, B = 266989330, arrivals 98/98. -/
theorem cell9_arrivals :
    iter 98 266989330 = 1 ∧ iter 98 2402903969 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 266989330 ↔ P 2402903969 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 52, value 50231. -/
theorem cell9_meet : iter 52 266989330 = iter 52 2402903969 := by
  decide +kernel
/-- Cell 10 at j = 452: u = 163 + 452*2048 = 925859, B = 533294866, arrivals 99/145. -/
theorem cell10_arrivals :
    iter 99 533294866 = 1 ∧ iter 145 4799653793 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 533294866 ↔ P 4799653793 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 144, value 2. -/
theorem cell10_meet : iter 144 533294866 = iter 144 4799653793 := by
  decide +kernel
/-- Cell 11 at j = 452: u = 1187 + 452*4096 = 1852579, B = 1067085586, arrivals 279/114. -/
theorem cell11_arrivals :
    iter 279 1067085586 = 1 ∧ iter 114 9603770273 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1067085586 ↔ P 9603770273 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1067085586 ≠ iter k 9603770273 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 452: u = 7331 + 452*8192 = 3710115, B = 2137026322, arrivals 158/147. -/
theorem cell12_arrivals :
    iter 158 2137026322 = 1 ∧ iter 147 19233236897 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2137026322 ↔ P 19233236897 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2137026322 ≠ iter k 19233236897 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 452: u = 3235 + 452*16384 = 7408803, B = 4267470610, arrivals 116/116. -/
theorem cell13_arrivals :
    iter 116 4267470610 = 1 ∧ iter 116 38407235489 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4267470610 ↔ P 38407235489 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 89, value 20369. -/
theorem cell13_meet : iter 89 4267470610 = iter 89 38407235489 := by
  decide +kernel
/-- Cell 14 at j = 452: u = 11427 + 452*32768 = 14822563, B = 8537796370, arrivals 87/187. -/
theorem cell14_arrivals :
    iter 87 8537796370 = 1 ∧ iter 187 76840167329 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8537796370 ↔ P 76840167329 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 186, value 2. -/
theorem cell14_meet : iter 186 8537796370 = iter 186 76840167329 := by
  decide +kernel
/-- Cell 16 at j = 452: u = 27811 + 452*131072 = 59272355, B = 34140876562, arrivals 227/246. -/
theorem cell16_arrivals :
    iter 227 34140876562 = 1 ∧ iter 246 307267889057 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34140876562 ↔ P 307267889057 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 34140876562 ≠ iter k 307267889057 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 452: u = 224419 + 452*262144 = 118713507, B = 68378980114, arrivals 144/144. -/
theorem cell17_arrivals :
    iter 144 68378980114 = 1 ∧ iter 144 615410821025 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68378980114 ↔ P 615410821025 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 66, value 190802. -/
theorem cell17_meet : iter 66 68378980114 = iter 66 615410821025 := by
  decide +kernel
/-- Cell 18 at j = 452: u = 93347 + 452*524288 = 237071523, B = 136553197330, arrivals 121/121. -/
theorem cell18_arrivals :
    iter 121 136553197330 = 1 ∧ iter 121 1228978775969 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136553197330 ↔ P 1228978775969 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 93, value 40736. -/
theorem cell18_meet : iter 93 136553197330 = iter 93 1228978775969 := by
  decide +kernel
/-- Cell 28 at j = 452: u = 409824419 + 452*452984832 = 205158968483, B = 118171565846290, arrivals 158/196. -/
theorem cell28_arrivals :
    iter 158 118171565846290 = 1 ∧ iter 196 1063544092616609 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118171565846290 ↔ P 1063544092616609 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 195, value 2. -/
theorem cell28_meet : iter 195 118171565846290 = iter 195 1063544092616609 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 452: [11, 12, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1067085586 ≠ iter k 9603770273 ∧
    iter k 2137026322 ≠ iter k 19233236897 ∧
    iter k 34140876562 ≠ iter k 307267889057 :=
  ⟨cell11_never_meet k, cell12_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ452
