set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 577.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 577, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 577 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 577.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ577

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










/-- Cell 0 at j = 577: u = 0 + 577*2 = 1154, B = 664786, arrivals 148/83. -/
theorem cell0_arrivals :
    iter 148 664786 = 1 ∧ iter 83 5983073 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 664786 ↔ P 5983073 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 664786 ≠ iter k 5983073 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 577: u = 1 + 577*4 = 2309, B = 1330066, arrivals 65/149. -/
theorem cell1_arrivals :
    iter 65 1330066 = 1 ∧ iter 149 11970593 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1330066 ↔ P 11970593 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 148, value 2. -/
theorem cell1_meet : iter 148 1330066 = iter 148 11970593 := by
  decide +kernel
/-- Cell 2 at j = 577: u = 7 + 577*8 = 4623, B = 2662930, arrivals 58/153. -/
theorem cell2_arrivals :
    iter 58 2662930 = 1 ∧ iter 153 23966369 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2662930 ↔ P 23966369 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2662930 ≠ iter k 23966369 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 577: u = 11 + 577*16 = 9243, B = 5324050, arrivals 151/67. -/
theorem cell3_arrivals :
    iter 151 5324050 = 1 ∧ iter 67 47916449 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5324050 ↔ P 47916449 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 150, value 2. -/
theorem cell3_meet : iter 150 5324050 = iter 150 47916449 := by
  decide +kernel
/-- Cell 4 at j = 577: u = 19 + 577*32 = 18483, B = 10646290, arrivals 114/98. -/
theorem cell4_arrivals :
    iter 114 10646290 = 1 ∧ iter 98 95816609 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10646290 ↔ P 95816609 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 113, value 2. -/
theorem cell4_meet : iter 113 10646290 = iter 113 95816609 := by
  decide +kernel
/-- Cell 5 at j = 577: u = 3 + 577*64 = 36931, B = 21272338, arrivals 145/145. -/
theorem cell5_arrivals :
    iter 145 21272338 = 1 ∧ iter 145 191451041 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21272338 ↔ P 191451041 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 28, value 1137089. -/
theorem cell5_meet : iter 28 21272338 = iter 28 191451041 := by
  decide +kernel
/-- Cell 6 at j = 577: u = 99 + 577*128 = 73955, B = 42598162, arrivals 100/89. -/
theorem cell6_arrivals :
    iter 100 42598162 = 1 ∧ iter 89 383383457 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42598162 ↔ P 383383457 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 42598162 ≠ iter k 383383457 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 577: u = 35 + 577*256 = 147747, B = 85102354, arrivals 85/85. -/
theorem cell7_arrivals :
    iter 85 85102354 = 1 ∧ iter 85 765921185 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85102354 ↔ P 765921185 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 12779768. -/
theorem cell7_meet : iter 17 85102354 = iter 17 765921185 := by
  decide +kernel
/-- Cell 8 at j = 577: u = 419 + 577*512 = 295843, B = 170405650, arrivals 118/118. -/
theorem cell8_arrivals :
    iter 118 170405650 = 1 ∧ iter 118 1533650849 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 170405650 ↔ P 1533650849 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 23, value 32386979. -/
theorem cell8_meet : iter 23 170405650 = iter 23 1533650849 := by
  decide +kernel
/-- Cell 9 at j = 577: u = 675 + 577*1024 = 591523, B = 340717330, arrivals 119/119. -/
theorem cell9_arrivals :
    iter 119 340717330 = 1 ∧ iter 119 3066455969 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 340717330 ↔ P 3066455969 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 26, value 72850610. -/
theorem cell9_meet : iter 26 340717330 = iter 26 3066455969 := by
  decide +kernel
/-- Cell 10 at j = 577: u = 163 + 577*2048 = 1181859, B = 680750866, arrivals 169/177. -/
theorem cell10_arrivals :
    iter 169 680750866 = 1 ∧ iter 177 6126757793 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 680750866 ↔ P 6126757793 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 176, value 2. -/
theorem cell10_meet : iter 176 680750866 = iter 176 6126757793 := by
  decide +kernel
/-- Cell 11 at j = 577: u = 1187 + 577*4096 = 2364579, B = 1361997586, arrivals 89/159. -/
theorem cell11_arrivals :
    iter 89 1361997586 = 1 ∧ iter 159 12257978273 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1361997586 ↔ P 12257978273 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 158, value 2. -/
theorem cell11_meet : iter 158 1361997586 = iter 158 12257978273 := by
  decide +kernel
/-- Cell 12 at j = 577: u = 7331 + 577*8192 = 4734115, B = 2726850322, arrivals 68/163. -/
theorem cell12_arrivals :
    iter 68 2726850322 = 1 ∧ iter 163 24541652897 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2726850322 ↔ P 24541652897 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2726850322 ≠ iter k 24541652897 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 577: u = 3235 + 577*16384 = 9456803, B = 5447118610, arrivals 126/115. -/
theorem cell13_arrivals :
    iter 126 5447118610 = 1 ∧ iter 115 49024067489 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5447118610 ↔ P 49024067489 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 5447118610 ≠ iter k 49024067489 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 577: u = 11427 + 577*32768 = 18918563, B = 10897092370, arrivals 219/116. -/
theorem cell14_arrivals :
    iter 219 10897092370 = 1 ∧ iter 116 98073831329 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10897092370 ↔ P 98073831329 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 10897092370 ≠ iter k 98073831329 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 577: u = 27811 + 577*131072 = 75656355, B = 43578060562, arrivals 156/110. -/
theorem cell16_arrivals :
    iter 156 43578060562 = 1 ∧ iter 110 392202545057 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43578060562 ↔ P 392202545057 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 155, value 2. -/
theorem cell16_meet : iter 155 43578060562 = iter 155 392202545057 := by
  decide +kernel
/-- Cell 17 at j = 577: u = 224419 + 577*262144 = 151481507, B = 87253348114, arrivals 95/195. -/
theorem cell17_arrivals :
    iter 95 87253348114 = 1 ∧ iter 195 785280133025 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87253348114 ↔ P 785280133025 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 194, value 2. -/
theorem cell17_meet : iter 194 87253348114 = iter 194 785280133025 := by
  decide +kernel
/-- Cell 18 at j = 577: u = 93347 + 577*524288 = 302607523, B = 174301933330, arrivals 101/131. -/
theorem cell18_arrivals :
    iter 101 174301933330 = 1 ∧ iter 131 1568717399969 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 174301933330 ↔ P 1568717399969 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 130, value 2. -/
theorem cell18_meet : iter 130 174301933330 = iter 130 1568717399969 := by
  decide +kernel
/-- Cell 28 at j = 577: u = 409824419 + 577*452984832 = 261782072483, B = 150786473750290, arrivals 171/171. -/
theorem cell28_arrivals :
    iter 171 150786473750290 = 1 ∧ iter 171 1357078263752609 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150786473750290 ↔ P 1357078263752609 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 65, value 280497539. -/
theorem cell28_meet : iter 65 150786473750290 = iter 65 1357078263752609 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 577: [0, 2, 6, 12, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 664786 ≠ iter k 5983073 ∧
    iter k 2662930 ≠ iter k 23966369 ∧
    iter k 42598162 ≠ iter k 383383457 ∧
    iter k 2726850322 ≠ iter k 24541652897 ∧
    iter k 5447118610 ≠ iter k 49024067489 ∧
    iter k 10897092370 ≠ iter k 98073831329 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell6_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ577
