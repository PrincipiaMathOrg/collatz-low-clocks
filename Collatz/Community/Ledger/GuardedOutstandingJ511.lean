set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 511.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 511, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 511 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 511.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ511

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










/-- Cell 0 at j = 511: u = 0 + 511*2 = 1022, B = 588754, arrivals 143/143. -/
theorem cell0_arrivals :
    iter 143 588754 = 1 ∧ iter 143 5298785 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 588754 ↔ P 5298785 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 46, value 63803. -/
theorem cell0_meet : iter 46 588754 = iter 46 5298785 := by
  decide +kernel
/-- Cell 1 at j = 511: u = 1 + 511*4 = 2045, B = 1178002, arrivals 87/106. -/
theorem cell1_arrivals :
    iter 87 1178002 = 1 ∧ iter 106 10602017 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1178002 ↔ P 10602017 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1178002 ≠ iter k 10602017 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 511: u = 7 + 511*8 = 4095, B = 2358802, arrivals 115/118. -/
theorem cell2_arrivals :
    iter 115 2358802 = 1 ∧ iter 118 21229217 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2358802 ↔ P 21229217 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2358802 ≠ iter k 21229217 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 511: u = 11 + 511*16 = 8187, B = 4715794, arrivals 116/173. -/
theorem cell3_arrivals :
    iter 116 4715794 = 1 ∧ iter 173 42442145 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4715794 ↔ P 42442145 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 4715794 ≠ iter k 42442145 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 511: u = 19 + 511*32 = 16371, B = 9429778, arrivals 90/193. -/
theorem cell4_arrivals :
    iter 90 9429778 = 1 ∧ iter 193 84868001 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9429778 ↔ P 84868001 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 9429778 ≠ iter k 84868001 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 511: u = 3 + 511*64 = 32707, B = 18839314, arrivals 118/129. -/
theorem cell5_arrivals :
    iter 118 18839314 = 1 ∧ iter 129 169553825 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18839314 ↔ P 169553825 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 18839314 ≠ iter k 169553825 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 511: u = 99 + 511*128 = 65507, B = 37732114, arrivals 130/92. -/
theorem cell6_arrivals :
    iter 130 37732114 = 1 ∧ iter 92 339589025 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37732114 ↔ P 339589025 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 129, value 2. -/
theorem cell6_meet : iter 129 37732114 = iter 129 339589025 := by
  decide +kernel
/-- Cell 7 at j = 511: u = 35 + 511*256 = 130851, B = 75370258, arrivals 96/96. -/
theorem cell7_arrivals :
    iter 96 75370258 = 1 ∧ iter 96 678332321 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75370258 ↔ P 678332321 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 16977458. -/
theorem cell7_meet : iter 18 75370258 = iter 18 678332321 := by
  decide +kernel
/-- Cell 8 at j = 511: u = 419 + 511*512 = 262051, B = 150941458, arrivals 178/178. -/
theorem cell8_arrivals :
    iter 178 150941458 = 1 ∧ iter 178 1358473121 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150941458 ↔ P 1358473121 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 59, value 53912. -/
theorem cell8_meet : iter 59 150941458 = iter 59 1358473121 := by
  decide +kernel
/-- Cell 9 at j = 511: u = 675 + 511*1024 = 523939, B = 301788946, arrivals 95/95. -/
theorem cell9_arrivals :
    iter 95 301788946 = 1 ∧ iter 95 2716100513 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 301788946 ↔ P 2716100513 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 58, value 7985. -/
theorem cell9_meet : iter 58 301788946 = iter 58 2716100513 := by
  decide +kernel
/-- Cell 10 at j = 511: u = 163 + 511*2048 = 1046691, B = 602894098, arrivals 153/172. -/
theorem cell10_arrivals :
    iter 153 602894098 = 1 ∧ iter 172 5426046881 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 602894098 ↔ P 5426046881 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 602894098 ≠ iter k 5426046881 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 511: u = 1187 + 511*4096 = 2094243, B = 1206284050, arrivals 173/173. -/
theorem cell11_arrivals :
    iter 173 1206284050 = 1 ∧ iter 173 10856556449 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1206284050 ↔ P 10856556449 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 39, value 7650767. -/
theorem cell11_meet : iter 39 1206284050 = iter 39 10856556449 := by
  decide +kernel
/-- Cell 12 at j = 511: u = 7331 + 511*8192 = 4193443, B = 2415423250, arrivals 125/177. -/
theorem cell12_arrivals :
    iter 125 2415423250 = 1 ∧ iter 177 21738809249 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2415423250 ↔ P 21738809249 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 176, value 2. -/
theorem cell12_meet : iter 176 2415423250 = iter 176 21738809249 := by
  decide +kernel
/-- Cell 13 at j = 511: u = 3235 + 511*16384 = 8375459, B = 4824264466, arrivals 202/175. -/
theorem cell13_arrivals :
    iter 202 4824264466 = 1 ∧ iter 175 43418380193 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4824264466 ↔ P 43418380193 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 4824264466 ≠ iter k 43418380193 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 511: u = 11427 + 511*32768 = 16755875, B = 9651384082, arrivals 103/195. -/
theorem cell14_arrivals :
    iter 103 9651384082 = 1 ∧ iter 195 86862456737 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9651384082 ↔ P 86862456737 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 194, value 2. -/
theorem cell14_meet : iter 194 9651384082 = iter 194 86862456737 := by
  decide +kernel
/-- Cell 16 at j = 511: u = 27811 + 511*131072 = 67005603, B = 38595227410, arrivals 178/167. -/
theorem cell16_arrivals :
    iter 178 38595227410 = 1 ∧ iter 167 347357046689 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38595227410 ↔ P 347357046689 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 38595227410 ≠ iter k 347357046689 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 511: u = 224419 + 511*262144 = 134180003, B = 77287681810, arrivals 187/168. -/
theorem cell17_arrivals :
    iter 187 77287681810 = 1 ∧ iter 168 695589136289 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77287681810 ↔ P 695589136289 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 77287681810 ≠ iter k 695589136289 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 511: u = 93347 + 511*524288 = 268004515, B = 154370600722, arrivals 134/134. -/
theorem cell18_arrivals :
    iter 134 154370600722 = 1 ∧ iter 134 1389335406497 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154370600722 ↔ P 1389335406497 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 69, value 13083950. -/
theorem cell18_meet : iter 69 154370600722 = iter 69 1389335406497 := by
  decide +kernel
/-- Cell 28 at j = 511: u = 409824419 + 511*452984832 = 231885073571, B = 133565802376978, arrivals 166/139. -/
theorem cell28_arrivals :
    iter 166 133565802376978 = 1 ∧ iter 139 1202092221392801 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133565802376978 ↔ P 1202092221392801 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 133565802376978 ≠ iter k 1202092221392801 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 511: [1, 2, 3, 4, 5, 10, 13, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1178002 ≠ iter k 10602017 ∧
    iter k 2358802 ≠ iter k 21229217 ∧
    iter k 4715794 ≠ iter k 42442145 ∧
    iter k 9429778 ≠ iter k 84868001 ∧
    iter k 18839314 ≠ iter k 169553825 ∧
    iter k 602894098 ≠ iter k 5426046881 ∧
    iter k 4824264466 ≠ iter k 43418380193 ∧
    iter k 38595227410 ≠ iter k 347357046689 ∧
    iter k 77287681810 ≠ iter k 695589136289 ∧
    iter k 133565802376978 ≠ iter k 1202092221392801 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell10_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ511
