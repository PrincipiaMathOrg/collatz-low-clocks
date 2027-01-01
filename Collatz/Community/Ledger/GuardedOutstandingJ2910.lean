set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2910.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2910, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2910 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2910.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2910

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










/-- Cell 0 at j = 2910: u = 0 + 2910*2 = 5820, B = 3352402, arrivals 117/60. -/
theorem cell0_arrivals :
    iter 117 3352402 = 1 ∧ iter 60 30171617 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3352402 ↔ P 30171617 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3352402 ≠ iter k 30171617 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2910: u = 1 + 2910*4 = 11641, B = 6705298, arrivals 118/118. -/
theorem cell1_arrivals :
    iter 118 6705298 = 1 ∧ iter 118 60347681 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6705298 ↔ P 60347681 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 46, value 19619030. -/
theorem cell1_meet : iter 46 6705298 = iter 46 60347681 := by
  decide +kernel
/-- Cell 2 at j = 2910: u = 7 + 2910*8 = 23287, B = 13413394, arrivals 81/157. -/
theorem cell2_arrivals :
    iter 81 13413394 = 1 ∧ iter 157 120720545 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13413394 ↔ P 120720545 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 156, value 2. -/
theorem cell2_meet : iter 156 13413394 = iter 156 120720545 := by
  decide +kernel
/-- Cell 3 at j = 2910: u = 11 + 2910*16 = 46571, B = 26824978, arrivals 112/112. -/
theorem cell3_arrivals :
    iter 112 26824978 = 1 ∧ iter 112 241424801 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26824978 ↔ P 241424801 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 24, value 2549153. -/
theorem cell3_meet : iter 24 26824978 = iter 24 241424801 := by
  decide +kernel
/-- Cell 4 at j = 2910: u = 19 + 2910*32 = 93139, B = 53648146, arrivals 110/121. -/
theorem cell4_arrivals :
    iter 110 53648146 = 1 ∧ iter 121 482833313 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53648146 ↔ P 482833313 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 53648146 ≠ iter k 482833313 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2910: u = 3 + 2910*64 = 186243, B = 107276050, arrivals 87/160. -/
theorem cell5_arrivals :
    iter 87 107276050 = 1 ∧ iter 160 965484449 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107276050 ↔ P 965484449 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 107276050 ≠ iter k 965484449 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2910: u = 99 + 2910*128 = 372579, B = 214605586, arrivals 161/161. -/
theorem cell6_arrivals :
    iter 161 214605586 = 1 ∧ iter 161 1931450273 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 214605586 ↔ P 1931450273 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 98, value 1460. -/
theorem cell6_meet : iter 98 214605586 = iter 98 1931450273 := by
  decide +kernel
/-- Cell 7 at j = 2910: u = 35 + 2910*256 = 744995, B = 429117202, arrivals 89/89. -/
theorem cell7_arrivals :
    iter 89 429117202 = 1 ∧ iter 89 3862054817 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 429117202 ↔ P 3862054817 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 36, value 268805. -/
theorem cell7_meet : iter 36 429117202 = iter 36 3862054817 := by
  decide +kernel
/-- Cell 8 at j = 2910: u = 419 + 2910*512 = 1490339, B = 858435346, arrivals 87/87. -/
theorem cell8_arrivals :
    iter 87 858435346 = 1 ∧ iter 87 7725918113 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 858435346 ↔ P 7725918113 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 96683024. -/
theorem cell8_meet : iter 19 858435346 = iter 19 7725918113 := by
  decide +kernel
/-- Cell 9 at j = 2910: u = 675 + 2910*1024 = 2980515, B = 1716776722, arrivals 88/126. -/
theorem cell9_arrivals :
    iter 88 1716776722 = 1 ∧ iter 126 15450990497 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1716776722 ↔ P 15450990497 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 125, value 2. -/
theorem cell9_meet : iter 125 1716776722 = iter 125 15450990497 := by
  decide +kernel
/-- Cell 10 at j = 2910: u = 163 + 2910*2048 = 5959843, B = 3432869650, arrivals 127/268. -/
theorem cell10_arrivals :
    iter 127 3432869650 = 1 ∧ iter 268 30895826849 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3432869650 ↔ P 30895826849 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3432869650 ≠ iter k 30895826849 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2910: u = 1187 + 2910*4096 = 11920547, B = 6866235154, arrivals 147/147. -/
theorem cell11_arrivals :
    iter 147 6866235154 = 1 ∧ iter 147 61796116385 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6866235154 ↔ P 61796116385 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 26, value 54374321. -/
theorem cell11_meet : iter 26 6866235154 = iter 26 61796116385 := by
  decide +kernel
/-- Cell 12 at j = 2910: u = 7331 + 2910*8192 = 23846051, B = 13735325458, arrivals 148/175. -/
theorem cell12_arrivals :
    iter 148 13735325458 = 1 ∧ iter 175 123617929121 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13735325458 ↔ P 123617929121 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13735325458 ≠ iter k 123617929121 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2910: u = 3235 + 2910*16384 = 47680675, B = 27464068882, arrivals 168/233. -/
theorem cell13_arrivals :
    iter 168 27464068882 = 1 ∧ iter 233 247176619937 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27464068882 ↔ P 247176619937 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 27464068882 ≠ iter k 247176619937 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2910: u = 11427 + 2910*32768 = 95366307, B = 54930992914, arrivals 158/158. -/
theorem cell14_arrivals :
    iter 158 54930992914 = 1 ∧ iter 158 494378936225 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54930992914 ↔ P 494378936225 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 54, value 2583623. -/
theorem cell14_meet : iter 54 54930992914 = iter 54 494378936225 := by
  decide +kernel
/-- Cell 16 at j = 2910: u = 27811 + 2910*131072 = 381447331, B = 219713662738, arrivals 171/179. -/
theorem cell16_arrivals :
    iter 171 219713662738 = 1 ∧ iter 179 1977422964641 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 219713662738 ↔ P 1977422964641 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 178, value 2. -/
theorem cell16_meet : iter 178 219713662738 = iter 178 1977422964641 := by
  decide +kernel
/-- Cell 17 at j = 2910: u = 224419 + 2910*262144 = 763063459, B = 439524552466, arrivals 145/134. -/
theorem cell17_arrivals :
    iter 145 439524552466 = 1 ∧ iter 134 3955720972193 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 439524552466 ↔ P 3955720972193 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 439524552466 ≠ iter k 3955720972193 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2910: u = 93347 + 2910*524288 = 1525771427, B = 878844342034, arrivals 173/260. -/
theorem cell18_arrivals :
    iter 173 878844342034 = 1 ∧ iter 260 7909599078305 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 878844342034 ↔ P 7909599078305 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 878844342034 ≠ iter k 7909599078305 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2910: u = 409824419 + 2910*452984832 = 1318595685539, B = 759511114870546, arrivals 265/205. -/
theorem cell28_arrivals :
    iter 265 759511114870546 = 1 ∧ iter 205 6835600033834913 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 759511114870546 ↔ P 6835600033834913 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 264, value 2. -/
theorem cell28_meet : iter 264 759511114870546 = iter 264 6835600033834913 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2910: [0, 4, 5, 10, 12, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3352402 ≠ iter k 30171617 ∧
    iter k 53648146 ≠ iter k 482833313 ∧
    iter k 107276050 ≠ iter k 965484449 ∧
    iter k 3432869650 ≠ iter k 30895826849 ∧
    iter k 13735325458 ≠ iter k 123617929121 ∧
    iter k 27464068882 ≠ iter k 247176619937 ∧
    iter k 439524552466 ≠ iter k 3955720972193 ∧
    iter k 878844342034 ≠ iter k 7909599078305 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2910
