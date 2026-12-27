set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2036.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2036, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2036 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2036.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2036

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










/-- Cell 0 at j = 2036: u = 0 + 2036*2 = 4072, B = 2345554, arrivals 72/145. -/
theorem cell0_arrivals :
    iter 72 2345554 = 1 ∧ iter 145 21109985 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2345554 ↔ P 21109985 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2345554 ≠ iter k 21109985 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2036: u = 1 + 2036*4 = 8145, B = 4691602, arrivals 135/89. -/
theorem cell1_arrivals :
    iter 135 4691602 = 1 ∧ iter 89 42224417 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4691602 ↔ P 42224417 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 134, value 2. -/
theorem cell1_meet : iter 134 4691602 = iter 134 42224417 := by
  decide +kernel
/-- Cell 2 at j = 2036: u = 7 + 2036*8 = 16295, B = 9386002, arrivals 136/136. -/
theorem cell2_arrivals :
    iter 136 9386002 = 1 ∧ iter 136 84474017 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9386002 ↔ P 84474017 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 40, value 267887. -/
theorem cell2_meet : iter 40 9386002 = iter 40 84474017 := by
  decide +kernel
/-- Cell 3 at j = 2036: u = 11 + 2036*16 = 32587, B = 18770194, arrivals 175/175. -/
theorem cell3_arrivals :
    iter 175 18770194 = 1 ∧ iter 175 168931745 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18770194 ↔ P 168931745 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 71, value 7828427. -/
theorem cell3_meet : iter 71 18770194 = iter 71 168931745 := by
  decide +kernel
/-- Cell 4 at j = 2036: u = 19 + 2036*32 = 65171, B = 37538578, arrivals 122/122. -/
theorem cell4_arrivals :
    iter 122 37538578 = 1 ∧ iter 122 337847201 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37538578 ↔ P 337847201 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 70, value 14318. -/
theorem cell4_meet : iter 70 37538578 = iter 70 337847201 := by
  decide +kernel
/-- Cell 5 at j = 2036: u = 3 + 2036*64 = 130307, B = 75056914, arrivals 139/107. -/
theorem cell5_arrivals :
    iter 139 75056914 = 1 ∧ iter 107 675512225 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75056914 ↔ P 675512225 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 138, value 2. -/
theorem cell5_meet : iter 138 75056914 = iter 138 675512225 := by
  decide +kernel
/-- Cell 6 at j = 2036: u = 99 + 2036*128 = 260707, B = 150167314, arrivals 121/132. -/
theorem cell6_arrivals :
    iter 121 150167314 = 1 ∧ iter 132 1351505825 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150167314 ↔ P 1351505825 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 150167314 ≠ iter k 1351505825 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2036: u = 35 + 2036*256 = 521251, B = 300240658, arrivals 76/76. -/
theorem cell7_arrivals :
    iter 76 300240658 = 1 ∧ iter 76 2702165921 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 300240658 ↔ P 2702165921 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 30057968. -/
theorem cell7_meet : iter 16 300240658 = iter 16 2702165921 := by
  decide +kernel
/-- Cell 8 at j = 2036: u = 419 + 2036*512 = 1042851, B = 600682258, arrivals 142/96. -/
theorem cell8_arrivals :
    iter 142 600682258 = 1 ∧ iter 96 5406140321 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 600682258 ↔ P 5406140321 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 141, value 2. -/
theorem cell8_meet : iter 141 600682258 = iter 141 5406140321 := by
  decide +kernel
/-- Cell 9 at j = 2036: u = 675 + 2036*1024 = 2085539, B = 1201270546, arrivals 135/135. -/
theorem cell9_arrivals :
    iter 135 1201270546 = 1 ∧ iter 135 10811434913 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1201270546 ↔ P 10811434913 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 39, value 68570705. -/
theorem cell9_meet : iter 39 1201270546 = iter 39 10811434913 := by
  decide +kernel
/-- Cell 10 at j = 2036: u = 163 + 2036*2048 = 4169891, B = 2401857298, arrivals 155/155. -/
theorem cell10_arrivals :
    iter 155 2401857298 = 1 ∧ iter 155 21616715681 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2401857298 ↔ P 21616715681 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 72, value 2828. -/
theorem cell10_meet : iter 72 2401857298 = iter 72 21616715681 := by
  decide +kernel
/-- Cell 11 at j = 2036: u = 1187 + 2036*4096 = 8340643, B = 4804210450, arrivals 83/83. -/
theorem cell11_arrivals :
    iter 83 4804210450 = 1 ∧ iter 83 43237894049 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4804210450 ↔ P 43237894049 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 24, value 50726621. -/
theorem cell11_meet : iter 24 4804210450 = iter 24 43237894049 := by
  decide +kernel
/-- Cell 12 at j = 2036: u = 7331 + 2036*8192 = 16686243, B = 9611276050, arrivals 65/138. -/
theorem cell12_arrivals :
    iter 65 9611276050 = 1 ∧ iter 138 86501484449 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9611276050 ↔ P 86501484449 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9611276050 ≠ iter k 86501484449 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2036: u = 3235 + 2036*16384 = 33361059, B = 19215970066, arrivals 215/215. -/
theorem cell13_arrivals :
    iter 215 19215970066 = 1 ∧ iter 215 172943730593 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19215970066 ↔ P 172943730593 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 172, value 2270. -/
theorem cell13_meet : iter 172 19215970066 = iter 172 172943730593 := by
  decide +kernel
/-- Cell 14 at j = 2036: u = 11427 + 2036*32768 = 66727075, B = 38434795282, arrivals 102/102. -/
theorem cell14_arrivals :
    iter 102 38434795282 = 1 ∧ iter 102 345913157537 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38434795282 ↔ P 345913157537 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 42, value 30471221. -/
theorem cell14_meet : iter 42 38434795282 = iter 42 345913157537 := by
  decide +kernel
/-- Cell 16 at j = 2036: u = 27811 + 2036*131072 = 266890403, B = 153728872210, arrivals 218/310. -/
theorem cell16_arrivals :
    iter 218 153728872210 = 1 ∧ iter 310 1383559849889 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153728872210 ↔ P 1383559849889 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 309, value 2. -/
theorem cell16_meet : iter 309 153728872210 = iter 309 1383559849889 := by
  decide +kernel
/-- Cell 17 at j = 2036: u = 224419 + 2036*262144 = 533949603, B = 307554971410, arrivals 311/311. -/
theorem cell17_arrivals :
    iter 311 307554971410 = 1 ∧ iter 311 2767994742689 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 307554971410 ↔ P 2767994742689 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 47, value 22859111. -/
theorem cell17_meet : iter 47 307554971410 = iter 47 2767994742689 := by
  decide +kernel
/-- Cell 18 at j = 2036: u = 93347 + 2036*524288 = 1067543715, B = 614905179922, arrivals 120/144. -/
theorem cell18_arrivals :
    iter 120 614905179922 = 1 ∧ iter 144 5534146619297 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 614905179922 ↔ P 5534146619297 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 143, value 2. -/
theorem cell18_meet : iter 143 614905179922 = iter 143 5534146619297 := by
  decide +kernel
/-- Cell 28 at j = 2036: u = 409824419 + 2036*452984832 = 922686942371, B = 531467678805778, arrivals 195/195. -/
theorem cell28_arrivals :
    iter 195 531467678805778 = 1 ∧ iter 195 4783209109252001 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 531467678805778 ↔ P 4783209109252001 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 125, value 58853. -/
theorem cell28_meet : iter 125 531467678805778 = iter 125 4783209109252001 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 2036: [0, 6, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2345554 ≠ iter k 21109985 ∧
    iter k 150167314 ≠ iter k 1351505825 ∧
    iter k 9611276050 ≠ iter k 86501484449 :=
  ⟨cell0_never_meet k, cell6_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ2036
