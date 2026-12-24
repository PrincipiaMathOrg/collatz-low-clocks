set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2452.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2452, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2452 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2452.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2452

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










/-- Cell 0 at j = 2452: u = 0 + 2452*2 = 4904, B = 2824786, arrivals 104/58. -/
theorem cell0_arrivals :
    iter 104 2824786 = 1 ∧ iter 58 25423073 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2824786 ↔ P 25423073 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 103, value 2. -/
theorem cell0_meet : iter 103 2824786 = iter 103 25423073 := by
  decide +kernel
/-- Cell 1 at j = 2452: u = 1 + 2452*4 = 9809, B = 5650066, arrivals 75/105. -/
theorem cell1_arrivals :
    iter 75 5650066 = 1 ∧ iter 105 50850593 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5650066 ↔ P 50850593 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 104, value 2. -/
theorem cell1_meet : iter 104 5650066 = iter 104 50850593 := by
  decide +kernel
/-- Cell 2 at j = 2452: u = 7 + 2452*8 = 19623, B = 11302930, arrivals 125/160. -/
theorem cell2_arrivals :
    iter 125 11302930 = 1 ∧ iter 160 101726369 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11302930 ↔ P 101726369 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11302930 ≠ iter k 101726369 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2452: u = 11 + 2452*16 = 39243, B = 22604050, arrivals 188/107. -/
theorem cell3_arrivals :
    iter 188 22604050 = 1 ∧ iter 107 203436449 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22604050 ↔ P 203436449 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 22604050 ≠ iter k 203436449 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2452: u = 19 + 2452*32 = 78483, B = 45206290, arrivals 78/116. -/
theorem cell4_arrivals :
    iter 78 45206290 = 1 ∧ iter 116 406856609 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45206290 ↔ P 406856609 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 115, value 2. -/
theorem cell4_meet : iter 115 45206290 = iter 115 406856609 := by
  decide +kernel
/-- Cell 5 at j = 2452: u = 3 + 2452*64 = 156931, B = 90392338, arrivals 128/163. -/
theorem cell5_arrivals :
    iter 128 90392338 = 1 ∧ iter 163 813531041 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90392338 ↔ P 813531041 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 90392338 ≠ iter k 813531041 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2452: u = 99 + 2452*128 = 313955, B = 180838162, arrivals 164/137. -/
theorem cell6_arrivals :
    iter 164 180838162 = 1 ∧ iter 137 1627543457 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 180838162 ↔ P 1627543457 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 180838162 ≠ iter k 1627543457 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2452: u = 35 + 2452*256 = 627747, B = 361582354, arrivals 130/130. -/
theorem cell7_arrivals :
    iter 130 361582354 = 1 ∧ iter 130 3254241185 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 361582354 ↔ P 3254241185 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 36199064. -/
theorem cell7_meet : iter 16 361582354 = iter 16 3254241185 := by
  decide +kernel
/-- Cell 8 at j = 2452: u = 419 + 2452*512 = 1255843, B = 723365650, arrivals 166/166. -/
theorem cell8_arrivals :
    iter 166 723365650 = 1 ∧ iter 166 6510290849 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 723365650 ↔ P 6510290849 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 148, value 101. -/
theorem cell8_meet : iter 148 723365650 = iter 148 6510290849 := by
  decide +kernel
/-- Cell 9 at j = 2452: u = 675 + 2452*1024 = 2511523, B = 1446637330, arrivals 129/129. -/
theorem cell9_arrivals :
    iter 129 1446637330 = 1 ∧ iter 129 13019735969 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1446637330 ↔ P 13019735969 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 34, value 10874297. -/
theorem cell9_meet : iter 34 1446637330 = iter 34 13019735969 := by
  decide +kernel
/-- Cell 10 at j = 2452: u = 163 + 2452*2048 = 5021859, B = 2892590866, arrivals 84/195. -/
theorem cell10_arrivals :
    iter 84 2892590866 = 1 ∧ iter 195 26033317793 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2892590866 ↔ P 26033317793 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2892590866 ≠ iter k 26033317793 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2452: u = 1187 + 2452*4096 = 10044579, B = 5785677586, arrivals 123/142. -/
theorem cell11_arrivals :
    iter 123 5785677586 = 1 ∧ iter 142 52071098273 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5785677586 ↔ P 52071098273 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5785677586 ≠ iter k 52071098273 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2452: u = 7331 + 2452*8192 = 20094115, B = 11574210322, arrivals 86/189. -/
theorem cell12_arrivals :
    iter 86 11574210322 = 1 ∧ iter 189 104167892897 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11574210322 ↔ P 104167892897 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11574210322 ≠ iter k 104167892897 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2452: u = 3235 + 2452*16384 = 40176803, B = 23141838610, arrivals 190/171. -/
theorem cell13_arrivals :
    iter 190 23141838610 = 1 ∧ iter 171 208276547489 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23141838610 ↔ P 208276547489 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 23141838610 ≠ iter k 208276547489 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2452: u = 11427 + 2452*32768 = 80358563, B = 46286532370, arrivals 118/199. -/
theorem cell14_arrivals :
    iter 118 46286532370 = 1 ∧ iter 199 416578791329 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46286532370 ↔ P 416578791329 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 46286532370 ≠ iter k 416578791329 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2452: u = 27811 + 2452*131072 = 321416355, B = 185135820562, arrivals 128/128. -/
theorem cell16_arrivals :
    iter 128 185135820562 = 1 ∧ iter 128 1666222385057 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 185135820562 ↔ P 1666222385057 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 46, value 743054672. -/
theorem cell16_meet : iter 46 185135820562 = iter 46 1666222385057 := by
  decide +kernel
/-- Cell 17 at j = 2452: u = 224419 + 2452*262144 = 643001507, B = 370368868114, arrivals 251/202. -/
theorem cell17_arrivals :
    iter 251 370368868114 = 1 ∧ iter 202 3333319813025 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 370368868114 ↔ P 3333319813025 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 370368868114 ≠ iter k 3333319813025 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2452: u = 93347 + 2452*524288 = 1285647523, B = 740532973330, arrivals 119/203. -/
theorem cell18_arrivals :
    iter 119 740532973330 = 1 ∧ iter 203 6664796759969 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 740532973330 ↔ P 6664796759969 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 202, value 2. -/
theorem cell18_meet : iter 202 740532973330 = iter 202 6664796759969 := by
  decide +kernel
/-- Cell 28 at j = 2452: u = 409824419 + 2452*452984832 = 1111128632483, B = 640010092310290, arrivals 181/181. -/
theorem cell28_arrivals :
    iter 181 640010092310290 = 1 ∧ iter 181 5760090830792609 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 640010092310290 ↔ P 5760090830792609 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 49, value 35676696899. -/
theorem cell28_meet : iter 49 640010092310290 = iter 49 5760090830792609 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 2452: [2, 3, 5, 6, 10, 11, 12, 13, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 11302930 ≠ iter k 101726369 ∧
    iter k 22604050 ≠ iter k 203436449 ∧
    iter k 90392338 ≠ iter k 813531041 ∧
    iter k 180838162 ≠ iter k 1627543457 ∧
    iter k 2892590866 ≠ iter k 26033317793 ∧
    iter k 5785677586 ≠ iter k 52071098273 ∧
    iter k 11574210322 ≠ iter k 104167892897 ∧
    iter k 23141838610 ≠ iter k 208276547489 ∧
    iter k 46286532370 ≠ iter k 416578791329 ∧
    iter k 370368868114 ≠ iter k 3333319813025 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2452
