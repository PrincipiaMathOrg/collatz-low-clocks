set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 65537.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 65537, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 65537 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 65537.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ65537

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










/-- Cell 0 at j = 65537: u = 0 + 65537*2 = 131074, B = 75498706, arrivals 123/93. -/
theorem cell0_arrivals :
    iter 123 75498706 = 1 ∧ iter 93 679488353 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75498706 ↔ P 679488353 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 122, value 2. -/
theorem cell0_meet : iter 122 75498706 = iter 122 679488353 := by
  decide +kernel
/-- Cell 1 at j = 65537: u = 1 + 65537*4 = 262149, B = 150997906, arrivals 151/159. -/
theorem cell1_arrivals :
    iter 151 150997906 = 1 ∧ iter 159 1358981153 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150997906 ↔ P 1358981153 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 158, value 2. -/
theorem cell1_meet : iter 158 150997906 = iter 158 1358981153 := by
  decide +kernel
/-- Cell 2 at j = 65537: u = 7 + 65537*8 = 524303, B = 301998610, arrivals 114/95. -/
theorem cell2_arrivals :
    iter 114 301998610 = 1 ∧ iter 95 2717987489 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 301998610 ↔ P 2717987489 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 301998610 ≠ iter k 2717987489 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 65537: u = 11 + 65537*16 = 1048603, B = 603995410, arrivals 180/161. -/
theorem cell3_arrivals :
    iter 180 603995410 = 1 ∧ iter 161 5435958689 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 603995410 ↔ P 5435958689 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 603995410 ≠ iter k 5435958689 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 65537: u = 19 + 65537*32 = 2097203, B = 1207989010, arrivals 181/154. -/
theorem cell4_arrivals :
    iter 181 1207989010 = 1 ∧ iter 154 10871901089 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1207989010 ↔ P 10871901089 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 1207989010 ≠ iter k 10871901089 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 65537: u = 3 + 65537*64 = 4194371, B = 2415957778, arrivals 182/193. -/
theorem cell5_arrivals :
    iter 182 2415957778 = 1 ∧ iter 193 21743620001 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2415957778 ↔ P 21743620001 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 2415957778 ≠ iter k 21743620001 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 65537: u = 99 + 65537*128 = 8388835, B = 4831969042, arrivals 99/164. -/
theorem cell6_arrivals :
    iter 99 4831969042 = 1 ∧ iter 164 43487721377 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4831969042 ↔ P 43487721377 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 4831969042 ≠ iter k 43487721377 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 65537: u = 35 + 65537*256 = 16777507, B = 9663844114, arrivals 130/130. -/
theorem cell7_arrivals :
    iter 130 9663844114 = 1 ∧ iter 130 86974597025 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9663844114 ↔ P 86974597025 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 1451213408. -/
theorem cell7_meet : iter 17 9663844114 = iter 17 86974597025 := by
  decide +kernel
/-- Cell 8 at j = 65537: u = 419 + 65537*512 = 33555363, B = 19327889170, arrivals 158/158. -/
theorem cell8_arrivals :
    iter 158 19327889170 = 1 ∧ iter 158 173951002529 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19327889170 ↔ P 173951002529 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 41, value 91939250. -/
theorem cell8_meet : iter 41 19327889170 = iter 41 173951002529 := by
  decide +kernel
/-- Cell 9 at j = 65537: u = 675 + 65537*1024 = 67110563, B = 38655684370, arrivals 186/186. -/
theorem cell9_arrivals :
    iter 186 38655684370 = 1 ∧ iter 186 347901159329 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38655684370 ↔ P 347901159329 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 3673413200. -/
theorem cell9_meet : iter 24 38655684370 = iter 24 347901159329 := by
  decide +kernel
/-- Cell 10 at j = 65537: u = 163 + 65537*2048 = 134219939, B = 77310684946, arrivals 198/133. -/
theorem cell10_arrivals :
    iter 198 77310684946 = 1 ∧ iter 133 695796164513 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77310684946 ↔ P 695796164513 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 77310684946 ≠ iter k 695796164513 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 65537: u = 1187 + 65537*4096 = 268440739, B = 154621865746, arrivals 169/169. -/
theorem cell11_arrivals :
    iter 169 154621865746 = 1 ∧ iter 169 1391596791713 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154621865746 ↔ P 1391596791713 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 124, value 24968. -/
theorem cell11_meet : iter 124 154621865746 = iter 124 1391596791713 := by
  decide +kernel
/-- Cell 12 at j = 65537: u = 7331 + 65537*8192 = 536886435, B = 309246586642, arrivals 246/208. -/
theorem cell12_arrivals :
    iter 246 309246586642 = 1 ∧ iter 208 2783219279777 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 309246586642 ↔ P 2783219279777 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 245, value 2. -/
theorem cell12_meet : iter 245 309246586642 = iter 245 2783219279777 := by
  decide +kernel
/-- Cell 13 at j = 65537: u = 3235 + 65537*16384 = 1073761443, B = 618486591250, arrivals 163/163. -/
theorem cell13_arrivals :
    iter 163 618486591250 = 1 ∧ iter 163 5566379321249 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 618486591250 ↔ P 5566379321249 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 122, value 44381. -/
theorem cell13_meet : iter 122 618486591250 = iter 122 5566379321249 := by
  decide +kernel
/-- Cell 14 at j = 65537: u = 11427 + 65537*32768 = 2147527843, B = 1236976037650, arrivals 137/137. -/
theorem cell14_arrivals :
    iter 137 1236976037650 = 1 ∧ iter 137 11132784338849 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1236976037650 ↔ P 11132784338849 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 61, value 12272321. -/
theorem cell14_meet : iter 61 1236976037650 = iter 61 11132784338849 := by
  decide +kernel
/-- Cell 16 at j = 65537: u = 27811 + 65537*131072 = 8590093475, B = 4947893841682, arrivals 188/315. -/
theorem cell16_arrivals :
    iter 188 4947893841682 = 1 ∧ iter 315 44531044575137 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4947893841682 ↔ P 44531044575137 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 4947893841682 ≠ iter k 44531044575137 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 65537: u = 224419 + 65537*262144 = 17180355747, B = 9895884910354, arrivals 205/259. -/
theorem cell17_arrivals :
    iter 205 9895884910354 = 1 ∧ iter 259 89062964193185 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9895884910354 ↔ P 89062964193185 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 258, value 2. -/
theorem cell17_meet : iter 258 9895884910354 = iter 258 89062964193185 := by
  decide +kernel
/-- Cell 18 at j = 65537: u = 93347 + 65537*524288 = 34360356003, B = 19791565057810, arrivals 168/168. -/
theorem cell18_arrivals :
    iter 168 19791565057810 = 1 ∧ iter 168 178124085520289 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19791565057810 ↔ P 178124085520289 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 103, value 1401050. -/
theorem cell18_meet : iter 103 19791565057810 = iter 103 178124085520289 := by
  decide +kernel
/-- Cell 28 at j = 65537: u = 409824419 + 65537*452984832 = 29687676759203, B = 17100101813301010, arrivals 195/173. -/
theorem cell28_arrivals :
    iter 195 17100101813301010 = 1 ∧ iter 173 153900916319709089 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17100101813301010 ↔ P 153900916319709089 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 194, value 2. -/
theorem cell28_meet : iter 194 17100101813301010 = iter 194 153900916319709089 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 65537: [2, 3, 4, 5, 6, 10, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 301998610 ≠ iter k 2717987489 ∧
    iter k 603995410 ≠ iter k 5435958689 ∧
    iter k 1207989010 ≠ iter k 10871901089 ∧
    iter k 2415957778 ≠ iter k 21743620001 ∧
    iter k 4831969042 ≠ iter k 43487721377 ∧
    iter k 77310684946 ≠ iter k 695796164513 ∧
    iter k 4947893841682 ≠ iter k 44531044575137 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ65537
