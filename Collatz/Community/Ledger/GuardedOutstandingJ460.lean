set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 460.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 460, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 460 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 460.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ460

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










/-- Cell 0 at j = 460: u = 0 + 460*2 = 920, B = 530002, arrivals 97/211. -/
theorem cell0_arrivals :
    iter 97 530002 = 1 ∧ iter 211 4770017 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 530002 ↔ P 4770017 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 210, value 2. -/
theorem cell0_meet : iter 210 530002 = iter 210 4770017 := by
  decide +kernel
/-- Cell 1 at j = 460: u = 1 + 460*4 = 1841, B = 1060498, arrivals 71/71. -/
theorem cell1_arrivals :
    iter 71 1060498 = 1 ∧ iter 71 9544481 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1060498 ↔ P 9544481 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 56, value 38. -/
theorem cell1_meet : iter 56 1060498 = iter 56 9544481 := by
  decide +kernel
/-- Cell 2 at j = 460: u = 7 + 460*8 = 3687, B = 2123794, arrivals 91/221. -/
theorem cell2_arrivals :
    iter 91 2123794 = 1 ∧ iter 221 19114145 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2123794 ↔ P 19114145 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 220, value 2. -/
theorem cell2_meet : iter 220 2123794 = iter 220 19114145 := by
  decide +kernel
/-- Cell 3 at j = 460: u = 11 + 460*16 = 7371, B = 4245778, arrivals 111/111. -/
theorem cell3_arrivals :
    iter 111 4245778 = 1 ∧ iter 111 38212001 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4245778 ↔ P 38212001 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 31, value 255323. -/
theorem cell3_meet : iter 31 4245778 = iter 31 38212001 := by
  decide +kernel
/-- Cell 4 at j = 460: u = 19 + 460*32 = 14739, B = 8489746, arrivals 139/55. -/
theorem cell4_arrivals :
    iter 139 8489746 = 1 ∧ iter 55 76407713 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8489746 ↔ P 76407713 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 138, value 2. -/
theorem cell4_meet : iter 138 8489746 = iter 138 76407713 := by
  decide +kernel
/-- Cell 5 at j = 460: u = 3 + 460*64 = 29443, B = 16959250, arrivals 159/75. -/
theorem cell5_arrivals :
    iter 159 16959250 = 1 ∧ iter 75 152633249 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16959250 ↔ P 152633249 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 158, value 2. -/
theorem cell5_meet : iter 158 16959250 = iter 158 152633249 := by
  decide +kernel
/-- Cell 6 at j = 460: u = 99 + 460*128 = 58979, B = 33971986, arrivals 179/179. -/
theorem cell6_arrivals :
    iter 179 33971986 = 1 ∧ iter 179 305747873 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33971986 ↔ P 305747873 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 30, value 1361954. -/
theorem cell6_meet : iter 30 33971986 = iter 30 305747873 := by
  decide +kernel
/-- Cell 7 at j = 460: u = 35 + 460*256 = 117795, B = 67850002, arrivals 161/161. -/
theorem cell7_arrivals :
    iter 161 67850002 = 1 ∧ iter 161 610650017 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67850002 ↔ P 610650017 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 6792662. -/
theorem cell7_meet : iter 16 67850002 = iter 16 610650017 := by
  decide +kernel
/-- Cell 8 at j = 460: u = 419 + 460*512 = 235939, B = 135900946, arrivals 105/105. -/
theorem cell8_arrivals :
    iter 105 135900946 = 1 ∧ iter 105 1223108513 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135900946 ↔ P 1223108513 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 70, value 641. -/
theorem cell8_meet : iter 70 135900946 = iter 70 1223108513 := by
  decide +kernel
/-- Cell 9 at j = 460: u = 675 + 460*1024 = 471715, B = 271707922, arrivals 144/144. -/
theorem cell9_arrivals :
    iter 144 271707922 = 1 ∧ iter 144 2445371297 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 271707922 ↔ P 2445371297 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 27, value 3227519. -/
theorem cell9_meet : iter 27 271707922 = iter 27 2445371297 := by
  decide +kernel
/-- Cell 10 at j = 460: u = 163 + 460*2048 = 942243, B = 542732050, arrivals 183/80. -/
theorem cell10_arrivals :
    iter 183 542732050 = 1 ∧ iter 80 4884588449 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 542732050 ↔ P 4884588449 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 542732050 ≠ iter k 4884588449 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 460: u = 1187 + 460*4096 = 1885347, B = 1085959954, arrivals 138/157. -/
theorem cell11_arrivals :
    iter 138 1085959954 = 1 ∧ iter 157 9773639585 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1085959954 ↔ P 9773639585 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1085959954 ≠ iter k 9773639585 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 460: u = 7331 + 460*8192 = 3775651, B = 2174775058, arrivals 109/231. -/
theorem cell12_arrivals :
    iter 109 2174775058 = 1 ∧ iter 231 19572975521 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2174775058 ↔ P 19572975521 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 230, value 2. -/
theorem cell12_meet : iter 230 2174775058 = iter 230 19572975521 := by
  decide +kernel
/-- Cell 13 at j = 460: u = 3235 + 460*16384 = 7539875, B = 4342968082, arrivals 251/121. -/
theorem cell13_arrivals :
    iter 251 4342968082 = 1 ∧ iter 121 39086712737 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4342968082 ↔ P 39086712737 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 250, value 2. -/
theorem cell13_meet : iter 250 4342968082 = iter 250 39086712737 := by
  decide +kernel
/-- Cell 14 at j = 460: u = 11427 + 460*32768 = 15084707, B = 8688791314, arrivals 168/168. -/
theorem cell14_arrivals :
    iter 168 8688791314 = 1 ∧ iter 168 78199121825 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8688791314 ↔ P 78199121825 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 37, value 73477331. -/
theorem cell14_meet : iter 37 8688791314 = iter 37 78199121825 := by
  decide +kernel
/-- Cell 16 at j = 460: u = 27811 + 460*131072 = 60320931, B = 34744856338, arrivals 86/189. -/
theorem cell16_arrivals :
    iter 86 34744856338 = 1 ∧ iter 189 312703707041 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34744856338 ↔ P 312703707041 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 34744856338 ≠ iter k 312703707041 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 460: u = 224419 + 460*262144 = 120810659, B = 69586939666, arrivals 114/182. -/
theorem cell17_arrivals :
    iter 114 69586939666 = 1 ∧ iter 182 626282456993 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69586939666 ↔ P 626282456993 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 181, value 2. -/
theorem cell17_meet : iter 181 69586939666 = iter 181 626282456993 := by
  decide +kernel
/-- Cell 18 at j = 460: u = 93347 + 460*524288 = 241265827, B = 138969116434, arrivals 172/172. -/
theorem cell18_arrivals :
    iter 172 138969116434 = 1 ∧ iter 172 1250722047905 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138969116434 ↔ P 1250722047905 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 51, value 156870452. -/
theorem cell18_meet : iter 51 138969116434 = iter 51 1250722047905 := by
  decide +kernel
/-- Cell 28 at j = 460: u = 409824419 + 460*452984832 = 208782847139, B = 120258919952146, arrivals 234/272. -/
theorem cell28_arrivals :
    iter 234 120258919952146 = 1 ∧ iter 272 1082330279569313 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120258919952146 ↔ P 1082330279569313 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 271, value 2. -/
theorem cell28_meet : iter 271 120258919952146 = iter 271 1082330279569313 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 460: [10, 11, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 542732050 ≠ iter k 4884588449 ∧
    iter k 1085959954 ≠ iter k 9773639585 ∧
    iter k 34744856338 ≠ iter k 312703707041 :=
  ⟨cell10_never_meet k, cell11_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ460
