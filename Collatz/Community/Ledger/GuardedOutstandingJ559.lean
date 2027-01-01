set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 559.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 559, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 559 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 559.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ559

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










/-- Cell 0 at j = 559: u = 0 + 559*2 = 1118, B = 644050, arrivals 56/56. -/
theorem cell0_arrivals :
    iter 56 644050 = 1 ∧ iter 56 5796449 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 644050 ↔ P 5796449 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 31, value 4304. -/
theorem cell0_meet : iter 31 644050 = iter 31 5796449 := by
  decide +kernel
/-- Cell 1 at j = 559: u = 1 + 559*4 = 2237, B = 1288594, arrivals 38/179. -/
theorem cell1_arrivals :
    iter 38 1288594 = 1 ∧ iter 179 11597345 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1288594 ↔ P 11597345 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1288594 ≠ iter k 11597345 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 559: u = 7 + 559*8 = 4479, B = 2579986, arrivals 88/142. -/
theorem cell2_arrivals :
    iter 88 2579986 = 1 ∧ iter 142 23219873 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2579986 ↔ P 23219873 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 141, value 2. -/
theorem cell2_meet : iter 141 2579986 = iter 141 23219873 := by
  decide +kernel
/-- Cell 3 at j = 559: u = 11 + 559*16 = 8955, B = 5158162, arrivals 143/70. -/
theorem cell3_arrivals :
    iter 143 5158162 = 1 ∧ iter 70 46423457 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5158162 ↔ P 46423457 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 5158162 ≠ iter k 46423457 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 559: u = 19 + 559*32 = 17907, B = 10314514, arrivals 90/125. -/
theorem cell4_arrivals :
    iter 90 10314514 = 1 ∧ iter 125 92830625 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10314514 ↔ P 92830625 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 10314514 ≠ iter k 92830625 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 559: u = 3 + 559*64 = 35779, B = 20608786, arrivals 88/164. -/
theorem cell5_arrivals :
    iter 88 20608786 = 1 ∧ iter 164 185479073 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20608786 ↔ P 185479073 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 163, value 2. -/
theorem cell5_meet : iter 163 20608786 = iter 163 185479073 := by
  decide +kernel
/-- Cell 6 at j = 559: u = 99 + 559*128 = 71651, B = 41271058, arrivals 146/146. -/
theorem cell6_arrivals :
    iter 146 41271058 = 1 ∧ iter 146 371439521 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41271058 ↔ P 371439521 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 25, value 1960976. -/
theorem cell6_meet : iter 25 41271058 = iter 25 371439521 := by
  decide +kernel
/-- Cell 7 at j = 559: u = 35 + 559*256 = 143139, B = 82448146, arrivals 128/128. -/
theorem cell7_arrivals :
    iter 128 82448146 = 1 ∧ iter 128 742033313 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82448146 ↔ P 742033313 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 18571781. -/
theorem cell7_meet : iter 18 82448146 = iter 18 742033313 := by
  decide +kernel
/-- Cell 8 at j = 559: u = 419 + 559*512 = 286627, B = 165097234, arrivals 156/121. -/
theorem cell8_arrivals :
    iter 156 165097234 = 1 ∧ iter 121 1485875105 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 165097234 ↔ P 1485875105 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 165097234 ≠ iter k 1485875105 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 559: u = 675 + 559*1024 = 573091, B = 330100498, arrivals 130/157. -/
theorem cell9_arrivals :
    iter 130 330100498 = 1 ∧ iter 157 2970904481 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 330100498 ↔ P 2970904481 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 330100498 ≠ iter k 2970904481 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 559: u = 163 + 559*2048 = 1144995, B = 659517202, arrivals 169/131. -/
theorem cell10_arrivals :
    iter 169 659517202 = 1 ∧ iter 131 5935654817 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 659517202 ↔ P 5935654817 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 168, value 2. -/
theorem cell10_meet : iter 168 659517202 = iter 168 5935654817 := by
  decide +kernel
/-- Cell 11 at j = 559: u = 1187 + 559*4096 = 2290851, B = 1319530258, arrivals 189/189. -/
theorem cell11_arrivals :
    iter 189 1319530258 = 1 ∧ iter 189 11875772321 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1319530258 ↔ P 11875772321 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 109, value 9578. -/
theorem cell11_meet : iter 109 1319530258 = iter 109 11875772321 := by
  decide +kernel
/-- Cell 12 at j = 559: u = 7331 + 559*8192 = 4586659, B = 2641915666, arrivals 152/160. -/
theorem cell12_arrivals :
    iter 152 2641915666 = 1 ∧ iter 160 23777240993 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2641915666 ↔ P 23777240993 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 159, value 2. -/
theorem cell12_meet : iter 159 2641915666 = iter 159 23777240993 := by
  decide +kernel
/-- Cell 13 at j = 559: u = 3235 + 559*16384 = 9161891, B = 5277249298, arrivals 153/153. -/
theorem cell13_arrivals :
    iter 153 5277249298 = 1 ∧ iter 153 47495243681 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5277249298 ↔ P 47495243681 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 87, value 47. -/
theorem cell13_meet : iter 87 5277249298 = iter 87 47495243681 := by
  decide +kernel
/-- Cell 14 at j = 559: u = 11427 + 559*32768 = 18328739, B = 10557353746, arrivals 154/192. -/
theorem cell14_arrivals :
    iter 154 10557353746 = 1 ∧ iter 192 95016183713 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10557353746 ↔ P 95016183713 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 191, value 2. -/
theorem cell14_meet : iter 191 10557353746 = iter 191 95016183713 := by
  decide +kernel
/-- Cell 16 at j = 559: u = 27811 + 559*131072 = 73297059, B = 42219106066, arrivals 99/137. -/
theorem cell16_arrivals :
    iter 99 42219106066 = 1 ∧ iter 137 379971954593 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42219106066 ↔ P 379971954593 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 136, value 2. -/
theorem cell16_meet : iter 136 42219106066 = iter 136 379971954593 := by
  decide +kernel
/-- Cell 17 at j = 559: u = 224419 + 559*262144 = 146762915, B = 84535439122, arrivals 138/214. -/
theorem cell17_arrivals :
    iter 138 84535439122 = 1 ∧ iter 214 760818952097 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84535439122 ↔ P 760818952097 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 213, value 2. -/
theorem cell17_meet : iter 213 84535439122 = iter 213 760818952097 := by
  decide +kernel
/-- Cell 18 at j = 559: u = 93347 + 559*524288 = 293170339, B = 168866115346, arrivals 150/150. -/
theorem cell18_arrivals :
    iter 150 168866115346 = 1 ∧ iter 150 1519795038113 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 168866115346 ↔ P 1519795038113 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 83, value 70760. -/
theorem cell18_meet : iter 83 168866115346 = iter 83 1519795038113 := by
  decide +kernel
/-- Cell 28 at j = 559: u = 409824419 + 559*452984832 = 253628345507, B = 146089927012114, arrivals 171/171. -/
theorem cell28_arrivals :
    iter 171 146089927012114 = 1 ∧ iter 171 1314809343109025 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146089927012114 ↔ P 1314809343109025 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 41, value 25737895595. -/
theorem cell28_meet : iter 41 146089927012114 = iter 41 1314809343109025 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 559: [1, 3, 4, 8, 9]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1288594 ≠ iter k 11597345 ∧
    iter k 5158162 ≠ iter k 46423457 ∧
    iter k 10314514 ≠ iter k 92830625 ∧
    iter k 165097234 ≠ iter k 1485875105 ∧
    iter k 330100498 ≠ iter k 2970904481 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell8_never_meet k, cell9_never_meet k⟩

end GuardedOutstandingJ559
