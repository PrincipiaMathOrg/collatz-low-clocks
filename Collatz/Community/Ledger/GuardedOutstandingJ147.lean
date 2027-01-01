set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 147.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 147, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 147 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 147.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ147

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










/-- Cell 0 at j = 147: u = 0 + 147*2 = 294, B = 169426, arrivals 89/57. -/
theorem cell0_arrivals :
    iter 89 169426 = 1 ∧ iter 57 1524833 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 169426 ↔ P 1524833 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 88, value 2. -/
theorem cell0_meet : iter 88 169426 = iter 88 1524833 := by
  decide +kernel
/-- Cell 1 at j = 147: u = 1 + 147*4 = 589, B = 339346, arrivals 90/44. -/
theorem cell1_arrivals :
    iter 90 339346 = 1 ∧ iter 44 3054113 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 339346 ↔ P 3054113 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 89, value 2. -/
theorem cell1_meet : iter 89 339346 = iter 89 3054113 := by
  decide +kernel
/-- Cell 2 at j = 147: u = 7 + 147*8 = 1183, B = 681490, arrivals 72/148. -/
theorem cell2_arrivals :
    iter 72 681490 = 1 ∧ iter 148 6133409 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 681490 ↔ P 6133409 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 147, value 2. -/
theorem cell2_meet : iter 147 681490 = iter 147 6133409 := by
  decide +kernel
/-- Cell 3 at j = 147: u = 11 + 147*16 = 2363, B = 1361170, arrivals 149/95. -/
theorem cell3_arrivals :
    iter 149 1361170 = 1 ∧ iter 95 12250529 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1361170 ↔ P 12250529 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 148, value 2. -/
theorem cell3_meet : iter 148 1361170 = iter 148 12250529 := by
  decide +kernel
/-- Cell 4 at j = 147: u = 19 + 147*32 = 4723, B = 2720530, arrivals 188/96. -/
theorem cell4_arrivals :
    iter 188 2720530 = 1 ∧ iter 96 24484769 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2720530 ↔ P 24484769 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 187, value 2. -/
theorem cell4_meet : iter 187 2720530 = iter 187 24484769 := by
  decide +kernel
/-- Cell 5 at j = 147: u = 3 + 147*64 = 9411, B = 5420818, arrivals 78/116. -/
theorem cell5_arrivals :
    iter 78 5420818 = 1 ∧ iter 116 48787361 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5420818 ↔ P 48787361 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 115, value 2. -/
theorem cell5_meet : iter 115 5420818 = iter 115 48787361 := by
  decide +kernel
/-- Cell 6 at j = 147: u = 99 + 147*128 = 18915, B = 10895122, arrivals 114/114. -/
theorem cell6_arrivals :
    iter 114 10895122 = 1 ∧ iter 114 98056097 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10895122 ↔ P 98056097 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 87, value 209. -/
theorem cell6_meet : iter 87 10895122 = iter 87 98056097 := by
  decide +kernel
/-- Cell 7 at j = 147: u = 35 + 147*256 = 37667, B = 21696274, arrivals 96/96. -/
theorem cell7_arrivals :
    iter 96 21696274 = 1 ∧ iter 96 195266465 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21696274 ↔ P 195266465 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 7330763. -/
theorem cell7_meet : iter 19 21696274 = iter 19 195266465 := by
  decide +kernel
/-- Cell 8 at j = 147: u = 419 + 147*512 = 75683, B = 43593490, arrivals 154/154. -/
theorem cell8_arrivals :
    iter 154 43593490 = 1 ∧ iter 154 392341409 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43593490 ↔ P 392341409 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 63, value 974. -/
theorem cell8_meet : iter 63 43593490 = iter 63 392341409 := by
  decide +kernel
/-- Cell 9 at j = 147: u = 675 + 147*1024 = 151203, B = 87093010, arrivals 128/117. -/
theorem cell9_arrivals :
    iter 128 87093010 = 1 ∧ iter 117 783837089 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87093010 ↔ P 783837089 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 87093010 ≠ iter k 783837089 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 147: u = 163 + 147*2048 = 301219, B = 173502226, arrivals 83/148. -/
theorem cell10_arrivals :
    iter 83 173502226 = 1 ∧ iter 148 1561520033 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 173502226 ↔ P 1561520033 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 173502226 ≠ iter k 1561520033 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 147: u = 1187 + 147*4096 = 603299, B = 347500306, arrivals 92/138. -/
theorem cell11_arrivals :
    iter 92 347500306 = 1 ∧ iter 138 3127502753 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 347500306 ↔ P 3127502753 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 137, value 2. -/
theorem cell11_meet : iter 137 347500306 = iter 137 3127502753 := by
  decide +kernel
/-- Cell 12 at j = 147: u = 7331 + 147*8192 = 1211555, B = 697855762, arrivals 120/120. -/
theorem cell12_arrivals :
    iter 120 697855762 = 1 ∧ iter 120 6280701857 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 697855762 ↔ P 6280701857 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 75, value 2774. -/
theorem cell12_meet : iter 75 697855762 = iter 75 6280701857 := by
  decide +kernel
/-- Cell 13 at j = 147: u = 3235 + 147*16384 = 2411683, B = 1389129490, arrivals 151/140. -/
theorem cell13_arrivals :
    iter 151 1389129490 = 1 ∧ iter 140 12502165409 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1389129490 ↔ P 12502165409 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 1389129490 ≠ iter k 12502165409 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 147: u = 11427 + 147*32768 = 4828323, B = 2781114130, arrivals 152/206. -/
theorem cell14_arrivals :
    iter 152 2781114130 = 1 ∧ iter 206 25030027169 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2781114130 ↔ P 25030027169 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 205, value 2. -/
theorem cell14_meet : iter 205 2781114130 = iter 205 25030027169 := by
  decide +kernel
/-- Cell 16 at j = 147: u = 27811 + 147*131072 = 19295395, B = 11114147602, arrivals 227/181. -/
theorem cell16_arrivals :
    iter 227 11114147602 = 1 ∧ iter 181 100027328417 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11114147602 ↔ P 100027328417 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 226, value 2. -/
theorem cell16_meet : iter 226 11114147602 = iter 226 100027328417 := by
  decide +kernel
/-- Cell 17 at j = 147: u = 224419 + 147*262144 = 38759587, B = 22325522194, arrivals 171/293. -/
theorem cell17_arrivals :
    iter 171 22325522194 = 1 ∧ iter 293 200929699745 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22325522194 ↔ P 200929699745 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 292, value 2. -/
theorem cell17_meet : iter 292 22325522194 = iter 292 200929699745 := by
  decide +kernel
/-- Cell 18 at j = 147: u = 93347 + 147*524288 = 77163683, B = 44446281490, arrivals 164/145. -/
theorem cell18_arrivals :
    iter 164 44446281490 = 1 ∧ iter 145 400016533409 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44446281490 ↔ P 400016533409 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 44446281490 ≠ iter k 400016533409 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 147: u = 409824419 + 147*452984832 = 66998594723, B = 38591190560530, arrivals 169/169. -/
theorem cell28_arrivals :
    iter 169 38591190560530 = 1 ∧ iter 169 347320715044769 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38591190560530 ↔ P 347320715044769 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 66, value 107682743. -/
theorem cell28_meet : iter 66 38591190560530 = iter 66 347320715044769 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 147: [9, 10, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 87093010 ≠ iter k 783837089 ∧
    iter k 173502226 ≠ iter k 1561520033 ∧
    iter k 1389129490 ≠ iter k 12502165409 ∧
    iter k 44446281490 ≠ iter k 400016533409 :=
  ⟨cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ147
