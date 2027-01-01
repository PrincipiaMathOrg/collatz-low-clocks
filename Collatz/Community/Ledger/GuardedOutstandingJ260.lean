set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 260.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 260, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 260 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 260.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ260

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










/-- Cell 0 at j = 260: u = 0 + 260*2 = 520, B = 299602, arrivals 131/169. -/
theorem cell0_arrivals :
    iter 131 299602 = 1 ∧ iter 169 2696417 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 299602 ↔ P 2696417 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 168, value 2. -/
theorem cell0_meet : iter 168 299602 = iter 168 2696417 := by
  decide +kernel
/-- Cell 1 at j = 260: u = 1 + 260*4 = 1041, B = 599698, arrivals 132/113. -/
theorem cell1_arrivals :
    iter 132 599698 = 1 ∧ iter 113 5397281 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 599698 ↔ P 5397281 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 599698 ≠ iter k 5397281 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 260: u = 7 + 260*8 = 2087, B = 1202194, arrivals 63/152. -/
theorem cell2_arrivals :
    iter 63 1202194 = 1 ∧ iter 152 10819745 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1202194 ↔ P 10819745 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1202194 ≠ iter k 10819745 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 260: u = 11 + 260*16 = 4171, B = 2402578, arrivals 153/153. -/
theorem cell3_arrivals :
    iter 153 2402578 = 1 ∧ iter 153 21623201 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2402578 ↔ P 21623201 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 43, value 25715. -/
theorem cell3_meet : iter 43 2402578 = iter 43 21623201 := by
  decide +kernel
/-- Cell 4 at j = 260: u = 19 + 260*32 = 8339, B = 4803346, arrivals 97/97. -/
theorem cell4_arrivals :
    iter 97 4803346 = 1 ∧ iter 97 43230113 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4803346 ↔ P 43230113 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 22, value 202871. -/
theorem cell4_meet : iter 22 4803346 = iter 22 43230113 := by
  decide +kernel
/-- Cell 5 at j = 260: u = 3 + 260*64 = 16643, B = 9586450, arrivals 193/82. -/
theorem cell5_arrivals :
    iter 193 9586450 = 1 ∧ iter 82 86278049 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9586450 ↔ P 86278049 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 9586450 ≠ iter k 86278049 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 260: u = 99 + 260*128 = 33379, B = 19226386, arrivals 83/102. -/
theorem cell6_arrivals :
    iter 83 19226386 = 1 ∧ iter 102 173037473 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19226386 ↔ P 173037473 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 19226386 ≠ iter k 173037473 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 260: u = 35 + 260*256 = 66595, B = 38358802, arrivals 130/130. -/
theorem cell7_arrivals :
    iter 130 38358802 = 1 ∧ iter 130 345229217 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38358802 ↔ P 345229217 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 3840212. -/
theorem cell7_meet : iter 16 38358802 = iter 16 345229217 := by
  decide +kernel
/-- Cell 8 at j = 260: u = 419 + 260*512 = 133539, B = 76918546, arrivals 120/69. -/
theorem cell8_arrivals :
    iter 120 76918546 = 1 ∧ iter 69 692266913 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76918546 ↔ P 692266913 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 76918546 ≠ iter k 692266913 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 260: u = 675 + 260*1024 = 266915, B = 153743122, arrivals 140/140. -/
theorem cell9_arrivals :
    iter 140 153743122 = 1 ∧ iter 140 1383688097 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153743122 ↔ P 1383688097 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 54, value 65081. -/
theorem cell9_meet : iter 54 153743122 = iter 54 1383688097 := by
  decide +kernel
/-- Cell 10 at j = 260: u = 163 + 260*2048 = 532643, B = 306802450, arrivals 71/152. -/
theorem cell10_arrivals :
    iter 71 306802450 = 1 ∧ iter 152 2761222049 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 306802450 ↔ P 2761222049 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 306802450 ≠ iter k 2761222049 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 260: u = 1187 + 260*4096 = 1066147, B = 614100754, arrivals 172/172. -/
theorem cell11_arrivals :
    iter 172 614100754 = 1 ∧ iter 172 5526906785 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 614100754 ↔ P 5526906785 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 27, value 21884033. -/
theorem cell11_meet : iter 27 614100754 = iter 27 5526906785 := by
  decide +kernel
/-- Cell 12 at j = 260: u = 7331 + 260*8192 = 2137251, B = 1231056658, arrivals 105/157. -/
theorem cell12_arrivals :
    iter 105 1231056658 = 1 ∧ iter 157 11079509921 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1231056658 ↔ P 11079509921 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 156, value 2. -/
theorem cell12_meet : iter 156 1231056658 = iter 156 11079509921 := by
  decide +kernel
/-- Cell 13 at j = 260: u = 3235 + 260*16384 = 4263075, B = 2455531282, arrivals 90/247. -/
theorem cell13_arrivals :
    iter 90 2455531282 = 1 ∧ iter 247 22099781537 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2455531282 ↔ P 22099781537 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 2455531282 ≠ iter k 22099781537 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 260: u = 11427 + 260*32768 = 8531107, B = 4913917714, arrivals 156/156. -/
theorem cell14_arrivals :
    iter 156 4913917714 = 1 ∧ iter 156 44225259425 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4913917714 ↔ P 44225259425 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 86, value 6950. -/
theorem cell14_meet : iter 86 4913917714 = iter 86 44225259425 := by
  decide +kernel
/-- Cell 16 at j = 260: u = 27811 + 260*131072 = 34106531, B = 19645361938, arrivals 147/158. -/
theorem cell16_arrivals :
    iter 147 19645361938 = 1 ∧ iter 158 176808257441 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19645361938 ↔ P 176808257441 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 19645361938 ≠ iter k 176808257441 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 260: u = 224419 + 260*262144 = 68381859, B = 39387950866, arrivals 194/186. -/
theorem cell17_arrivals :
    iter 194 39387950866 = 1 ∧ iter 186 354491557793 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39387950866 ↔ P 354491557793 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 193, value 2. -/
theorem cell17_meet : iter 193 39387950866 = iter 193 354491557793 := by
  decide +kernel
/-- Cell 18 at j = 260: u = 93347 + 260*524288 = 136408227, B = 78571138834, arrivals 122/122. -/
theorem cell18_arrivals :
    iter 122 78571138834 = 1 ∧ iter 122 707140249505 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78571138834 ↔ P 707140249505 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 47, value 5839823. -/
theorem cell18_meet : iter 47 78571138834 = iter 47 707140249505 := by
  decide +kernel
/-- Cell 28 at j = 260: u = 409824419 + 260*452984832 = 118185880739, B = 68075067305746, arrivals 200/200. -/
theorem cell28_arrivals :
    iter 200 68075067305746 = 1 ∧ iter 200 612675605751713 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68075067305746 ↔ P 612675605751713 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 145, value 3827. -/
theorem cell28_meet : iter 145 68075067305746 = iter 145 612675605751713 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 260: [1, 2, 5, 6, 8, 10, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 599698 ≠ iter k 5397281 ∧
    iter k 1202194 ≠ iter k 10819745 ∧
    iter k 9586450 ≠ iter k 86278049 ∧
    iter k 19226386 ≠ iter k 173037473 ∧
    iter k 76918546 ≠ iter k 692266913 ∧
    iter k 306802450 ≠ iter k 2761222049 ∧
    iter k 2455531282 ≠ iter k 22099781537 ∧
    iter k 19645361938 ≠ iter k 176808257441 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell10_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ260
