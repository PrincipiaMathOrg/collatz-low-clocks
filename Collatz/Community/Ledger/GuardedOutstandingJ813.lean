set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 813.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 813, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 813 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 813.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ813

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










/-- Cell 0 at j = 813: u = 0 + 813*2 = 1626, B = 936658, arrivals 104/74. -/
theorem cell0_arrivals :
    iter 104 936658 = 1 ∧ iter 74 8429921 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 936658 ↔ P 8429921 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 103, value 2. -/
theorem cell0_meet : iter 103 936658 = iter 103 8429921 := by
  decide +kernel
/-- Cell 1 at j = 813: u = 1 + 813*4 = 3253, B = 1873810, arrivals 75/105. -/
theorem cell1_arrivals :
    iter 75 1873810 = 1 ∧ iter 105 16864289 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1873810 ↔ P 16864289 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 104, value 2. -/
theorem cell1_meet : iter 104 1873810 = iter 104 16864289 := by
  decide +kernel
/-- Cell 2 at j = 813: u = 7 + 813*8 = 6511, B = 3750418, arrivals 87/179. -/
theorem cell2_arrivals :
    iter 87 3750418 = 1 ∧ iter 179 33753761 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3750418 ↔ P 33753761 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 178, value 2. -/
theorem cell2_meet : iter 178 3750418 = iter 178 33753761 := by
  decide +kernel
/-- Cell 3 at j = 813: u = 11 + 813*16 = 13019, B = 7499026, arrivals 77/80. -/
theorem cell3_arrivals :
    iter 77 7499026 = 1 ∧ iter 80 67491233 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7499026 ↔ P 67491233 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 7499026 ≠ iter k 67491233 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 813: u = 19 + 813*32 = 26035, B = 14996242, arrivals 78/92. -/
theorem cell4_arrivals :
    iter 78 14996242 = 1 ∧ iter 92 134966177 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14996242 ↔ P 134966177 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 91, value 2. -/
theorem cell4_meet : iter 91 14996242 = iter 91 134966177 := by
  decide +kernel
/-- Cell 5 at j = 813: u = 3 + 813*64 = 52035, B = 29972242, arrivals 144/79. -/
theorem cell5_arrivals :
    iter 144 29972242 = 1 ∧ iter 79 269750177 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29972242 ↔ P 269750177 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 29972242 ≠ iter k 269750177 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 813: u = 99 + 813*128 = 104163, B = 59997970, arrivals 202/83. -/
theorem cell6_arrivals :
    iter 202 59997970 = 1 ∧ iter 83 539981729 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59997970 ↔ P 539981729 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 59997970 ≠ iter k 539981729 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 813: u = 35 + 813*256 = 208163, B = 119901970, arrivals 279/81. -/
theorem cell7_arrivals :
    iter 279 119901970 = 1 ∧ iter 81 1079117729 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119901970 ↔ P 1079117729 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 278, value 2. -/
theorem cell7_meet : iter 278 119901970 = iter 278 1079117729 := by
  decide +kernel
/-- Cell 8 at j = 813: u = 419 + 813*512 = 416675, B = 240004882, arrivals 120/185. -/
theorem cell8_arrivals :
    iter 120 240004882 = 1 ∧ iter 185 2160043937 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 240004882 ↔ P 2160043937 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 240004882 ≠ iter k 2160043937 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 813: u = 675 + 813*1024 = 833187, B = 479915794, arrivals 83/213. -/
theorem cell9_arrivals :
    iter 83 479915794 = 1 ∧ iter 213 4319242145 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 479915794 ↔ P 4319242145 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 212, value 2. -/
theorem cell9_meet : iter 212 479915794 = iter 212 4319242145 := by
  decide +kernel
/-- Cell 10 at j = 813: u = 163 + 813*2048 = 1665187, B = 959147794, arrivals 114/179. -/
theorem cell10_arrivals :
    iter 114 959147794 = 1 ∧ iter 179 8632330145 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 959147794 ↔ P 8632330145 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 959147794 ≠ iter k 8632330145 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 813: u = 1187 + 813*4096 = 3331235, B = 1918791442, arrivals 99/161. -/
theorem cell11_arrivals :
    iter 99 1918791442 = 1 ∧ iter 161 17269122977 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1918791442 ↔ P 17269122977 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 160, value 2. -/
theorem cell11_meet : iter 160 1918791442 = iter 160 17269122977 := by
  decide +kernel
/-- Cell 12 at j = 813: u = 7331 + 813*8192 = 6667427, B = 3840438034, arrivals 189/154. -/
theorem cell12_arrivals :
    iter 189 3840438034 = 1 ∧ iter 154 34563942305 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3840438034 ↔ P 34563942305 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3840438034 ≠ iter k 34563942305 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 813: u = 3235 + 813*16384 = 13323427, B = 7674294034, arrivals 228/163. -/
theorem cell13_arrivals :
    iter 228 7674294034 = 1 ∧ iter 163 69068646305 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7674294034 ↔ P 69068646305 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 7674294034 ≠ iter k 69068646305 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 813: u = 11427 + 813*32768 = 26651811, B = 15351443218, arrivals 202/218. -/
theorem cell14_arrivals :
    iter 202 15351443218 = 1 ∧ iter 218 138162988961 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15351443218 ↔ P 138162988961 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 217, value 2. -/
theorem cell14_meet : iter 217 15351443218 = iter 217 138162988961 := by
  decide +kernel
/-- Cell 16 at j = 813: u = 27811 + 813*131072 = 106589347, B = 61395463954, arrivals 231/158. -/
theorem cell16_arrivals :
    iter 231 61395463954 = 1 ∧ iter 158 552559175585 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61395463954 ↔ P 552559175585 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 61395463954 ≠ iter k 552559175585 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 813: u = 224419 + 813*262144 = 213347491, B = 122888154898, arrivals 121/232. -/
theorem cell17_arrivals :
    iter 121 122888154898 = 1 ∧ iter 232 1105993394081 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122888154898 ↔ P 1105993394081 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 122888154898 ≠ iter k 1105993394081 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 813: u = 93347 + 813*524288 = 426339491, B = 245571546898, arrivals 233/190. -/
theorem cell18_arrivals :
    iter 233 245571546898 = 1 ∧ iter 190 2210143922081 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 245571546898 ↔ P 2210143922081 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 245571546898 ≠ iter k 2210143922081 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 813: u = 409824419 + 813*452984832 = 368686492835, B = 212363419873042, arrivals 200/219. -/
theorem cell28_arrivals :
    iter 200 212363419873042 = 1 ∧ iter 219 1911270778857377 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 212363419873042 ↔ P 1911270778857377 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 212363419873042 ≠ iter k 1911270778857377 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 813: [3, 5, 6, 8, 10, 12, 13, 16, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7499026 ≠ iter k 67491233 ∧
    iter k 29972242 ≠ iter k 269750177 ∧
    iter k 59997970 ≠ iter k 539981729 ∧
    iter k 240004882 ≠ iter k 2160043937 ∧
    iter k 959147794 ≠ iter k 8632330145 ∧
    iter k 3840438034 ≠ iter k 34563942305 ∧
    iter k 7674294034 ≠ iter k 69068646305 ∧
    iter k 61395463954 ≠ iter k 552559175585 ∧
    iter k 122888154898 ≠ iter k 1105993394081 ∧
    iter k 245571546898 ≠ iter k 2210143922081 ∧
    iter k 212363419873042 ≠ iter k 1911270778857377 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ813
