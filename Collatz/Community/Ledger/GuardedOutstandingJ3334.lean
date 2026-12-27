set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3334.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3334, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3334 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3334.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3334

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










/-- Cell 0 at j = 3334: u = 0 + 3334*2 = 6668, B = 3840850, arrivals 68/160. -/
theorem cell0_arrivals :
    iter 68 3840850 = 1 ∧ iter 160 34567649 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3840850 ↔ P 34567649 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 159, value 2. -/
theorem cell0_meet : iter 159 3840850 = iter 159 34567649 := by
  decide +kernel
/-- Cell 1 at j = 3334: u = 1 + 3334*4 = 13337, B = 7682194, arrivals 69/153. -/
theorem cell1_arrivals :
    iter 69 7682194 = 1 ∧ iter 153 69139745 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7682194 ↔ P 69139745 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 152, value 2. -/
theorem cell1_meet : iter 152 7682194 = iter 152 69139745 := by
  decide +kernel
/-- Cell 2 at j = 3334: u = 7 + 3334*8 = 26679, B = 15367186, arrivals 86/154. -/
theorem cell2_arrivals :
    iter 86 15367186 = 1 ∧ iter 154 138304673 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15367186 ↔ P 138304673 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 153, value 2. -/
theorem cell2_meet : iter 153 15367186 = iter 153 138304673 := by
  decide +kernel
/-- Cell 3 at j = 3334: u = 11 + 3334*16 = 53355, B = 30732562, arrivals 139/139. -/
theorem cell3_arrivals :
    iter 139 30732562 = 1 ∧ iter 139 276593057 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30732562 ↔ P 276593057 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 85, value 570314. -/
theorem cell3_meet : iter 85 30732562 = iter 85 276593057 := by
  decide +kernel
/-- Cell 4 at j = 3334: u = 19 + 3334*32 = 106707, B = 61463314, arrivals 56/145. -/
theorem cell4_arrivals :
    iter 56 61463314 = 1 ∧ iter 145 553169825 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61463314 ↔ P 553169825 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 61463314 ≠ iter k 553169825 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3334: u = 3 + 3334*64 = 213379, B = 122906386, arrivals 89/165. -/
theorem cell5_arrivals :
    iter 89 122906386 = 1 ∧ iter 165 1106157473 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122906386 ↔ P 1106157473 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 164, value 2. -/
theorem cell5_meet : iter 164 122906386 = iter 164 1106157473 := by
  decide +kernel
/-- Cell 6 at j = 3334: u = 99 + 3334*128 = 426851, B = 245866258, arrivals 158/158. -/
theorem cell6_arrivals :
    iter 158 245866258 = 1 ∧ iter 158 2212796321 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 245866258 ↔ P 2212796321 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 129, value 911. -/
theorem cell6_meet : iter 129 245866258 = iter 129 2212796321 := by
  decide +kernel
/-- Cell 7 at j = 3334: u = 35 + 3334*256 = 853539, B = 491638546, arrivals 140/75. -/
theorem cell7_arrivals :
    iter 140 491638546 = 1 ∧ iter 75 4424746913 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 491638546 ↔ P 4424746913 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 491638546 ≠ iter k 4424746913 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3334: u = 419 + 3334*512 = 1707427, B = 983478034, arrivals 206/206. -/
theorem cell8_arrivals :
    iter 206 983478034 = 1 ∧ iter 206 8851302305 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 983478034 ↔ P 8851302305 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 29, value 8761781. -/
theorem cell8_meet : iter 29 983478034 = iter 29 8851302305 := by
  decide +kernel
/-- Cell 9 at j = 3334: u = 675 + 3334*1024 = 3414691, B = 1966862098, arrivals 150/234. -/
theorem cell9_arrivals :
    iter 150 1966862098 = 1 ∧ iter 234 17701758881 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1966862098 ↔ P 17701758881 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 233, value 2. -/
theorem cell9_meet : iter 233 1966862098 = iter 233 17701758881 := by
  decide +kernel
/-- Cell 10 at j = 3334: u = 163 + 3334*2048 = 6828195, B = 3933040402, arrivals 235/235. -/
theorem cell10_arrivals :
    iter 235 3933040402 = 1 ∧ iter 235 35397363617 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3933040402 ↔ P 35397363617 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 134, value 4070. -/
theorem cell10_meet : iter 134 3933040402 = iter 134 35397363617 := by
  decide +kernel
/-- Cell 11 at j = 3334: u = 1187 + 3334*4096 = 13657251, B = 7866576658, arrivals 236/236. -/
theorem cell11_arrivals :
    iter 236 7866576658 = 1 ∧ iter 236 70799189921 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7866576658 ↔ P 70799189921 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 117, value 54191. -/
theorem cell11_meet : iter 117 7866576658 = iter 117 70799189921 := by
  decide +kernel
/-- Cell 12 at j = 3334: u = 7331 + 3334*8192 = 27319459, B = 15736008466, arrivals 88/210. -/
theorem cell12_arrivals :
    iter 88 15736008466 = 1 ∧ iter 210 141624076193 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15736008466 ↔ P 141624076193 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 209, value 2. -/
theorem cell12_meet : iter 209 15736008466 = iter 209 141624076193 := by
  decide +kernel
/-- Cell 13 at j = 3334: u = 3235 + 3334*16384 = 54627491, B = 31465434898, arrivals 238/238. -/
theorem cell13_arrivals :
    iter 238 31465434898 = 1 ∧ iter 238 283188914081 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31465434898 ↔ P 283188914081 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 68, value 5333816. -/
theorem cell13_meet : iter 68 31465434898 = iter 68 283188914081 := by
  decide +kernel
/-- Cell 14 at j = 3334: u = 11427 + 3334*32768 = 109259939, B = 62933724946, arrivals 220/201. -/
theorem cell14_arrivals :
    iter 220 62933724946 = 1 ∧ iter 201 566403524513 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62933724946 ↔ P 566403524513 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 62933724946 ≠ iter k 566403524513 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3334: u = 27811 + 3334*131072 = 437021859, B = 251724590866, arrivals 268/241. -/
theorem cell16_arrivals :
    iter 268 251724590866 = 1 ∧ iter 241 2265521317793 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 251724590866 ↔ P 2265521317793 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 251724590866 ≠ iter k 2265521317793 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3334: u = 224419 + 3334*262144 = 874212515, B = 503546408722, arrivals 215/215. -/
theorem cell17_arrivals :
    iter 215 503546408722 = 1 ∧ iter 215 4531917678497 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 503546408722 ↔ P 4531917678497 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 116, value 2312480. -/
theorem cell17_meet : iter 116 503546408722 = iter 116 4531917678497 := by
  decide +kernel
/-- Cell 18 at j = 3334: u = 93347 + 3334*524288 = 1748069539, B = 1006888054546, arrivals 243/170. -/
theorem cell18_arrivals :
    iter 243 1006888054546 = 1 ∧ iter 170 9061992490913 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1006888054546 ↔ P 9061992490913 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1006888054546 ≠ iter k 9061992490913 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3334: u = 409824419 + 3334*452984832 = 1510661254307, B = 870140882480914, arrivals 210/159. -/
theorem cell28_arrivals :
    iter 210 870140882480914 = 1 ∧ iter 159 7831267942328225 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 870140882480914 ↔ P 7831267942328225 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 870140882480914 ≠ iter k 7831267942328225 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 3334: [4, 7, 14, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 61463314 ≠ iter k 553169825 ∧
    iter k 491638546 ≠ iter k 4424746913 ∧
    iter k 62933724946 ≠ iter k 566403524513 ∧
    iter k 251724590866 ≠ iter k 2265521317793 ∧
    iter k 1006888054546 ≠ iter k 9061992490913 ∧
    iter k 870140882480914 ≠ iter k 7831267942328225 :=
  ⟨cell4_never_meet k, cell7_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3334
