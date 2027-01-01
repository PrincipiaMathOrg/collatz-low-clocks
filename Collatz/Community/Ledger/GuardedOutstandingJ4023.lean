set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4023.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4023, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4023 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4023.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4023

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










/-- Cell 0 at j = 4023: u = 0 + 4023*2 = 8046, B = 4634578, arrivals 135/135. -/
theorem cell0_arrivals :
    iter 135 4634578 = 1 ∧ iter 135 41711201 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4634578 ↔ P 41711201 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 66, value 3143. -/
theorem cell0_meet : iter 66 4634578 = iter 66 41711201 := by
  decide +kernel
/-- Cell 1 at j = 4023: u = 1 + 4023*4 = 16093, B = 9269650, arrivals 101/128. -/
theorem cell1_arrivals :
    iter 101 9269650 = 1 ∧ iter 128 83426849 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9269650 ↔ P 83426849 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9269650 ≠ iter k 83426849 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4023: u = 7 + 4023*8 = 32191, B = 18542098, arrivals 140/94. -/
theorem cell2_arrivals :
    iter 140 18542098 = 1 ∧ iter 94 166878881 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18542098 ↔ P 166878881 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 139, value 2. -/
theorem cell2_meet : iter 139 18542098 = iter 139 166878881 := by
  decide +kernel
/-- Cell 3 at j = 4023: u = 11 + 4023*16 = 64379, B = 37082386, arrivals 111/214. -/
theorem cell3_arrivals :
    iter 111 37082386 = 1 ∧ iter 214 333741473 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37082386 ↔ P 333741473 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 37082386 ≠ iter k 333741473 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4023: u = 19 + 4023*32 = 128755, B = 74162962, arrivals 112/112. -/
theorem cell4_arrivals :
    iter 112 74162962 = 1 ∧ iter 112 667466657 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74162962 ↔ P 667466657 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 82, value 15104. -/
theorem cell4_meet : iter 82 74162962 = iter 82 667466657 := by
  decide +kernel
/-- Cell 5 at j = 4023: u = 3 + 4023*64 = 257475, B = 148305682, arrivals 159/132. -/
theorem cell5_arrivals :
    iter 159 148305682 = 1 ∧ iter 132 1334751137 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148305682 ↔ P 1334751137 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 148305682 ≠ iter k 1334751137 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 4023: u = 99 + 4023*128 = 515043, B = 296664850, arrivals 236/236. -/
theorem cell6_arrivals :
    iter 236 296664850 = 1 ∧ iter 236 2669983649 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 296664850 ↔ P 2669983649 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 29, value 7928939. -/
theorem cell6_meet : iter 29 296664850 = iter 29 2669983649 := by
  decide +kernel
/-- Cell 7 at j = 4023: u = 35 + 4023*256 = 1029923, B = 593235730, arrivals 134/218. -/
theorem cell7_arrivals :
    iter 134 593235730 = 1 ∧ iter 218 5339121569 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 593235730 ↔ P 5339121569 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 217, value 2. -/
theorem cell7_meet : iter 217 593235730 = iter 217 5339121569 := by
  decide +kernel
/-- Cell 8 at j = 4023: u = 419 + 4023*512 = 2060195, B = 1186672402, arrivals 154/154. -/
theorem cell8_arrivals :
    iter 154 1186672402 = 1 ∧ iter 154 10680051617 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1186672402 ↔ P 10680051617 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 27, value 126864407. -/
theorem cell8_meet : iter 27 1186672402 = iter 27 10680051617 := by
  decide +kernel
/-- Cell 9 at j = 4023: u = 675 + 4023*1024 = 4120227, B = 2373250834, arrivals 98/109. -/
theorem cell9_arrivals :
    iter 98 2373250834 = 1 ∧ iter 109 21359257505 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2373250834 ↔ P 21359257505 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2373250834 ≠ iter k 21359257505 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 4023: u = 163 + 4023*2048 = 8239267, B = 4745817874, arrivals 99/99. -/
theorem cell10_arrivals :
    iter 99 4745817874 = 1 ∧ iter 99 42712360865 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4745817874 ↔ P 42712360865 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 59, value 565013. -/
theorem cell10_meet : iter 59 4745817874 = iter 59 42712360865 := by
  decide +kernel
/-- Cell 11 at j = 4023: u = 1187 + 4023*4096 = 16479395, B = 9492131602, arrivals 146/222. -/
theorem cell11_arrivals :
    iter 146 9492131602 = 1 ∧ iter 222 85429184417 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9492131602 ↔ P 85429184417 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 221, value 2. -/
theorem cell11_meet : iter 221 9492131602 = iter 221 85429184417 := by
  decide +kernel
/-- Cell 12 at j = 4023: u = 7331 + 4023*8192 = 32963747, B = 18987118354, arrivals 85/288. -/
theorem cell12_arrivals :
    iter 85 18987118354 = 1 ∧ iter 288 170884065185 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18987118354 ↔ P 170884065185 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18987118354 ≠ iter k 170884065185 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4023: u = 3235 + 4023*16384 = 65916067, B = 37967654674, arrivals 121/224. -/
theorem cell13_arrivals :
    iter 121 37967654674 = 1 ∧ iter 224 341708892065 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37967654674 ↔ P 341708892065 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 37967654674 ≠ iter k 341708892065 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4023: u = 11427 + 4023*32768 = 131837091, B = 75938164498, arrivals 179/225. -/
theorem cell14_arrivals :
    iter 179 75938164498 = 1 ∧ iter 225 683443480481 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75938164498 ↔ P 683443480481 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 224, value 2. -/
theorem cell14_meet : iter 224 75938164498 = iter 224 683443480481 := by
  decide +kernel
/-- Cell 16 at j = 4023: u = 27811 + 4023*131072 = 527330467, B = 303742349074, arrivals 151/151. -/
theorem cell16_arrivals :
    iter 151 303742349074 = 1 ∧ iter 151 2733681141665 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 303742349074 ↔ P 2733681141665 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 33, value 507381131. -/
theorem cell16_meet : iter 33 303742349074 = iter 33 2733681141665 := by
  decide +kernel
/-- Cell 17 at j = 4023: u = 224419 + 4023*262144 = 1054829731, B = 607581925138, arrivals 155/228. -/
theorem cell17_arrivals :
    iter 155 607581925138 = 1 ∧ iter 228 5468237326241 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 607581925138 ↔ P 5468237326241 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 607581925138 ≠ iter k 5468237326241 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4023: u = 93347 + 4023*524288 = 2109303971, B = 1214959087378, arrivals 145/145. -/
theorem cell18_arrivals :
    iter 145 1214959087378 = 1 ∧ iter 145 10934631786401 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1214959087378 ↔ P 10934631786401 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 43, value 53512400. -/
theorem cell18_meet : iter 43 1214959087378 = iter 43 10934631786401 := by
  decide +kernel
/-- Cell 28 at j = 4023: u = 409824419 + 4023*452984832 = 1822767803555, B = 1049914254847762, arrivals 207/215. -/
theorem cell28_arrivals :
    iter 207 1049914254847762 = 1 ∧ iter 215 9449228293629857 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1049914254847762 ↔ P 9449228293629857 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 214, value 2. -/
theorem cell28_meet : iter 214 1049914254847762 = iter 214 9449228293629857 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 4023: [1, 3, 5, 9, 12, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9269650 ≠ iter k 83426849 ∧
    iter k 37082386 ≠ iter k 333741473 ∧
    iter k 148305682 ≠ iter k 1334751137 ∧
    iter k 2373250834 ≠ iter k 21359257505 ∧
    iter k 18987118354 ≠ iter k 170884065185 ∧
    iter k 37967654674 ≠ iter k 341708892065 ∧
    iter k 607581925138 ≠ iter k 5468237326241 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ4023
