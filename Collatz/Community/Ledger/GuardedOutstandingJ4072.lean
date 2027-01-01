set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4072.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4072, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4072 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4072.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4072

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










/-- Cell 0 at j = 4072: u = 0 + 4072*2 = 8144, B = 4691026, arrivals 135/73. -/
theorem cell0_arrivals :
    iter 135 4691026 = 1 ∧ iter 73 42219233 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4691026 ↔ P 42219233 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 134, value 2. -/
theorem cell0_meet : iter 134 4691026 = iter 134 42219233 := by
  decide +kernel
/-- Cell 1 at j = 4072: u = 1 + 4072*4 = 16289, B = 9382546, arrivals 136/136. -/
theorem cell1_arrivals :
    iter 136 9382546 = 1 ∧ iter 136 84442913 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9382546 ↔ P 84442913 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 25, value 445808. -/
theorem cell1_meet : iter 25 9382546 = iter 25 84442913 := by
  decide +kernel
/-- Cell 2 at j = 4072: u = 7 + 4072*8 = 32583, B = 18767890, arrivals 105/129. -/
theorem cell2_arrivals :
    iter 105 18767890 = 1 ∧ iter 129 168911009 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18767890 ↔ P 168911009 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 128, value 2. -/
theorem cell2_meet : iter 128 18767890 = iter 128 168911009 := by
  decide +kernel
/-- Cell 3 at j = 4072: u = 11 + 4072*16 = 65163, B = 37533970, arrivals 122/206. -/
theorem cell3_arrivals :
    iter 122 37533970 = 1 ∧ iter 206 337805729 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37533970 ↔ P 337805729 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 205, value 2. -/
theorem cell3_meet : iter 205 37533970 = iter 205 337805729 := by
  decide +kernel
/-- Cell 4 at j = 4072: u = 19 + 4072*32 = 130323, B = 75066130, arrivals 77/107. -/
theorem cell4_arrivals :
    iter 77 75066130 = 1 ∧ iter 107 675595169 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75066130 ↔ P 675595169 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 106, value 2. -/
theorem cell4_meet : iter 106 75066130 = iter 106 675595169 := by
  decide +kernel
/-- Cell 5 at j = 4072: u = 3 + 4072*64 = 260611, B = 150112018, arrivals 197/140. -/
theorem cell5_arrivals :
    iter 197 150112018 = 1 ∧ iter 140 1351008161 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150112018 ↔ P 1351008161 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 150112018 ≠ iter k 1351008161 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 4072: u = 99 + 4072*128 = 521315, B = 300277522, arrivals 125/152. -/
theorem cell6_arrivals :
    iter 125 300277522 = 1 ∧ iter 152 2702497697 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 300277522 ↔ P 2702497697 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 300277522 ≠ iter k 2702497697 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4072: u = 35 + 4072*256 = 1042467, B = 600461074, arrivals 153/153. -/
theorem cell7_arrivals :
    iter 153 600461074 = 1 ∧ iter 153 5404149665 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 600461074 ↔ P 5404149665 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 60113909. -/
theorem cell7_meet : iter 16 600461074 = iter 16 5404149665 := by
  decide +kernel
/-- Cell 8 at j = 4072: u = 419 + 4072*512 = 2085283, B = 1201123090, arrivals 284/284. -/
theorem cell8_arrivals :
    iter 284 1201123090 = 1 ∧ iter 284 10810107809 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1201123090 ↔ P 10810107809 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 90185951. -/
theorem cell8_meet : iter 18 1201123090 = iter 18 10810107809 := by
  decide +kernel
/-- Cell 9 at j = 4072: u = 675 + 4072*1024 = 4170403, B = 2402152210, arrivals 98/98. -/
theorem cell9_arrivals :
    iter 98 2402152210 = 1 ∧ iter 98 21619369889 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2402152210 ↔ P 21619369889 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 76091420. -/
theorem cell9_meet : iter 24 2402152210 = iter 24 21619369889 := by
  decide +kernel
/-- Cell 10 at j = 4072: u = 163 + 4072*2048 = 8339619, B = 4803620626, arrivals 137/145. -/
theorem cell10_arrivals :
    iter 137 4803620626 = 1 ∧ iter 145 43232585633 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4803620626 ↔ P 43232585633 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 144, value 2. -/
theorem cell10_meet : iter 144 4803620626 = iter 144 43232585633 := by
  decide +kernel
/-- Cell 11 at j = 4072: u = 1187 + 4072*4096 = 16680099, B = 9607737106, arrivals 157/157. -/
theorem cell11_arrivals :
    iter 157 9607737106 = 1 ∧ iter 157 86469633953 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9607737106 ↔ P 86469633953 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 29, value 28531694. -/
theorem cell11_meet : iter 29 9607737106 = iter 29 86469633953 := by
  decide +kernel
/-- Cell 12 at j = 4072: u = 7331 + 4072*8192 = 33365155, B = 19218329362, arrivals 139/131. -/
theorem cell12_arrivals :
    iter 139 19218329362 = 1 ∧ iter 131 172964964257 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19218329362 ↔ P 172964964257 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 138, value 2. -/
theorem cell12_meet : iter 138 19218329362 = iter 138 172964964257 := by
  decide +kernel
/-- Cell 13 at j = 4072: u = 3235 + 4072*16384 = 66718883, B = 38430076690, arrivals 197/140. -/
theorem cell13_arrivals :
    iter 197 38430076690 = 1 ∧ iter 140 345870690209 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38430076690 ↔ P 345870690209 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 38430076690 ≠ iter k 345870690209 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4072: u = 11427 + 4072*32768 = 133442723, B = 76863008530, arrivals 244/187. -/
theorem cell14_arrivals :
    iter 244 76863008530 = 1 ∧ iter 187 691767076769 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76863008530 ↔ P 691767076769 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 76863008530 ≠ iter k 691767076769 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4072: u = 27811 + 4072*131072 = 533752995, B = 307441725202, arrivals 143/227. -/
theorem cell16_arrivals :
    iter 143 307441725202 = 1 ∧ iter 227 2766975526817 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 307441725202 ↔ P 2766975526817 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 226, value 2. -/
theorem cell16_meet : iter 226 307441725202 = iter 226 2766975526817 := by
  decide +kernel
/-- Cell 17 at j = 4072: u = 224419 + 4072*262144 = 1067674787, B = 614980677394, arrivals 144/220. -/
theorem cell17_arrivals :
    iter 144 614980677394 = 1 ∧ iter 220 5534826096545 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 614980677394 ↔ P 5534826096545 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 219, value 2. -/
theorem cell17_meet : iter 219 614980677394 = iter 219 5534826096545 := by
  decide +kernel
/-- Cell 18 at j = 4072: u = 93347 + 4072*524288 = 2134994083, B = 1229756591890, arrivals 153/153. -/
theorem cell18_arrivals :
    iter 153 1229756591890 = 1 ∧ iter 153 11067809327009 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1229756591890 ↔ P 11067809327009 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 108, value 220358. -/
theorem cell18_meet : iter 108 1229756591890 = iter 108 11067809327009 := by
  decide +kernel
/-- Cell 28 at j = 4072: u = 409824419 + 4072*452984832 = 1844964060323, B = 1062699298746130, arrivals 253/337. -/
theorem cell28_arrivals :
    iter 253 1062699298746130 = 1 ∧ iter 337 9564293688715169 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1062699298746130 ↔ P 9564293688715169 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 336, value 2. -/
theorem cell28_meet : iter 336 1062699298746130 = iter 336 9564293688715169 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 4072: [5, 6, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 150112018 ≠ iter k 1351008161 ∧
    iter k 300277522 ≠ iter k 2702497697 ∧
    iter k 38430076690 ≠ iter k 345870690209 ∧
    iter k 76863008530 ≠ iter k 691767076769 :=
  ⟨cell5_never_meet k, cell6_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ4072
