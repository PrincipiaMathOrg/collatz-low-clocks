set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3935.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3935, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3935 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3935.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3935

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










/-- Cell 0 at j = 3935: u = 0 + 3935*2 = 7870, B = 4533202, arrivals 127/146. -/
theorem cell0_arrivals :
    iter 127 4533202 = 1 ∧ iter 146 40798817 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4533202 ↔ P 40798817 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4533202 ≠ iter k 40798817 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3935: u = 1 + 3935*4 = 15741, B = 9066898, arrivals 66/174. -/
theorem cell1_arrivals :
    iter 66 9066898 = 1 ∧ iter 174 81602081 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9066898 ↔ P 81602081 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 173, value 2. -/
theorem cell1_meet : iter 173 9066898 = iter 173 81602081 := by
  decide +kernel
/-- Cell 2 at j = 3935: u = 7 + 3935*8 = 31487, B = 18136594, arrivals 167/140. -/
theorem cell2_arrivals :
    iter 167 18136594 = 1 ∧ iter 140 163229345 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18136594 ↔ P 163229345 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18136594 ≠ iter k 163229345 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3935: u = 11 + 3935*16 = 62971, B = 36271378, arrivals 92/92. -/
theorem cell3_arrivals :
    iter 92 36271378 = 1 ∧ iter 92 326442401 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36271378 ↔ P 326442401 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 39, value 25562. -/
theorem cell3_meet : iter 39 36271378 = iter 39 326442401 := by
  decide +kernel
/-- Cell 4 at j = 3935: u = 19 + 3935*32 = 125939, B = 72540946, arrivals 66/131. -/
theorem cell4_arrivals :
    iter 66 72540946 = 1 ∧ iter 131 652868513 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72540946 ↔ P 652868513 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 72540946 ≠ iter k 652868513 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3935: u = 3 + 3935*64 = 251843, B = 145061650, arrivals 189/143. -/
theorem cell5_arrivals :
    iter 189 145061650 = 1 ∧ iter 143 1305554849 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145061650 ↔ P 1305554849 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 188, value 2. -/
theorem cell5_meet : iter 188 145061650 = iter 188 1305554849 := by
  decide +kernel
/-- Cell 6 at j = 3935: u = 99 + 3935*128 = 503779, B = 290176786, arrivals 293/95. -/
theorem cell6_arrivals :
    iter 293 290176786 = 1 ∧ iter 95 2611591073 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 290176786 ↔ P 2611591073 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 292, value 2. -/
theorem cell6_meet : iter 292 290176786 = iter 292 2611591073 := by
  decide +kernel
/-- Cell 7 at j = 3935: u = 35 + 3935*256 = 1007395, B = 580259602, arrivals 145/145. -/
theorem cell7_arrivals :
    iter 145 580259602 = 1 ∧ iter 145 5222336417 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 580259602 ↔ P 5222336417 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 130705832. -/
theorem cell7_meet : iter 18 580259602 = iter 18 5222336417 := by
  decide +kernel
/-- Cell 8 at j = 3935: u = 419 + 3935*512 = 2015139, B = 1160720146, arrivals 135/135. -/
theorem cell8_arrivals :
    iter 135 1160720146 = 1 ∧ iter 135 10446481313 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1160720146 ↔ P 10446481313 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 98, value 2630. -/
theorem cell8_meet : iter 98 1160720146 = iter 98 10446481313 := by
  decide +kernel
/-- Cell 9 at j = 3935: u = 675 + 3935*1024 = 4030115, B = 2321346322, arrivals 136/136. -/
theorem cell9_arrivals :
    iter 136 2321346322 = 1 ∧ iter 136 20892116897 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2321346322 ↔ P 20892116897 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 28, value 13787210. -/
theorem cell9_meet : iter 28 2321346322 = iter 28 20892116897 := by
  decide +kernel
/-- Cell 10 at j = 3935: u = 163 + 3935*2048 = 8059043, B = 4642008850, arrivals 213/156. -/
theorem cell10_arrivals :
    iter 213 4642008850 = 1 ∧ iter 156 41778079649 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4642008850 ↔ P 41778079649 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4642008850 ≠ iter k 41778079649 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3935: u = 1187 + 3935*4096 = 16118947, B = 9284513554, arrivals 195/176. -/
theorem cell11_arrivals :
    iter 195 9284513554 = 1 ∧ iter 176 83560621985 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9284513554 ↔ P 83560621985 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9284513554 ≠ iter k 83560621985 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3935: u = 7331 + 3935*8192 = 32242851, B = 18571882258, arrivals 150/123. -/
theorem cell12_arrivals :
    iter 150 18571882258 = 1 ∧ iter 123 167146940321 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18571882258 ↔ P 167146940321 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18571882258 ≠ iter k 167146940321 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3935: u = 3235 + 3935*16384 = 64474275, B = 37137182482, arrivals 78/78. -/
theorem cell13_arrivals :
    iter 78 37137182482 = 1 ∧ iter 78 334234642337 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37137182482 ↔ P 334234642337 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 36, value 69789557. -/
theorem cell13_meet : iter 36 37137182482 = iter 36 334234642337 := by
  decide +kernel
/-- Cell 14 at j = 3935: u = 11427 + 3935*32768 = 128953507, B = 74277220114, arrivals 309/198. -/
theorem cell14_arrivals :
    iter 309 74277220114 = 1 ∧ iter 198 668494981025 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74277220114 ↔ P 668494981025 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 74277220114 ≠ iter k 668494981025 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3935: u = 27811 + 3935*131072 = 515796131, B = 297098571538, arrivals 189/143. -/
theorem cell16_arrivals :
    iter 189 297098571538 = 1 ∧ iter 143 2673887143841 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 297098571538 ↔ P 2673887143841 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 188, value 2. -/
theorem cell16_meet : iter 188 297098571538 = iter 188 2673887143841 := by
  decide +kernel
/-- Cell 17 at j = 3935: u = 224419 + 3935*262144 = 1031761059, B = 594294370066, arrivals 117/304. -/
theorem cell17_arrivals :
    iter 117 594294370066 = 1 ∧ iter 304 5348649330593 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 594294370066 ↔ P 5348649330593 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 594294370066 ≠ iter k 5348649330593 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3935: u = 93347 + 3935*524288 = 2063166627, B = 1188383977234, arrivals 164/164. -/
theorem cell18_arrivals :
    iter 164 1188383977234 = 1 ∧ iter 164 10695455795105 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1188383977234 ↔ P 10695455795105 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 100, value 2019026. -/
theorem cell18_meet : iter 100 1188383977234 = iter 100 10695455795105 := by
  decide +kernel
/-- Cell 28 at j = 3935: u = 409824419 + 3935*452984832 = 1782905138339, B = 1026953359683346, arrivals 310/169. -/
theorem cell28_arrivals :
    iter 310 1026953359683346 = 1 ∧ iter 169 9242580237150113 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1026953359683346 ↔ P 9242580237150113 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1026953359683346 ≠ iter k 9242580237150113 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 3935: [0, 2, 4, 10, 11, 12, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4533202 ≠ iter k 40798817 ∧
    iter k 18136594 ≠ iter k 163229345 ∧
    iter k 72540946 ≠ iter k 652868513 ∧
    iter k 4642008850 ≠ iter k 41778079649 ∧
    iter k 9284513554 ≠ iter k 83560621985 ∧
    iter k 18571882258 ≠ iter k 167146940321 ∧
    iter k 74277220114 ≠ iter k 668494981025 ∧
    iter k 594294370066 ≠ iter k 5348649330593 ∧
    iter k 1026953359683346 ≠ iter k 9242580237150113 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3935
