set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4055.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4055, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4055 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4055.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4055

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










/-- Cell 0 at j = 4055: u = 0 + 4055*2 = 8110, B = 4671442, arrivals 103/103. -/
theorem cell0_arrivals :
    iter 103 4671442 = 1 ∧ iter 103 42042977 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4671442 ↔ P 42042977 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 25, value 665885. -/
theorem cell0_meet : iter 25 4671442 = iter 25 42042977 := by
  decide +kernel
/-- Cell 1 at j = 4055: u = 1 + 4055*4 = 16221, B = 9343378, arrivals 128/166. -/
theorem cell1_arrivals :
    iter 128 9343378 = 1 ∧ iter 166 84090401 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9343378 ↔ P 84090401 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 165, value 2. -/
theorem cell1_meet : iter 165 9343378 = iter 165 84090401 := by
  decide +kernel
/-- Cell 2 at j = 4055: u = 7 + 4055*8 = 32447, B = 18689554, arrivals 140/105. -/
theorem cell2_arrivals :
    iter 140 18689554 = 1 ∧ iter 105 168205985 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18689554 ↔ P 168205985 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18689554 ≠ iter k 168205985 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4055: u = 11 + 4055*16 = 64891, B = 37377298, arrivals 122/106. -/
theorem cell3_arrivals :
    iter 122 37377298 = 1 ∧ iter 106 336395681 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37377298 ↔ P 336395681 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 121, value 2. -/
theorem cell3_meet : iter 121 37377298 = iter 121 336395681 := by
  decide +kernel
/-- Cell 4 at j = 4055: u = 19 + 4055*32 = 129779, B = 74752786, arrivals 242/196. -/
theorem cell4_arrivals :
    iter 242 74752786 = 1 ∧ iter 196 672775073 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74752786 ↔ P 672775073 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 241, value 2. -/
theorem cell4_meet : iter 241 74752786 = iter 241 672775073 := by
  decide +kernel
/-- Cell 5 at j = 4055: u = 3 + 4055*64 = 259523, B = 149485330, arrivals 170/132. -/
theorem cell5_arrivals :
    iter 170 149485330 = 1 ∧ iter 132 1345367969 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149485330 ↔ P 1345367969 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 169, value 2. -/
theorem cell5_meet : iter 169 149485330 = iter 169 1345367969 := by
  decide +kernel
/-- Cell 6 at j = 4055: u = 99 + 4055*128 = 519139, B = 299024146, arrivals 152/217. -/
theorem cell6_arrivals :
    iter 152 299024146 = 1 ∧ iter 217 2691217313 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 299024146 ↔ P 2691217313 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 299024146 ≠ iter k 2691217313 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4055: u = 35 + 4055*256 = 1038115, B = 597954322, arrivals 245/172. -/
theorem cell7_arrivals :
    iter 245 597954322 = 1 ∧ iter 172 5381588897 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 597954322 ↔ P 5381588897 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 597954322 ≠ iter k 5381588897 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 4055: u = 419 + 4055*512 = 2076579, B = 1196109586, arrivals 135/154. -/
theorem cell8_arrivals :
    iter 135 1196109586 = 1 ∧ iter 154 10764986273 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1196109586 ↔ P 10764986273 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1196109586 ≠ iter k 10764986273 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 4055: u = 675 + 4055*1024 = 4152995, B = 2392125202, arrivals 112/247. -/
theorem cell9_arrivals :
    iter 112 2392125202 = 1 ∧ iter 247 21529126817 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2392125202 ↔ P 21529126817 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2392125202 ≠ iter k 21529126817 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 4055: u = 163 + 4055*2048 = 8304803, B = 4783566610, arrivals 156/113. -/
theorem cell10_arrivals :
    iter 156 4783566610 = 1 ∧ iter 113 43052099489 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4783566610 ↔ P 43052099489 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4783566610 ≠ iter k 43052099489 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4055: u = 1187 + 4055*4096 = 16610467, B = 9567629074, arrivals 157/176. -/
theorem cell11_arrivals :
    iter 157 9567629074 = 1 ∧ iter 176 86108661665 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9567629074 ↔ P 86108661665 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9567629074 ≠ iter k 86108661665 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 4055: u = 7331 + 4055*8192 = 33225891, B = 19138113298, arrivals 115/185. -/
theorem cell12_arrivals :
    iter 115 19138113298 = 1 ∧ iter 185 172243019681 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19138113298 ↔ P 172243019681 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 184, value 2. -/
theorem cell12_meet : iter 184 19138113298 = iter 184 172243019681 := by
  decide +kernel
/-- Cell 13 at j = 4055: u = 3235 + 4055*16384 = 66440355, B = 38269644562, arrivals 205/205. -/
theorem cell13_arrivals :
    iter 205 38269644562 = 1 ∧ iter 205 344426801057 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38269644562 ↔ P 344426801057 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 63, value 284762. -/
theorem cell13_meet : iter 63 38269644562 = iter 63 344426801057 := by
  decide +kernel
/-- Cell 14 at j = 4055: u = 11427 + 4055*32768 = 132885667, B = 76542144274, arrivals 225/225. -/
theorem cell14_arrivals :
    iter 225 76542144274 = 1 ∧ iter 225 688879298465 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76542144274 ↔ P 688879298465 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 44, value 136536392. -/
theorem cell14_meet : iter 44 76542144274 = iter 44 688879298465 := by
  decide +kernel
/-- Cell 16 at j = 4055: u = 27811 + 4055*131072 = 531524771, B = 306158268178, arrivals 97/151. -/
theorem cell16_arrivals :
    iter 97 306158268178 = 1 ∧ iter 151 2755424413601 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 306158268178 ↔ P 2755424413601 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 150, value 2. -/
theorem cell16_meet : iter 150 306158268178 = iter 150 2755424413601 := by
  decide +kernel
/-- Cell 17 at j = 4055: u = 224419 + 4055*262144 = 1063218339, B = 612413763346, arrivals 163/163. -/
theorem cell17_arrivals :
    iter 163 612413763346 = 1 ∧ iter 163 5511723870113 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 612413763346 ↔ P 5511723870113 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 51, value 76811330. -/
theorem cell17_meet : iter 51 612413763346 = iter 51 5511723870113 := by
  decide +kernel
/-- Cell 18 at j = 4055: u = 93347 + 4055*524288 = 2126081187, B = 1224622763794, arrivals 183/145. -/
theorem cell18_arrivals :
    iter 183 1224622763794 = 1 ∧ iter 145 11021604874145 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1224622763794 ↔ P 11021604874145 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 182, value 2. -/
theorem cell18_meet : iter 182 1224622763794 = iter 182 11021604874145 := by
  decide +kernel
/-- Cell 28 at j = 4055: u = 409824419 + 4055*452984832 = 1837263318179, B = 1058263671271186, arrivals 226/196. -/
theorem cell28_arrivals :
    iter 226 1058263671271186 = 1 ∧ iter 196 9524373041440673 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1058263671271186 ↔ P 9524373041440673 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 225, value 2. -/
theorem cell28_meet : iter 225 1058263671271186 = iter 225 9524373041440673 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 4055: [2, 6, 7, 8, 9, 10, 11]. -/
theorem never_meet_cells (k : Nat) :
    iter k 18689554 ≠ iter k 168205985 ∧
    iter k 299024146 ≠ iter k 2691217313 ∧
    iter k 597954322 ≠ iter k 5381588897 ∧
    iter k 1196109586 ≠ iter k 10764986273 ∧
    iter k 2392125202 ≠ iter k 21529126817 ∧
    iter k 4783566610 ≠ iter k 43052099489 ∧
    iter k 9567629074 ≠ iter k 86108661665 :=
  ⟨cell2_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k⟩

end GuardedOutstandingJ4055
