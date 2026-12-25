set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1930.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1930, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1930 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1930.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1930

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










/-- Cell 0 at j = 1930: u = 0 + 1930*2 = 3860, B = 2223442, arrivals 80/137. -/
theorem cell0_arrivals :
    iter 80 2223442 = 1 ∧ iter 137 20010977 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2223442 ↔ P 20010977 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2223442 ≠ iter k 20010977 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1930: u = 1 + 1930*4 = 7721, B = 4447378, arrivals 157/127. -/
theorem cell1_arrivals :
    iter 157 4447378 = 1 ∧ iter 127 40026401 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4447378 ↔ P 40026401 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 156, value 2. -/
theorem cell1_meet : iter 156 4447378 = iter 156 40026401 := by
  decide +kernel
/-- Cell 2 at j = 1930: u = 7 + 1930*8 = 15447, B = 8897554, arrivals 63/112. -/
theorem cell2_arrivals :
    iter 63 8897554 = 1 ∧ iter 112 80077985 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8897554 ↔ P 80077985 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8897554 ≠ iter k 80077985 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1930: u = 11 + 1930*16 = 30891, B = 17793298, arrivals 97/121. -/
theorem cell3_arrivals :
    iter 97 17793298 = 1 ∧ iter 121 160139681 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17793298 ↔ P 160139681 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 120, value 2. -/
theorem cell3_meet : iter 120 17793298 = iter 120 160139681 := by
  decide +kernel
/-- Cell 4 at j = 1930: u = 19 + 1930*32 = 61779, B = 35584786, arrivals 130/65. -/
theorem cell4_arrivals :
    iter 130 35584786 = 1 ∧ iter 65 320263073 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35584786 ↔ P 320263073 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 35584786 ≠ iter k 320263073 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1930: u = 3 + 1930*64 = 123523, B = 71149330, arrivals 85/153. -/
theorem cell5_arrivals :
    iter 85 71149330 = 1 ∧ iter 153 640343969 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71149330 ↔ P 640343969 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 152, value 2. -/
theorem cell5_meet : iter 152 71149330 = iter 152 640343969 := by
  decide +kernel
/-- Cell 6 at j = 1930: u = 99 + 1930*128 = 247139, B = 142352146, arrivals 200/132. -/
theorem cell6_arrivals :
    iter 200 142352146 = 1 ∧ iter 132 1281169313 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142352146 ↔ P 1281169313 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 199, value 2. -/
theorem cell6_meet : iter 199 142352146 = iter 199 1281169313 := by
  decide +kernel
/-- Cell 7 at j = 1930: u = 35 + 1930*256 = 494115, B = 284610322, arrivals 125/117. -/
theorem cell7_arrivals :
    iter 125 284610322 = 1 ∧ iter 117 2561492897 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 284610322 ↔ P 2561492897 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 124, value 2. -/
theorem cell7_meet : iter 124 284610322 = iter 124 2561492897 := by
  decide +kernel
/-- Cell 8 at j = 1930: u = 419 + 1930*512 = 988579, B = 569421586, arrivals 202/102. -/
theorem cell8_arrivals :
    iter 202 569421586 = 1 ∧ iter 102 5124794273 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 569421586 ↔ P 5124794273 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 201, value 2. -/
theorem cell8_meet : iter 201 569421586 = iter 201 5124794273 := by
  decide +kernel
/-- Cell 9 at j = 1930: u = 675 + 1930*1024 = 1976995, B = 1138749202, arrivals 103/108. -/
theorem cell9_arrivals :
    iter 103 1138749202 = 1 ∧ iter 108 10248742817 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1138749202 ↔ P 10248742817 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1138749202 ≠ iter k 10248742817 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1930: u = 163 + 1930*2048 = 3952803, B = 2276814610, arrivals 136/174. -/
theorem cell10_arrivals :
    iter 136 2276814610 = 1 ∧ iter 174 20491331489 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2276814610 ↔ P 20491331489 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 173, value 2. -/
theorem cell10_meet : iter 173 2276814610 = iter 173 20491331489 := by
  decide +kernel
/-- Cell 11 at j = 1930: u = 1187 + 1930*4096 = 7906467, B = 4554125074, arrivals 167/129. -/
theorem cell11_arrivals :
    iter 167 4554125074 = 1 ∧ iter 129 40987125665 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4554125074 ↔ P 40987125665 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 166, value 2. -/
theorem cell11_meet : iter 166 4554125074 = iter 166 40987125665 := by
  decide +kernel
/-- Cell 12 at j = 1930: u = 7331 + 1930*8192 = 15817891, B = 9111105298, arrivals 122/111. -/
theorem cell12_arrivals :
    iter 122 9111105298 = 1 ∧ iter 111 81999947681 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9111105298 ↔ P 81999947681 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9111105298 ≠ iter k 81999947681 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1930: u = 3235 + 1930*16384 = 31624355, B = 18215628562, arrivals 93/169. -/
theorem cell13_arrivals :
    iter 93 18215628562 = 1 ∧ iter 169 163940657057 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18215628562 ↔ P 163940657057 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 168, value 2. -/
theorem cell13_meet : iter 168 18215628562 = iter 168 163940657057 := by
  decide +kernel
/-- Cell 14 at j = 1930: u = 11427 + 1930*32768 = 63253667, B = 36434112274, arrivals 300/197. -/
theorem cell14_arrivals :
    iter 300 36434112274 = 1 ∧ iter 197 327907010465 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36434112274 ↔ P 327907010465 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 36434112274 ≠ iter k 327907010465 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1930: u = 27811 + 1930*131072 = 252996771, B = 145726140178, arrivals 96/199. -/
theorem cell16_arrivals :
    iter 96 145726140178 = 1 ∧ iter 199 1311535261601 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145726140178 ↔ P 1311535261601 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 145726140178 ≠ iter k 1311535261601 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1930: u = 224419 + 1930*262144 = 506162339, B = 291549507346, arrivals 200/265. -/
theorem cell17_arrivals :
    iter 200 291549507346 = 1 ∧ iter 265 2623945566113 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 291549507346 ↔ P 2623945566113 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 291549507346 ≠ iter k 2623945566113 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1930: u = 93347 + 1930*524288 = 1011969187, B = 582894251794, arrivals 112/144. -/
theorem cell18_arrivals :
    iter 112 582894251794 = 1 ∧ iter 144 5246048266145 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 582894251794 ↔ P 5246048266145 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 143, value 2. -/
theorem cell18_meet : iter 143 582894251794 = iter 143 5246048266145 := by
  decide +kernel
/-- Cell 28 at j = 1930: u = 409824419 + 1930*452984832 = 874670550179, B = 503810236903186, arrivals 225/225. -/
theorem cell28_arrivals :
    iter 225 503810236903186 = 1 ∧ iter 225 4534292132128673 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 503810236903186 ↔ P 4534292132128673 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 63, value 416534654. -/
theorem cell28_meet : iter 63 503810236903186 = iter 63 4534292132128673 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1930: [0, 2, 4, 9, 12, 14, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2223442 ≠ iter k 20010977 ∧
    iter k 8897554 ≠ iter k 80077985 ∧
    iter k 35584786 ≠ iter k 320263073 ∧
    iter k 1138749202 ≠ iter k 10248742817 ∧
    iter k 9111105298 ≠ iter k 81999947681 ∧
    iter k 36434112274 ≠ iter k 327907010465 ∧
    iter k 145726140178 ≠ iter k 1311535261601 ∧
    iter k 291549507346 ≠ iter k 2623945566113 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell9_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1930
