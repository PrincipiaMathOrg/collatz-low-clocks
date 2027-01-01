set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 28.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 28, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 28 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 28.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ28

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










/-- Cell 0 at j = 28: u = 0 + 28*2 = 56, B = 32338, arrivals 96/123. -/
theorem cell0_arrivals :
    iter 96 32338 = 1 ∧ iter 123 291041 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32338 ↔ P 291041 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 32338 ≠ iter k 291041 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 28: u = 1 + 28*4 = 113, B = 65170, arrivals 32/105. -/
theorem cell1_arrivals :
    iter 32 65170 = 1 ∧ iter 105 586529 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65170 ↔ P 586529 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 65170 ≠ iter k 586529 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 28: u = 7 + 28*8 = 231, B = 133138, arrivals 133/87. -/
theorem cell2_arrivals :
    iter 133 133138 = 1 ∧ iter 87 1198241 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133138 ↔ P 1198241 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 132, value 2. -/
theorem cell2_meet : iter 132 133138 = iter 132 1198241 := by
  decide +kernel
/-- Cell 3 at j = 28: u = 11 + 28*16 = 459, B = 264466, arrivals 69/115. -/
theorem cell3_arrivals :
    iter 69 264466 = 1 ∧ iter 115 2380193 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 264466 ↔ P 2380193 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 114, value 2. -/
theorem cell3_meet : iter 114 264466 = iter 114 2380193 := by
  decide +kernel
/-- Cell 4 at j = 28: u = 19 + 28*32 = 915, B = 527122, arrivals 70/100. -/
theorem cell4_arrivals :
    iter 70 527122 = 1 ∧ iter 100 4744097 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 527122 ↔ P 4744097 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 99, value 2. -/
theorem cell4_meet : iter 99 527122 = iter 99 4744097 := by
  decide +kernel
/-- Cell 5 at j = 28: u = 3 + 28*64 = 1795, B = 1034002, arrivals 109/128. -/
theorem cell5_arrivals :
    iter 109 1034002 = 1 ∧ iter 128 9306017 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1034002 ↔ P 9306017 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 1034002 ≠ iter k 9306017 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 28: u = 99 + 28*128 = 3683, B = 2121490, arrivals 72/75. -/
theorem cell6_arrivals :
    iter 72 2121490 = 1 ∧ iter 75 19093409 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2121490 ↔ P 19093409 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 2121490 ≠ iter k 19093409 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 28: u = 35 + 28*256 = 7203, B = 4149010, arrivals 57/57. -/
theorem cell7_arrivals :
    iter 57 4149010 = 1 ∧ iter 57 37341089 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4149010 ↔ P 37341089 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 415370. -/
theorem cell7_meet : iter 16 4149010 = iter 16 37341089 := by
  decide +kernel
/-- Cell 8 at j = 28: u = 419 + 28*512 = 14755, B = 8498962, arrivals 74/101. -/
theorem cell8_arrivals :
    iter 74 8498962 = 1 ∧ iter 101 76490657 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8498962 ↔ P 76490657 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 8498962 ≠ iter k 76490657 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 28: u = 675 + 28*1024 = 29347, B = 16903954, arrivals 89/59. -/
theorem cell9_arrivals :
    iter 89 16903954 = 1 ∧ iter 59 152135585 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16903954 ↔ P 152135585 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 88, value 2. -/
theorem cell9_meet : iter 88 16903954 = iter 88 152135585 := by
  decide +kernel
/-- Cell 10 at j = 28: u = 163 + 28*2048 = 57507, B = 33124114, arrivals 95/114. -/
theorem cell10_arrivals :
    iter 95 33124114 = 1 ∧ iter 114 298117025 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33124114 ↔ P 298117025 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 33124114 ≠ iter k 298117025 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 28: u = 1187 + 28*4096 = 115875, B = 66744082, arrivals 142/134. -/
theorem cell11_arrivals :
    iter 142 66744082 = 1 ∧ iter 134 600696737 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66744082 ↔ P 600696737 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 141, value 2. -/
theorem cell11_meet : iter 141 66744082 = iter 141 600696737 := by
  decide +kernel
/-- Cell 12 at j = 28: u = 7331 + 28*8192 = 236707, B = 136343314, arrivals 105/108. -/
theorem cell12_arrivals :
    iter 105 136343314 = 1 ∧ iter 108 1227089825 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136343314 ↔ P 1227089825 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 136343314 ≠ iter k 1227089825 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 28: u = 3235 + 28*16384 = 461987, B = 266104594, arrivals 201/201. -/
theorem cell13_arrivals :
    iter 201 266104594 = 1 ∧ iter 201 2394941345 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 266104594 ↔ P 2394941345 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 63, value 1443467. -/
theorem cell13_meet : iter 63 266104594 = iter 63 2394941345 := by
  decide +kernel
/-- Cell 14 at j = 28: u = 11427 + 28*32768 = 928931, B = 535064338, arrivals 248/99. -/
theorem cell14_arrivals :
    iter 248 535064338 = 1 ∧ iter 99 4815579041 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 535064338 ↔ P 4815579041 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 535064338 ≠ iter k 4815579041 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 28: u = 27811 + 28*131072 = 3697827, B = 2129948434, arrivals 131/131. -/
theorem cell16_arrivals :
    iter 131 2129948434 = 1 ∧ iter 131 19169535905 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2129948434 ↔ P 19169535905 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 33, value 3557936. -/
theorem cell16_meet : iter 33 2129948434 = iter 33 19169535905 := by
  decide +kernel
/-- Cell 17 at j = 28: u = 224419 + 28*262144 = 7564451, B = 4357123858, arrivals 140/194. -/
theorem cell17_arrivals :
    iter 140 4357123858 = 1 ∧ iter 194 39214114721 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4357123858 ↔ P 39214114721 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 193, value 2. -/
theorem cell17_meet : iter 193 4357123858 = iter 193 39214114721 := by
  decide +kernel
/-- Cell 18 at j = 28: u = 93347 + 28*524288 = 14773411, B = 8509484818, arrivals 133/179. -/
theorem cell18_arrivals :
    iter 133 8509484818 = 1 ∧ iter 179 76585363361 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8509484818 ↔ P 76585363361 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 178, value 2. -/
theorem cell18_meet : iter 178 8509484818 = iter 178 76585363361 := by
  decide +kernel
/-- Cell 28 at j = 28: u = 409824419 + 28*452984832 = 13093399715, B = 7541798235922, arrivals 168/116. -/
theorem cell28_arrivals :
    iter 168 7541798235922 = 1 ∧ iter 116 67876184123297 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7541798235922 ↔ P 67876184123297 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 167, value 2. -/
theorem cell28_meet : iter 167 7541798235922 = iter 167 67876184123297 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 28: [0, 1, 5, 6, 8, 10, 12, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 32338 ≠ iter k 291041 ∧
    iter k 65170 ≠ iter k 586529 ∧
    iter k 1034002 ≠ iter k 9306017 ∧
    iter k 2121490 ≠ iter k 19093409 ∧
    iter k 8498962 ≠ iter k 76490657 ∧
    iter k 33124114 ≠ iter k 298117025 ∧
    iter k 136343314 ≠ iter k 1227089825 ∧
    iter k 535064338 ≠ iter k 4815579041 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ28
