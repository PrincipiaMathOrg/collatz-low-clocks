set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1923.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1923, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1923 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1923.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1923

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










/-- Cell 0 at j = 1923: u = 0 + 1923*2 = 3846, B = 2215378, arrivals 118/248. -/
theorem cell0_arrivals :
    iter 118 2215378 = 1 ∧ iter 248 19938401 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2215378 ↔ P 19938401 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 247, value 2. -/
theorem cell0_meet : iter 247 2215378 = iter 247 19938401 := by
  decide +kernel
/-- Cell 1 at j = 1923: u = 1 + 1923*4 = 7693, B = 4431250, arrivals 81/165. -/
theorem cell1_arrivals :
    iter 81 4431250 = 1 ∧ iter 165 39881249 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4431250 ↔ P 39881249 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 164, value 2. -/
theorem cell1_meet : iter 164 4431250 = iter 164 39881249 := by
  decide +kernel
/-- Cell 2 at j = 1923: u = 7 + 1923*8 = 15391, B = 8865298, arrivals 128/101. -/
theorem cell2_arrivals :
    iter 128 8865298 = 1 ∧ iter 101 79787681 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8865298 ↔ P 79787681 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8865298 ≠ iter k 79787681 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1923: u = 11 + 1923*16 = 30779, B = 17728786, arrivals 167/148. -/
theorem cell3_arrivals :
    iter 167 17728786 = 1 ∧ iter 148 159559073 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17728786 ↔ P 159559073 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 17728786 ≠ iter k 159559073 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1923: u = 19 + 1923*32 = 61555, B = 35455762, arrivals 160/114. -/
theorem cell4_arrivals :
    iter 160 35455762 = 1 ∧ iter 114 319101857 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35455762 ↔ P 319101857 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 159, value 2. -/
theorem cell4_meet : iter 159 35455762 = iter 159 319101857 := by
  decide +kernel
/-- Cell 5 at j = 1923: u = 3 + 1923*64 = 123075, B = 70891282, arrivals 161/115. -/
theorem cell5_arrivals :
    iter 161 70891282 = 1 ∧ iter 115 638021537 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70891282 ↔ P 638021537 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 160, value 2. -/
theorem cell5_meet : iter 160 70891282 = iter 160 638021537 := by
  decide +kernel
/-- Cell 6 at j = 1923: u = 99 + 1923*128 = 246243, B = 141836050, arrivals 105/105. -/
theorem cell6_arrivals :
    iter 105 141836050 = 1 ∧ iter 105 1276524449 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141836050 ↔ P 1276524449 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 32, value 4264697. -/
theorem cell6_meet : iter 32 141836050 = iter 32 1276524449 := by
  decide +kernel
/-- Cell 7 at j = 1923: u = 35 + 1923*256 = 492323, B = 283578130, arrivals 190/125. -/
theorem cell7_arrivals :
    iter 190 283578130 = 1 ∧ iter 125 2552203169 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 283578130 ↔ P 2552203169 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 283578130 ≠ iter k 2552203169 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1923: u = 419 + 1923*512 = 984995, B = 567357202, arrivals 126/134. -/
theorem cell8_arrivals :
    iter 126 567357202 = 1 ∧ iter 134 5106214817 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 567357202 ↔ P 5106214817 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 133, value 2. -/
theorem cell8_meet : iter 133 567357202 = iter 133 5106214817 := by
  decide +kernel
/-- Cell 9 at j = 1923: u = 675 + 1923*1024 = 1969827, B = 1134620434, arrivals 135/203. -/
theorem cell9_arrivals :
    iter 135 1134620434 = 1 ∧ iter 203 10211583905 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1134620434 ↔ P 10211583905 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 202, value 2. -/
theorem cell9_meet : iter 202 1134620434 = iter 202 10211583905 := by
  decide +kernel
/-- Cell 10 at j = 1923: u = 163 + 1923*2048 = 3938467, B = 2268557074, arrivals 109/193. -/
theorem cell10_arrivals :
    iter 109 2268557074 = 1 ∧ iter 193 20417013665 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2268557074 ↔ P 20417013665 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 192, value 2. -/
theorem cell10_meet : iter 192 2268557074 = iter 192 20417013665 := by
  decide +kernel
/-- Cell 11 at j = 1923: u = 1187 + 1923*4096 = 7877795, B = 4537610002, arrivals 137/194. -/
theorem cell11_arrivals :
    iter 137 4537610002 = 1 ∧ iter 194 40838490017 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4537610002 ↔ P 40838490017 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4537610002 ≠ iter k 40838490017 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1923: u = 7331 + 1923*8192 = 15760547, B = 9078075154, arrivals 179/187. -/
theorem cell12_arrivals :
    iter 179 9078075154 = 1 ∧ iter 187 81702676385 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9078075154 ↔ P 81702676385 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 186, value 2. -/
theorem cell12_meet : iter 186 9078075154 = iter 186 81702676385 := by
  decide +kernel
/-- Cell 13 at j = 1923: u = 3235 + 1923*16384 = 31509667, B = 18149568274, arrivals 207/196. -/
theorem cell13_arrivals :
    iter 207 18149568274 = 1 ∧ iter 196 163346114465 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18149568274 ↔ P 163346114465 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 18149568274 ≠ iter k 163346114465 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1923: u = 11427 + 1923*32768 = 63024291, B = 36301991698, arrivals 94/197. -/
theorem cell14_arrivals :
    iter 94 36301991698 = 1 ∧ iter 197 326717925281 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36301991698 ↔ P 326717925281 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 36301991698 ≠ iter k 326717925281 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1923: u = 27811 + 1923*131072 = 252079267, B = 145197657874, arrivals 126/126. -/
theorem cell16_arrivals :
    iter 126 145197657874 = 1 ∧ iter 126 1306778920865 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145197657874 ↔ P 1306778920865 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 120, value 20. -/
theorem cell16_meet : iter 120 145197657874 = iter 120 1306778920865 := by
  decide +kernel
/-- Cell 17 at j = 1923: u = 224419 + 1923*262144 = 504327331, B = 290492542738, arrivals 97/154. -/
theorem cell17_arrivals :
    iter 97 290492542738 = 1 ∧ iter 154 2614432884641 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 290492542738 ↔ P 2614432884641 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 290492542738 ≠ iter k 2614432884641 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1923: u = 93347 + 1923*524288 = 1008299171, B = 580780322578, arrivals 285/182. -/
theorem cell18_arrivals :
    iter 285 580780322578 = 1 ∧ iter 182 5227022903201 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 580780322578 ↔ P 5227022903201 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 580780322578 ≠ iter k 5227022903201 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1923: u = 409824419 + 1923*452984832 = 871499656355, B = 501983802060562, arrivals 236/190. -/
theorem cell28_arrivals :
    iter 236 501983802060562 = 1 ∧ iter 190 4517854218545057 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 501983802060562 ↔ P 4517854218545057 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 235, value 2. -/
theorem cell28_meet : iter 235 501983802060562 = iter 235 4517854218545057 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1923: [2, 3, 7, 11, 13, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8865298 ≠ iter k 79787681 ∧
    iter k 17728786 ≠ iter k 159559073 ∧
    iter k 283578130 ≠ iter k 2552203169 ∧
    iter k 4537610002 ≠ iter k 40838490017 ∧
    iter k 18149568274 ≠ iter k 163346114465 ∧
    iter k 36301991698 ≠ iter k 326717925281 ∧
    iter k 290492542738 ≠ iter k 2614432884641 ∧
    iter k 580780322578 ≠ iter k 5227022903201 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell7_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1923
