set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1217.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1217, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1217 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1217.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1217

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










/-- Cell 0 at j = 1217: u = 0 + 1217*2 = 2434, B = 1402066, arrivals 119/119. -/
theorem cell0_arrivals :
    iter 119 1402066 = 1 ∧ iter 119 12618593 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1402066 ↔ P 12618593 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 42, value 90038. -/
theorem cell0_meet : iter 42 1402066 = iter 42 12618593 := by
  decide +kernel
/-- Cell 1 at j = 1217: u = 1 + 1217*4 = 4869, B = 2804626, arrivals 74/120. -/
theorem cell1_arrivals :
    iter 74 2804626 = 1 ∧ iter 120 25241633 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2804626 ↔ P 25241633 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 119, value 2. -/
theorem cell1_meet : iter 119 2804626 = iter 119 25241633 := by
  decide +kernel
/-- Cell 2 at j = 1217: u = 7 + 1217*8 = 9743, B = 5612050, arrivals 159/121. -/
theorem cell2_arrivals :
    iter 159 5612050 = 1 ∧ iter 121 50508449 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5612050 ↔ P 50508449 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 158, value 2. -/
theorem cell2_meet : iter 158 5612050 = iter 158 50508449 := by
  decide +kernel
/-- Cell 3 at j = 1217: u = 11 + 1217*16 = 19483, B = 11222290, arrivals 152/68. -/
theorem cell3_arrivals :
    iter 152 11222290 = 1 ∧ iter 68 101000609 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11222290 ↔ P 101000609 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 151, value 2. -/
theorem cell3_meet : iter 151 11222290 = iter 151 101000609 := by
  decide +kernel
/-- Cell 4 at j = 1217: u = 19 + 1217*32 = 38963, B = 22442770, arrivals 91/91. -/
theorem cell4_arrivals :
    iter 91 22442770 = 1 ∧ iter 91 201984929 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22442770 ↔ P 201984929 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 33, value 337403. -/
theorem cell4_meet : iter 33 22442770 = iter 33 201984929 := by
  decide +kernel
/-- Cell 5 at j = 1217: u = 3 + 1217*64 = 77891, B = 44865298, arrivals 192/108. -/
theorem cell5_arrivals :
    iter 192 44865298 = 1 ∧ iter 108 403787681 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44865298 ↔ P 403787681 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 191, value 2. -/
theorem cell5_meet : iter 191 44865298 = iter 191 403787681 := by
  decide +kernel
/-- Cell 6 at j = 1217: u = 99 + 1217*128 = 155875, B = 89784082, arrivals 136/155. -/
theorem cell6_arrivals :
    iter 136 89784082 = 1 ∧ iter 155 808056737 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89784082 ↔ P 808056737 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 89784082 ≠ iter k 808056737 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1217: u = 35 + 1217*256 = 311587, B = 179474194, arrivals 80/80. -/
theorem cell7_arrivals :
    iter 80 179474194 = 1 ∧ iter 80 1615267745 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 179474194 ↔ P 1615267745 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 26951528. -/
theorem cell7_meet : iter 17 179474194 = iter 17 1615267745 := by
  decide +kernel
/-- Cell 8 at j = 1217: u = 419 + 1217*512 = 623523, B = 359149330, arrivals 165/176. -/
theorem cell8_arrivals :
    iter 165 359149330 = 1 ∧ iter 176 3232343969 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 359149330 ↔ P 3232343969 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 359149330 ≠ iter k 3232343969 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1217: u = 675 + 1217*1024 = 1246883, B = 718204690, arrivals 96/158. -/
theorem cell9_arrivals :
    iter 96 718204690 = 1 ∧ iter 158 6463842209 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 718204690 ↔ P 6463842209 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 157, value 2. -/
theorem cell9_meet : iter 157 718204690 = iter 157 6463842209 := by
  decide +kernel
/-- Cell 10 at j = 1217: u = 163 + 1217*2048 = 2492579, B = 1435725586, arrivals 178/181. -/
theorem cell10_arrivals :
    iter 178 1435725586 = 1 ∧ iter 181 12921530273 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1435725586 ↔ P 12921530273 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1435725586 ≠ iter k 12921530273 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1217: u = 1187 + 1217*4096 = 4986019, B = 2871947026, arrivals 130/130. -/
theorem cell11_arrivals :
    iter 130 2871947026 = 1 ∧ iter 130 25847523233 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2871947026 ↔ P 25847523233 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 29, value 25586102. -/
theorem cell11_meet : iter 29 2871947026 = iter 29 25847523233 := by
  decide +kernel
/-- Cell 12 at j = 1217: u = 7331 + 1217*8192 = 9976995, B = 5746749202, arrivals 169/131. -/
theorem cell12_arrivals :
    iter 169 5746749202 = 1 ∧ iter 131 51720742817 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5746749202 ↔ P 51720742817 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 168, value 2. -/
theorem cell12_meet : iter 168 5746749202 = iter 168 51720742817 := by
  decide +kernel
/-- Cell 13 at j = 1217: u = 3235 + 1217*16384 = 19942563, B = 11486916370, arrivals 132/132. -/
theorem cell13_arrivals :
    iter 132 11486916370 = 1 ∧ iter 132 103382247329 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11486916370 ↔ P 103382247329 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 109, value 344. -/
theorem cell13_meet : iter 109 11486916370 = iter 109 103382247329 := by
  decide +kernel
/-- Cell 14 at j = 1217: u = 11427 + 1217*32768 = 39890083, B = 22976687890, arrivals 182/247. -/
theorem cell14_arrivals :
    iter 182 22976687890 = 1 ∧ iter 247 206790191009 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22976687890 ↔ P 206790191009 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 22976687890 ≠ iter k 206790191009 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1217: u = 27811 + 1217*131072 = 159542435, B = 91896442642, arrivals 135/314. -/
theorem cell16_arrivals :
    iter 135 91896442642 = 1 ∧ iter 314 827067983777 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91896442642 ↔ P 827067983777 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 91896442642 ≠ iter k 827067983777 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1217: u = 224419 + 1217*262144 = 319253667, B = 183890112274, arrivals 155/155. -/
theorem cell17_arrivals :
    iter 155 183890112274 = 1 ∧ iter 155 1655011010465 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 183890112274 ↔ P 1655011010465 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 76, value 3287657. -/
theorem cell17_meet : iter 76 183890112274 = iter 76 1655011010465 := by
  decide +kernel
/-- Cell 18 at j = 1217: u = 93347 + 1217*524288 = 638151843, B = 367575461650, arrivals 137/273. -/
theorem cell18_arrivals :
    iter 137 367575461650 = 1 ∧ iter 273 3308179154849 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 367575461650 ↔ P 3308179154849 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 272, value 2. -/
theorem cell18_meet : iter 272 367575461650 = iter 272 3308179154849 := by
  decide +kernel
/-- Cell 28 at j = 1217: u = 409824419 + 1217*452984832 = 551692364963, B = 317774802218770, arrivals 194/142. -/
theorem cell28_arrivals :
    iter 194 317774802218770 = 1 ∧ iter 142 2859973219968929 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 317774802218770 ↔ P 2859973219968929 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 193, value 2. -/
theorem cell28_meet : iter 193 317774802218770 = iter 193 2859973219968929 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1217: [6, 8, 10, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 89784082 ≠ iter k 808056737 ∧
    iter k 359149330 ≠ iter k 3232343969 ∧
    iter k 1435725586 ≠ iter k 12921530273 ∧
    iter k 22976687890 ≠ iter k 206790191009 ∧
    iter k 91896442642 ≠ iter k 827067983777 :=
  ⟨cell6_never_meet k, cell8_never_meet k, cell10_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1217
