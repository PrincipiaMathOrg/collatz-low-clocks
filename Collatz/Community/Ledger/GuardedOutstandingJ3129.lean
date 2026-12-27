set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3129.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3129, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3129 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3129.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3129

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










/-- Cell 0 at j = 3129: u = 0 + 3129*2 = 6258, B = 3604690, arrivals 68/152. -/
theorem cell0_arrivals :
    iter 68 3604690 = 1 ∧ iter 152 32442209 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3604690 ↔ P 32442209 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 151, value 2. -/
theorem cell0_meet : iter 151 3604690 = iter 151 32442209 := by
  decide +kernel
/-- Cell 1 at j = 3129: u = 1 + 3129*4 = 12517, B = 7209874, arrivals 80/153. -/
theorem cell1_arrivals :
    iter 80 7209874 = 1 ∧ iter 153 64888865 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7209874 ↔ P 64888865 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7209874 ≠ iter k 64888865 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3129: u = 7 + 3129*8 = 25039, B = 14422546, arrivals 89/119. -/
theorem cell2_arrivals :
    iter 89 14422546 = 1 ∧ iter 119 129802913 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14422546 ↔ P 129802913 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 118, value 2. -/
theorem cell2_meet : iter 118 14422546 = iter 118 129802913 := by
  decide +kernel
/-- Cell 3 at j = 3129: u = 11 + 3129*16 = 50075, B = 28843282, arrivals 155/66. -/
theorem cell3_arrivals :
    iter 155 28843282 = 1 ∧ iter 66 259589537 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28843282 ↔ P 259589537 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 28843282 ≠ iter k 259589537 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3129: u = 19 + 3129*32 = 100147, B = 57684754, arrivals 129/102. -/
theorem cell4_arrivals :
    iter 129 57684754 = 1 ∧ iter 102 519162785 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57684754 ↔ P 519162785 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 57684754 ≠ iter k 519162785 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3129: u = 3 + 3129*64 = 200259, B = 115349266, arrivals 168/119. -/
theorem cell5_arrivals :
    iter 168 115349266 = 1 ∧ iter 119 1038143393 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115349266 ↔ P 1038143393 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 115349266 ≠ iter k 1038143393 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3129: u = 99 + 3129*128 = 400611, B = 230752018, arrivals 196/196. -/
theorem cell6_arrivals :
    iter 196 230752018 = 1 ∧ iter 196 2076768161 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 230752018 ↔ P 2076768161 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 19, value 25988915. -/
theorem cell6_meet : iter 19 230752018 = iter 19 2076768161 := by
  decide +kernel
/-- Cell 7 at j = 3129: u = 35 + 3129*256 = 801059, B = 461410066, arrivals 159/159. -/
theorem cell7_arrivals :
    iter 159 461410066 = 1 ∧ iter 159 4152690593 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 461410066 ↔ P 4152690593 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 69289661. -/
theorem cell7_meet : iter 17 461410066 = iter 17 4152690593 := by
  decide +kernel
/-- Cell 8 at j = 3129: u = 419 + 3129*512 = 1602467, B = 923021074, arrivals 198/125. -/
theorem cell8_arrivals :
    iter 198 923021074 = 1 ∧ iter 125 8307189665 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 923021074 ↔ P 8307189665 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 923021074 ≠ iter k 8307189665 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3129: u = 675 + 3129*1024 = 3204771, B = 1845948178, arrivals 107/199. -/
theorem cell9_arrivals :
    iter 107 1845948178 = 1 ∧ iter 199 16613533601 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1845948178 ↔ P 16613533601 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 198, value 2. -/
theorem cell9_meet : iter 198 1845948178 = iter 198 16613533601 := by
  decide +kernel
/-- Cell 10 at j = 3129: u = 163 + 3129*2048 = 6408355, B = 3691212562, arrivals 124/189. -/
theorem cell10_arrivals :
    iter 124 3691212562 = 1 ∧ iter 189 33220913057 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3691212562 ↔ P 33220913057 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3691212562 ≠ iter k 33220913057 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3129: u = 1187 + 3129*4096 = 12817571, B = 7382920978, arrivals 144/144. -/
theorem cell11_arrivals :
    iter 144 7382920978 = 1 ∧ iter 144 66446288801 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7382920978 ↔ P 66446288801 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 35, value 27748514. -/
theorem cell11_meet : iter 35 7382920978 = iter 35 66446288801 := by
  decide +kernel
/-- Cell 12 at j = 3129: u = 7331 + 3129*8192 = 25640099, B = 14768697106, arrivals 75/110. -/
theorem cell12_arrivals :
    iter 75 14768697106 = 1 ∧ iter 110 132918273953 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14768697106 ↔ P 132918273953 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14768697106 ≠ iter k 132918273953 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3129: u = 3235 + 3129*16384 = 51268771, B = 29530812178, arrivals 146/249. -/
theorem cell13_arrivals :
    iter 146 29530812178 = 1 ∧ iter 249 265777309601 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29530812178 ↔ P 265777309601 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 29530812178 ≠ iter k 265777309601 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3129: u = 11427 + 3129*32768 = 102542499, B = 59064479506, arrivals 82/161. -/
theorem cell14_arrivals :
    iter 82 59064479506 = 1 ∧ iter 161 531580315553 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59064479506 ↔ P 531580315553 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 59064479506 ≠ iter k 531580315553 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3129: u = 27811 + 3129*131072 = 410152099, B = 236247609106, arrivals 168/168. -/
theorem cell16_arrivals :
    iter 168 236247609106 = 1 ∧ iter 168 2126228481953 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 236247609106 ↔ P 2126228481953 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 32, value 263090477. -/
theorem cell16_meet : iter 32 236247609106 = iter 32 2126228481953 := by
  decide +kernel
/-- Cell 17 at j = 3129: u = 224419 + 3129*262144 = 820472995, B = 472592445202, arrivals 234/134. -/
theorem cell17_arrivals :
    iter 234 472592445202 = 1 ∧ iter 134 4253332006817 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 472592445202 ↔ P 4253332006817 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 233, value 2. -/
theorem cell17_meet : iter 233 472592445202 = iter 233 4253332006817 := by
  decide +kernel
/-- Cell 18 at j = 3129: u = 93347 + 3129*524288 = 1640590499, B = 944980127506, arrivals 151/292. -/
theorem cell18_arrivals :
    iter 151 944980127506 = 1 ∧ iter 292 8504821147553 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 944980127506 ↔ P 8504821147553 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 944980127506 ≠ iter k 8504821147553 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3129: u = 409824419 + 3129*452984832 = 1417799363747, B = 816652433518354, arrivals 186/140. -/
theorem cell28_arrivals :
    iter 186 816652433518354 = 1 ∧ iter 140 7349871901665185 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 816652433518354 ↔ P 7349871901665185 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 185, value 2. -/
theorem cell28_meet : iter 185 816652433518354 = iter 185 7349871901665185 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 3129: [1, 3, 4, 5, 8, 10, 12, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7209874 ≠ iter k 64888865 ∧
    iter k 28843282 ≠ iter k 259589537 ∧
    iter k 57684754 ≠ iter k 519162785 ∧
    iter k 115349266 ≠ iter k 1038143393 ∧
    iter k 923021074 ≠ iter k 8307189665 ∧
    iter k 3691212562 ≠ iter k 33220913057 ∧
    iter k 14768697106 ≠ iter k 132918273953 ∧
    iter k 29530812178 ≠ iter k 265777309601 ∧
    iter k 59064479506 ≠ iter k 531580315553 ∧
    iter k 944980127506 ≠ iter k 8504821147553 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3129
