set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1776.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1776, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1776 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1776.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1776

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










/-- Cell 0 at j = 1776: u = 0 + 1776*2 = 3552, B = 2046034, arrivals 129/102. -/
theorem cell0_arrivals :
    iter 129 2046034 = 1 ∧ iter 102 18414305 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2046034 ↔ P 18414305 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2046034 ≠ iter k 18414305 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1776: u = 1 + 1776*4 = 7105, B = 4092562, arrivals 130/130. -/
theorem cell1_arrivals :
    iter 130 4092562 = 1 ∧ iter 130 36833057 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4092562 ↔ P 36833057 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 48, value 1370. -/
theorem cell1_meet : iter 48 4092562 = iter 48 36833057 := by
  decide +kernel
/-- Cell 2 at j = 1776: u = 7 + 1776*8 = 14215, B = 8187922, arrivals 112/77. -/
theorem cell2_arrivals :
    iter 112 8187922 = 1 ∧ iter 77 73691297 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8187922 ↔ P 73691297 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8187922 ≠ iter k 73691297 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1776: u = 11 + 1776*16 = 28427, B = 16374034, arrivals 151/151. -/
theorem cell3_arrivals :
    iter 151 16374034 = 1 ∧ iter 151 147366305 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16374034 ↔ P 147366305 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 75, value 587. -/
theorem cell3_meet : iter 75 16374034 = iter 75 147366305 := by
  decide +kernel
/-- Cell 4 at j = 1776: u = 19 + 1776*32 = 56851, B = 32746258, arrivals 152/114. -/
theorem cell4_arrivals :
    iter 152 32746258 = 1 ∧ iter 114 294716321 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32746258 ↔ P 294716321 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 151, value 2. -/
theorem cell4_meet : iter 151 32746258 = iter 151 294716321 := by
  decide +kernel
/-- Cell 5 at j = 1776: u = 3 + 1776*64 = 113667, B = 65472274, arrivals 115/153. -/
theorem cell5_arrivals :
    iter 115 65472274 = 1 ∧ iter 153 589250465 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65472274 ↔ P 589250465 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 152, value 2. -/
theorem cell5_meet : iter 152 65472274 = iter 152 589250465 := by
  decide +kernel
/-- Cell 6 at j = 1776: u = 99 + 1776*128 = 227427, B = 130998034, arrivals 154/154. -/
theorem cell6_arrivals :
    iter 154 130998034 = 1 ∧ iter 154 1178982305 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130998034 ↔ P 1178982305 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 78, value 587. -/
theorem cell6_meet : iter 78 130998034 = iter 78 1178982305 := by
  decide +kernel
/-- Cell 7 at j = 1776: u = 35 + 1776*256 = 454691, B = 261902098, arrivals 117/117. -/
theorem cell7_arrivals :
    iter 117 261902098 = 1 ∧ iter 117 2357118881 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 261902098 ↔ P 2357118881 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 26219783. -/
theorem cell7_meet : iter 16 261902098 = iter 16 2357118881 := by
  decide +kernel
/-- Cell 8 at j = 1776: u = 419 + 1776*512 = 909731, B = 524005138, arrivals 202/202. -/
theorem cell8_arrivals :
    iter 202 524005138 = 1 ∧ iter 202 4716046241 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 524005138 ↔ P 4716046241 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 39344762. -/
theorem cell8_meet : iter 18 524005138 = iter 18 4716046241 := by
  decide +kernel
/-- Cell 9 at j = 1776: u = 675 + 1776*1024 = 1819299, B = 1047916306, arrivals 138/138. -/
theorem cell9_arrivals :
    iter 138 1047916306 = 1 ∧ iter 138 9431246753 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1047916306 ↔ P 9431246753 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 26, value 8298542. -/
theorem cell9_meet : iter 26 1047916306 = iter 26 9431246753 := by
  decide +kernel
/-- Cell 10 at j = 1776: u = 163 + 1776*2048 = 3637411, B = 2095148818, arrivals 158/215. -/
theorem cell10_arrivals :
    iter 158 2095148818 = 1 ∧ iter 215 18856339361 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2095148818 ↔ P 18856339361 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2095148818 ≠ iter k 18856339361 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1776: u = 1187 + 1776*4096 = 7275683, B = 4190793490, arrivals 159/178. -/
theorem cell11_arrivals :
    iter 159 4190793490 = 1 ∧ iter 178 37717141409 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4190793490 ↔ P 37717141409 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4190793490 ≠ iter k 37717141409 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1776: u = 7331 + 1776*8192 = 14556323, B = 8384442130, arrivals 168/198. -/
theorem cell12_arrivals :
    iter 168 8384442130 = 1 ∧ iter 198 75459979169 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8384442130 ↔ P 75459979169 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 197, value 2. -/
theorem cell12_meet : iter 197 8384442130 = iter 197 75459979169 := by
  decide +kernel
/-- Cell 13 at j = 1776: u = 3235 + 1776*16384 = 29101219, B = 16762302226, arrivals 137/153. -/
theorem cell13_arrivals :
    iter 137 16762302226 = 1 ∧ iter 153 150860720033 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16762302226 ↔ P 150860720033 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 152, value 2. -/
theorem cell13_meet : iter 152 16762302226 = iter 152 150860720033 := by
  decide +kernel
/-- Cell 14 at j = 1776: u = 11427 + 1776*32768 = 58207395, B = 33527459602, arrivals 124/138. -/
theorem cell14_arrivals :
    iter 124 33527459602 = 1 ∧ iter 138 301747136417 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33527459602 ↔ P 301747136417 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 137, value 2. -/
theorem cell14_meet : iter 137 33527459602 = iter 137 301747136417 := by
  decide +kernel
/-- Cell 16 at j = 1776: u = 27811 + 1776*131072 = 232811683, B = 134099529490, arrivals 140/267. -/
theorem cell16_arrivals :
    iter 140 134099529490 = 1 ∧ iter 267 1206895765409 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134099529490 ↔ P 1206895765409 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 134099529490 ≠ iter k 1206895765409 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1776: u = 224419 + 1776*262144 = 465792163, B = 268296285970, arrivals 165/173. -/
theorem cell17_arrivals :
    iter 165 268296285970 = 1 ∧ iter 173 2414666573729 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 268296285970 ↔ P 2414666573729 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 172, value 2. -/
theorem cell17_meet : iter 172 268296285970 = iter 172 2414666573729 := by
  decide +kernel
/-- Cell 18 at j = 1776: u = 93347 + 1776*524288 = 931228835, B = 536387809042, arrivals 142/166. -/
theorem cell18_arrivals :
    iter 142 536387809042 = 1 ∧ iter 166 4827490281377 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 536387809042 ↔ P 4827490281377 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 165, value 2. -/
theorem cell18_meet : iter 165 536387809042 = iter 165 4827490281377 := by
  decide +kernel
/-- Cell 28 at j = 1776: u = 409824419 + 1776*452984832 = 804910886051, B = 463628670365458, arrivals 247/179. -/
theorem cell28_arrivals :
    iter 247 463628670365458 = 1 ∧ iter 179 4172658033289121 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 463628670365458 ↔ P 4172658033289121 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 246, value 2. -/
theorem cell28_meet : iter 246 463628670365458 = iter 246 4172658033289121 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1776: [0, 2, 10, 11, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2046034 ≠ iter k 18414305 ∧
    iter k 8187922 ≠ iter k 73691297 ∧
    iter k 2095148818 ≠ iter k 18856339361 ∧
    iter k 4190793490 ≠ iter k 37717141409 ∧
    iter k 134099529490 ≠ iter k 1206895765409 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell10_never_meet k, cell11_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1776
