set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 470.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 470, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 470 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 470.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ470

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










/-- Cell 0 at j = 470: u = 0 + 470*2 = 940, B = 541522, arrivals 162/162. -/
theorem cell0_arrivals :
    iter 162 541522 = 1 ∧ iter 162 4873697 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 541522 ↔ P 4873697 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 28, value 86840. -/
theorem cell0_meet : iter 28 541522 = iter 28 4873697 := by
  decide +kernel
/-- Cell 1 at j = 470: u = 1 + 470*4 = 1881, B = 1083538, arrivals 79/79. -/
theorem cell1_arrivals :
    iter 79 1083538 = 1 ∧ iter 79 9751841 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1083538 ↔ P 9751841 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 18, value 244073. -/
theorem cell1_meet : iter 18 1083538 = iter 18 9751841 := by
  decide +kernel
/-- Cell 2 at j = 470: u = 7 + 470*8 = 3767, B = 2169874, arrivals 80/145. -/
theorem cell2_arrivals :
    iter 80 2169874 = 1 ∧ iter 145 19528865 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2169874 ↔ P 19528865 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2169874 ≠ iter k 19528865 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 470: u = 11 + 470*16 = 7531, B = 4337938, arrivals 146/119. -/
theorem cell3_arrivals :
    iter 146 4337938 = 1 ∧ iter 119 39041441 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4337938 ↔ P 39041441 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 4337938 ≠ iter k 39041441 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 470: u = 19 + 470*32 = 15059, B = 8674066, arrivals 50/139. -/
theorem cell4_arrivals :
    iter 50 8674066 = 1 ∧ iter 139 78066593 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8674066 ↔ P 78066593 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 8674066 ≠ iter k 78066593 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 470: u = 3 + 470*64 = 30083, B = 17327890, arrivals 167/167. -/
theorem cell5_arrivals :
    iter 167 17327890 = 1 ∧ iter 167 155951009 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17327890 ↔ P 155951009 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 31, value 38594. -/
theorem cell5_meet : iter 31 17327890 = iter 31 155951009 := by
  decide +kernel
/-- Cell 6 at j = 470: u = 99 + 470*128 = 60259, B = 34709266, arrivals 122/152. -/
theorem cell6_arrivals :
    iter 122 34709266 = 1 ∧ iter 152 312383393 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34709266 ↔ P 312383393 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 151, value 2. -/
theorem cell6_meet : iter 151 34709266 = iter 151 312383393 := by
  decide +kernel
/-- Cell 7 at j = 470: u = 35 + 470*256 = 120355, B = 69324562, arrivals 142/85. -/
theorem cell7_arrivals :
    iter 142 69324562 = 1 ∧ iter 85 623921057 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69324562 ↔ P 623921057 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 69324562 ≠ iter k 623921057 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 470: u = 419 + 470*512 = 241059, B = 138850066, arrivals 227/143. -/
theorem cell8_arrivals :
    iter 227 138850066 = 1 ∧ iter 143 1249650593 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138850066 ↔ P 1249650593 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 226, value 2. -/
theorem cell8_meet : iter 226 138850066 = iter 226 1249650593 := by
  decide +kernel
/-- Cell 9 at j = 470: u = 675 + 470*1024 = 481955, B = 277606162, arrivals 125/247. -/
theorem cell9_arrivals :
    iter 125 277606162 = 1 ∧ iter 247 2498455457 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 277606162 ↔ P 2498455457 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 246, value 2. -/
theorem cell9_meet : iter 246 277606162 = iter 246 2498455457 := by
  decide +kernel
/-- Cell 10 at j = 470: u = 163 + 470*2048 = 962723, B = 554528530, arrivals 172/229. -/
theorem cell10_arrivals :
    iter 172 554528530 = 1 ∧ iter 229 4990756769 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 554528530 ↔ P 4990756769 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 554528530 ≠ iter k 4990756769 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 470: u = 1187 + 470*4096 = 1926307, B = 1109552914, arrivals 127/127. -/
theorem cell11_arrivals :
    iter 127 1109552914 = 1 ∧ iter 127 9985976225 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1109552914 ↔ P 9985976225 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 100, value 629. -/
theorem cell11_meet : iter 100 1109552914 = iter 100 9985976225 := by
  decide +kernel
/-- Cell 12 at j = 470: u = 7331 + 470*8192 = 3857571, B = 2221960978, arrivals 155/155. -/
theorem cell12_arrivals :
    iter 155 2221960978 = 1 ∧ iter 155 19997648801 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2221960978 ↔ P 19997648801 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 50, value 61931. -/
theorem cell12_meet : iter 50 2221960978 = iter 50 19997648801 := by
  decide +kernel
/-- Cell 13 at j = 470: u = 3235 + 470*16384 = 7703715, B = 4437339922, arrivals 175/159. -/
theorem cell13_arrivals :
    iter 175 4437339922 = 1 ∧ iter 159 39936059297 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4437339922 ↔ P 39936059297 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 174, value 2. -/
theorem cell13_meet : iter 174 4437339922 = iter 174 39936059297 := by
  decide +kernel
/-- Cell 14 at j = 470: u = 11427 + 470*32768 = 15412387, B = 8877534994, arrivals 111/160. -/
theorem cell14_arrivals :
    iter 111 8877534994 = 1 ∧ iter 160 79897814945 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8877534994 ↔ P 79897814945 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 8877534994 ≠ iter k 79897814945 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 470: u = 27811 + 470*131072 = 61631651, B = 35499831058, arrivals 151/235. -/
theorem cell16_arrivals :
    iter 151 35499831058 = 1 ∧ iter 235 319498479521 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35499831058 ↔ P 319498479521 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 234, value 2. -/
theorem cell16_meet : iter 234 35499831058 = iter 234 319498479521 := by
  decide +kernel
/-- Cell 17 at j = 470: u = 224419 + 470*262144 = 123432099, B = 71096889106, arrivals 152/217. -/
theorem cell17_arrivals :
    iter 152 71096889106 = 1 ∧ iter 217 639872001953 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71096889106 ↔ P 639872001953 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 71096889106 ≠ iter k 639872001953 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 470: u = 93347 + 470*524288 = 246508707, B = 141989015314, arrivals 172/172. -/
theorem cell18_arrivals :
    iter 172 141989015314 = 1 ∧ iter 172 1277901137825 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141989015314 ↔ P 1277901137825 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 63, value 1056530. -/
theorem cell18_meet : iter 63 141989015314 = iter 63 1277901137825 := by
  decide +kernel
/-- Cell 28 at j = 470: u = 409824419 + 470*452984832 = 213312695459, B = 122868112584466, arrivals 169/223. -/
theorem cell28_arrivals :
    iter 169 122868112584466 = 1 ∧ iter 223 1105813013260193 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122868112584466 ↔ P 1105813013260193 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 222, value 2. -/
theorem cell28_meet : iter 222 122868112584466 = iter 222 1105813013260193 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 470: [2, 3, 4, 7, 10, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2169874 ≠ iter k 19528865 ∧
    iter k 4337938 ≠ iter k 39041441 ∧
    iter k 8674066 ≠ iter k 78066593 ∧
    iter k 69324562 ≠ iter k 623921057 ∧
    iter k 554528530 ≠ iter k 4990756769 ∧
    iter k 8877534994 ≠ iter k 79897814945 ∧
    iter k 71096889106 ≠ iter k 639872001953 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell7_never_meet k, cell10_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ470
