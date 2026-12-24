set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2202.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2202, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2202 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2202.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2202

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










/-- Cell 0 at j = 2202: u = 0 + 2202*2 = 4404, B = 2536786, arrivals 104/104. -/
theorem cell0_arrivals :
    iter 104 2536786 = 1 ∧ iter 104 22831073 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2536786 ↔ P 22831073 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 82, value 173. -/
theorem cell0_meet : iter 82 2536786 = iter 82 22831073 := by
  decide +kernel
/-- Cell 1 at j = 2202: u = 1 + 2202*4 = 8809, B = 5074066, arrivals 105/89. -/
theorem cell1_arrivals :
    iter 105 5074066 = 1 ∧ iter 89 45666593 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5074066 ↔ P 45666593 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 104, value 2. -/
theorem cell1_meet : iter 104 5074066 = iter 104 45666593 := by
  decide +kernel
/-- Cell 2 at j = 2202: u = 7 + 2202*8 = 17623, B = 10150930, arrivals 60/136. -/
theorem cell2_arrivals :
    iter 60 10150930 = 1 ∧ iter 136 91358369 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10150930 ↔ P 91358369 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 135, value 2. -/
theorem cell2_meet : iter 135 10150930 = iter 135 91358369 := by
  decide +kernel
/-- Cell 3 at j = 2202: u = 11 + 2202*16 = 35243, B = 20300050, arrivals 164/172. -/
theorem cell3_arrivals :
    iter 164 20300050 = 1 ∧ iter 172 182700449 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20300050 ↔ P 182700449 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 171, value 2. -/
theorem cell3_meet : iter 171 20300050 = iter 171 182700449 := by
  decide +kernel
/-- Cell 4 at j = 2202: u = 19 + 2202*32 = 70483, B = 40598290, arrivals 92/76. -/
theorem cell4_arrivals :
    iter 92 40598290 = 1 ∧ iter 76 365384609 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40598290 ↔ P 365384609 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 91, value 2. -/
theorem cell4_meet : iter 91 40598290 = iter 91 365384609 := by
  decide +kernel
/-- Cell 5 at j = 2202: u = 3 + 2202*64 = 140931, B = 81176338, arrivals 166/109. -/
theorem cell5_arrivals :
    iter 166 81176338 = 1 ∧ iter 109 730587041 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81176338 ↔ P 730587041 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 81176338 ≠ iter k 730587041 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2202: u = 99 + 2202*128 = 281955, B = 162406162, arrivals 94/110. -/
theorem cell6_arrivals :
    iter 94 162406162 = 1 ∧ iter 110 1461655457 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 162406162 ↔ P 1461655457 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 109, value 2. -/
theorem cell6_meet : iter 109 162406162 = iter 109 1461655457 := by
  decide +kernel
/-- Cell 7 at j = 2202: u = 35 + 2202*256 = 563747, B = 324718354, arrivals 168/168. -/
theorem cell7_arrivals :
    iter 168 324718354 = 1 ∧ iter 168 2922465185 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 324718354 ↔ P 2922465185 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 29, value 2892908. -/
theorem cell7_meet : iter 29 324718354 = iter 29 2922465185 := by
  decide +kernel
/-- Cell 8 at j = 2202: u = 419 + 2202*512 = 1127843, B = 649637650, arrivals 177/180. -/
theorem cell8_arrivals :
    iter 177 649637650 = 1 ∧ iter 180 5846738849 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 649637650 ↔ P 5846738849 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 649637650 ≠ iter k 5846738849 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2202: u = 675 + 2202*1024 = 2255523, B = 1299181330, arrivals 178/178. -/
theorem cell9_arrivals :
    iter 178 1299181330 = 1 ∧ iter 178 11692631969 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1299181330 ↔ P 11692631969 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 97, value 158924. -/
theorem cell9_meet : iter 97 1299181330 = iter 97 11692631969 := by
  decide +kernel
/-- Cell 10 at j = 2202: u = 163 + 2202*2048 = 4509859, B = 2597678866, arrivals 114/255. -/
theorem cell10_arrivals :
    iter 114 2597678866 = 1 ∧ iter 255 23379109793 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2597678866 ↔ P 23379109793 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2597678866 ≠ iter k 23379109793 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2202: u = 1187 + 2202*4096 = 9020579, B = 5195853586, arrivals 180/191. -/
theorem cell11_arrivals :
    iter 180 5195853586 = 1 ∧ iter 191 46762682273 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5195853586 ↔ P 46762682273 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5195853586 ≠ iter k 46762682273 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2202: u = 7331 + 2202*8192 = 18046115, B = 10394562322, arrivals 84/181. -/
theorem cell12_arrivals :
    iter 84 10394562322 = 1 ∧ iter 181 93551060897 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10394562322 ↔ P 93551060897 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10394562322 ≠ iter k 93551060897 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2202: u = 3235 + 2202*16384 = 36080803, B = 20782542610, arrivals 258/258. -/
theorem cell13_arrivals :
    iter 258 20782542610 = 1 ∧ iter 258 187042883489 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20782542610 ↔ P 187042883489 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 192, value 47. -/
theorem cell13_meet : iter 192 20782542610 = iter 192 187042883489 := by
  decide +kernel
/-- Cell 14 at j = 2202: u = 11427 + 2202*32768 = 72166563, B = 41567940370, arrivals 156/259. -/
theorem cell14_arrivals :
    iter 156 41567940370 = 1 ∧ iter 259 374111463329 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41567940370 ↔ P 374111463329 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 41567940370 ≠ iter k 374111463329 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2202: u = 27811 + 2202*131072 = 288648355, B = 166261452562, arrivals 215/215. -/
theorem cell16_arrivals :
    iter 215 166261452562 = 1 ∧ iter 215 1496353073057 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 166261452562 ↔ P 1496353073057 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 46, value 8238287. -/
theorem cell16_meet : iter 46 166261452562 = iter 46 1496353073057 := by
  decide +kernel
/-- Cell 17 at j = 2202: u = 224419 + 2202*262144 = 577465507, B = 332620132114, arrivals 89/197. -/
theorem cell17_arrivals :
    iter 89 332620132114 = 1 ∧ iter 197 2993581189025 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 332620132114 ↔ P 2993581189025 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 196, value 2. -/
theorem cell17_meet : iter 196 332620132114 = iter 196 2993581189025 := by
  decide +kernel
/-- Cell 18 at j = 2202: u = 93347 + 2202*524288 = 1154575523, B = 665035501330, arrivals 160/263. -/
theorem cell18_arrivals :
    iter 160 665035501330 = 1 ∧ iter 263 5985319511969 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 665035501330 ↔ P 5985319511969 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 665035501330 ≠ iter k 5985319511969 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2202: u = 409824419 + 2202*452984832 = 997882424483, B = 574780276502290, arrivals 195/195. -/
theorem cell28_arrivals :
    iter 195 574780276502290 = 1 ∧ iter 195 5173022488520609 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 574780276502290 ↔ P 5173022488520609 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 152, value 6806. -/
theorem cell28_meet : iter 152 574780276502290 = iter 152 5173022488520609 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2202: [5, 8, 10, 11, 12, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 81176338 ≠ iter k 730587041 ∧
    iter k 649637650 ≠ iter k 5846738849 ∧
    iter k 2597678866 ≠ iter k 23379109793 ∧
    iter k 5195853586 ≠ iter k 46762682273 ∧
    iter k 10394562322 ≠ iter k 93551060897 ∧
    iter k 41567940370 ≠ iter k 374111463329 ∧
    iter k 665035501330 ≠ iter k 5985319511969 :=
  ⟨cell5_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2202
