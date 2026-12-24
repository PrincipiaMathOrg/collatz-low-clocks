set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1973.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1973, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1973 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1973.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1973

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










/-- Cell 0 at j = 1973: u = 0 + 1973*2 = 3946, B = 2272978, arrivals 145/91. -/
theorem cell0_arrivals :
    iter 145 2272978 = 1 ∧ iter 91 20456801 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2272978 ↔ P 20456801 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 144, value 2. -/
theorem cell0_meet : iter 144 2272978 = iter 144 20456801 := by
  decide +kernel
/-- Cell 1 at j = 1973: u = 1 + 1973*4 = 7893, B = 4546450, arrivals 165/203. -/
theorem cell1_arrivals :
    iter 165 4546450 = 1 ∧ iter 203 40918049 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4546450 ↔ P 40918049 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 202, value 2. -/
theorem cell1_meet : iter 202 4546450 = iter 202 40918049 := by
  decide +kernel
/-- Cell 2 at j = 1973: u = 7 + 1973*8 = 15791, B = 9095698, arrivals 82/147. -/
theorem cell2_arrivals :
    iter 82 9095698 = 1 ∧ iter 147 81861281 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9095698 ↔ P 81861281 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9095698 ≠ iter k 81861281 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1973: u = 11 + 1973*16 = 31579, B = 18189586, arrivals 148/167. -/
theorem cell3_arrivals :
    iter 148 18189586 = 1 ∧ iter 167 163706273 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18189586 ↔ P 163706273 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 18189586 ≠ iter k 163706273 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1973: u = 19 + 1973*32 = 63155, B = 36377362, arrivals 144/160. -/
theorem cell4_arrivals :
    iter 144 36377362 = 1 ∧ iter 160 327396257 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36377362 ↔ P 327396257 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 159, value 2. -/
theorem cell4_meet : iter 159 36377362 = iter 159 327396257 := by
  decide +kernel
/-- Cell 5 at j = 1973: u = 3 + 1973*64 = 126275, B = 72734482, arrivals 188/93. -/
theorem cell5_arrivals :
    iter 188 72734482 = 1 ∧ iter 93 654610337 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72734482 ↔ P 654610337 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 72734482 ≠ iter k 654610337 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1973: u = 99 + 1973*128 = 252643, B = 145522450, arrivals 357/86. -/
theorem cell6_arrivals :
    iter 357 145522450 = 1 ∧ iter 86 1309702049 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145522450 ↔ P 1309702049 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 145522450 ≠ iter k 1309702049 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1973: u = 35 + 1973*256 = 505123, B = 290950930, arrivals 98/190. -/
theorem cell7_arrivals :
    iter 98 290950930 = 1 ∧ iter 190 2618558369 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 290950930 ↔ P 2618558369 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 189, value 2. -/
theorem cell7_meet : iter 189 290950930 = iter 189 2618558369 := by
  decide +kernel
/-- Cell 8 at j = 1973: u = 419 + 1973*512 = 1010595, B = 582102802, arrivals 191/126. -/
theorem cell8_arrivals :
    iter 191 582102802 = 1 ∧ iter 126 5238925217 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 582102802 ↔ P 5238925217 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 582102802 ≠ iter k 5238925217 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1973: u = 675 + 1973*1024 = 2021027, B = 1164111634, arrivals 154/154. -/
theorem cell9_arrivals :
    iter 154 1164111634 = 1 ∧ iter 154 10477004705 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1164111634 ↔ P 10477004705 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 36874811. -/
theorem cell9_meet : iter 24 1164111634 = iter 24 10477004705 := by
  decide +kernel
/-- Cell 10 at j = 1973: u = 163 + 1973*2048 = 4040867, B = 2327539474, arrivals 193/220. -/
theorem cell10_arrivals :
    iter 193 2327539474 = 1 ∧ iter 220 20947855265 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2327539474 ↔ P 20947855265 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2327539474 ≠ iter k 20947855265 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1973: u = 1187 + 1973*4096 = 8082595, B = 4655574802, arrivals 102/175. -/
theorem cell11_arrivals :
    iter 102 4655574802 = 1 ∧ iter 175 41900173217 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4655574802 ↔ P 41900173217 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4655574802 ≠ iter k 41900173217 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1973: u = 7331 + 1973*8192 = 16170147, B = 9314004754, arrivals 222/168. -/
theorem cell12_arrivals :
    iter 222 9314004754 = 1 ∧ iter 168 83826042785 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9314004754 ↔ P 83826042785 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 221, value 2. -/
theorem cell12_meet : iter 221 9314004754 = iter 221 83826042785 := by
  decide +kernel
/-- Cell 13 at j = 1973: u = 3235 + 1973*16384 = 32328867, B = 18621427474, arrivals 104/196. -/
theorem cell13_arrivals :
    iter 104 18621427474 = 1 ∧ iter 196 167592847265 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18621427474 ↔ P 167592847265 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 195, value 2. -/
theorem cell13_meet : iter 195 18621427474 = iter 195 167592847265 := by
  decide +kernel
/-- Cell 14 at j = 1973: u = 11427 + 1973*32768 = 64662691, B = 37245710098, arrivals 224/178. -/
theorem cell14_arrivals :
    iter 224 37245710098 = 1 ∧ iter 178 335211390881 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37245710098 ↔ P 335211390881 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 223, value 2. -/
theorem cell14_meet : iter 223 37245710098 = iter 223 335211390881 := by
  decide +kernel
/-- Cell 16 at j = 1973: u = 27811 + 1973*131072 = 258632867, B = 148972531474, arrivals 161/134. -/
theorem cell16_arrivals :
    iter 161 148972531474 = 1 ∧ iter 134 1340752783265 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148972531474 ↔ P 1340752783265 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 148972531474 ≠ iter k 1340752783265 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1973: u = 224419 + 1973*262144 = 517434531, B = 298042289938, arrivals 162/173. -/
theorem cell17_arrivals :
    iter 162 298042289938 = 1 ∧ iter 173 2682380609441 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 298042289938 ↔ P 2682380609441 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 298042289938 ≠ iter k 2682380609441 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1973: u = 93347 + 1973*524288 = 1034513571, B = 595879816978, arrivals 239/247. -/
theorem cell18_arrivals :
    iter 239 595879816978 = 1 ∧ iter 247 5362918352801 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 595879816978 ↔ P 5362918352801 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 246, value 2. -/
theorem cell18_meet : iter 246 595879816978 = iter 246 5362918352801 := by
  decide +kernel
/-- Cell 28 at j = 1973: u = 409824419 + 1973*452984832 = 894148897955, B = 515029765222162, arrivals 233/214. -/
theorem cell28_arrivals :
    iter 233 515029765222162 = 1 ∧ iter 214 4635267886999457 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 515029765222162 ↔ P 4635267886999457 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 515029765222162 ≠ iter k 4635267886999457 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 1973: [2, 3, 5, 6, 8, 10, 11, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9095698 ≠ iter k 81861281 ∧
    iter k 18189586 ≠ iter k 163706273 ∧
    iter k 72734482 ≠ iter k 654610337 ∧
    iter k 145522450 ≠ iter k 1309702049 ∧
    iter k 582102802 ≠ iter k 5238925217 ∧
    iter k 2327539474 ≠ iter k 20947855265 ∧
    iter k 4655574802 ≠ iter k 41900173217 ∧
    iter k 148972531474 ≠ iter k 1340752783265 ∧
    iter k 298042289938 ≠ iter k 2682380609441 ∧
    iter k 515029765222162 ≠ iter k 4635267886999457 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1973
