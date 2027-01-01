set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3674.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3674, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3674 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3674.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3674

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










/-- Cell 0 at j = 3674: u = 0 + 3674*2 = 7348, B = 4232530, arrivals 119/119. -/
theorem cell0_arrivals :
    iter 119 4232530 = 1 ∧ iter 119 38092769 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4232530 ↔ P 38092769 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 34, value 859025. -/
theorem cell0_meet : iter 34 4232530 = iter 34 38092769 := by
  decide +kernel
/-- Cell 1 at j = 3674: u = 1 + 3674*4 = 14697, B = 8465554, arrivals 120/120. -/
theorem cell1_arrivals :
    iter 120 8465554 = 1 ∧ iter 120 76189985 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8465554 ↔ P 76189985 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 39, value 483230. -/
theorem cell1_meet : iter 39 8465554 = iter 39 76189985 := by
  decide +kernel
/-- Cell 2 at j = 3674: u = 7 + 3674*8 = 29399, B = 16933906, arrivals 132/121. -/
theorem cell2_arrivals :
    iter 132 16933906 = 1 ∧ iter 121 152405153 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16933906 ↔ P 152405153 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16933906 ≠ iter k 152405153 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3674: u = 11 + 3674*16 = 58795, B = 33866002, arrivals 106/106. -/
theorem cell3_arrivals :
    iter 106 33866002 = 1 ∧ iter 106 304794017 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33866002 ↔ P 304794017 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 30, value 4073105. -/
theorem cell3_meet : iter 30 33866002 = iter 30 304794017 := by
  decide +kernel
/-- Cell 4 at j = 3674: u = 19 + 3674*32 = 117587, B = 67730194, arrivals 161/123. -/
theorem cell4_arrivals :
    iter 161 67730194 = 1 ∧ iter 123 609571745 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67730194 ↔ P 609571745 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 160, value 2. -/
theorem cell4_meet : iter 160 67730194 = iter 160 609571745 := by
  decide +kernel
/-- Cell 5 at j = 3674: u = 3 + 3674*64 = 235139, B = 135440146, arrivals 181/124. -/
theorem cell5_arrivals :
    iter 181 135440146 = 1 ∧ iter 124 1218961313 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135440146 ↔ P 1218961313 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 135440146 ≠ iter k 1218961313 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3674: u = 99 + 3674*128 = 470371, B = 270933778, arrivals 109/79. -/
theorem cell6_arrivals :
    iter 109 270933778 = 1 ∧ iter 79 2438404001 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 270933778 ↔ P 2438404001 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 108, value 2. -/
theorem cell6_meet : iter 108 270933778 = iter 108 2438404001 := by
  decide +kernel
/-- Cell 7 at j = 3674: u = 35 + 3674*256 = 940579, B = 541773586, arrivals 80/110. -/
theorem cell7_arrivals :
    iter 80 541773586 = 1 ∧ iter 110 4875962273 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 541773586 ↔ P 4875962273 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 109, value 2. -/
theorem cell7_meet : iter 109 541773586 = iter 109 4875962273 := by
  decide +kernel
/-- Cell 8 at j = 3674: u = 419 + 3674*512 = 1881507, B = 1083748114, arrivals 111/111. -/
theorem cell8_arrivals :
    iter 111 1083748114 = 1 ∧ iter 111 9753733025 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1083748114 ↔ P 9753733025 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 23, value 617925368. -/
theorem cell8_meet : iter 23 1083748114 = iter 23 9753733025 := by
  decide +kernel
/-- Cell 9 at j = 3674: u = 675 + 3674*1024 = 3762851, B = 2167402258, arrivals 185/204. -/
theorem cell9_arrivals :
    iter 185 2167402258 = 1 ∧ iter 204 19506620321 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2167402258 ↔ P 19506620321 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2167402258 ≠ iter k 19506620321 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3674: u = 163 + 3674*2048 = 7524515, B = 4334120722, arrivals 129/186. -/
theorem cell10_arrivals :
    iter 129 4334120722 = 1 ∧ iter 186 39007086497 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4334120722 ↔ P 39007086497 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4334120722 ≠ iter k 39007086497 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3674: u = 1187 + 3674*4096 = 15049891, B = 8668737298, arrivals 244/244. -/
theorem cell11_arrivals :
    iter 244 8668737298 = 1 ∧ iter 244 78018635681 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8668737298 ↔ P 78018635681 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 37, value 219923228. -/
theorem cell11_meet : iter 37 8668737298 = iter 37 78018635681 := by
  decide +kernel
/-- Cell 12 at j = 3674: u = 7331 + 3674*8192 = 30104739, B = 17340329746, arrivals 131/188. -/
theorem cell12_arrivals :
    iter 131 17340329746 = 1 ∧ iter 188 156062967713 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17340329746 ↔ P 156062967713 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17340329746 ≠ iter k 156062967713 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3674: u = 3235 + 3674*16384 = 60198051, B = 34674077458, arrivals 189/189. -/
theorem cell13_arrivals :
    iter 189 34674077458 = 1 ∧ iter 189 312066697121 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34674077458 ↔ P 312066697121 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 76, value 5579246. -/
theorem cell13_meet : iter 76 34674077458 = iter 76 312066697121 := by
  decide +kernel
/-- Cell 14 at j = 3674: u = 11427 + 3674*32768 = 120401059, B = 69351010066, arrivals 133/247. -/
theorem cell14_arrivals :
    iter 133 69351010066 = 1 ∧ iter 247 624159090593 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69351010066 ↔ P 624159090593 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 246, value 2. -/
theorem cell14_meet : iter 246 69351010066 = iter 246 624159090593 := by
  decide +kernel
/-- Cell 16 at j = 3674: u = 27811 + 3674*131072 = 481586339, B = 277393731346, arrivals 192/257. -/
theorem cell16_arrivals :
    iter 192 277393731346 = 1 ∧ iter 257 2496543582113 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 277393731346 ↔ P 2496543582113 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 277393731346 ≠ iter k 2496543582113 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3674: u = 224419 + 3674*262144 = 963341475, B = 554884689682, arrivals 177/258. -/
theorem cell17_arrivals :
    iter 177 554884689682 = 1 ∧ iter 258 4993962207137 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 554884689682 ↔ P 4993962207137 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 554884689682 ≠ iter k 4993962207137 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3674: u = 93347 + 3674*524288 = 1926327459, B = 1109564616466, arrivals 213/175. -/
theorem cell18_arrivals :
    iter 213 1109564616466 = 1 ∧ iter 175 9986081548193 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1109564616466 ↔ P 9986081548193 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 212, value 2. -/
theorem cell18_meet : iter 212 1109564616466 = iter 212 9986081548193 := by
  decide +kernel
/-- Cell 28 at j = 3674: u = 409824419 + 3674*452984832 = 1664676097187, B = 958853431979794, arrivals 256/161. -/
theorem cell28_arrivals :
    iter 256 958853431979794 = 1 ∧ iter 161 8629680887818145 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 958853431979794 ↔ P 8629680887818145 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 958853431979794 ≠ iter k 8629680887818145 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 3674: [2, 5, 9, 10, 12, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 16933906 ≠ iter k 152405153 ∧
    iter k 135440146 ≠ iter k 1218961313 ∧
    iter k 2167402258 ≠ iter k 19506620321 ∧
    iter k 4334120722 ≠ iter k 39007086497 ∧
    iter k 17340329746 ≠ iter k 156062967713 ∧
    iter k 277393731346 ≠ iter k 2496543582113 ∧
    iter k 554884689682 ≠ iter k 4993962207137 ∧
    iter k 958853431979794 ≠ iter k 8629680887818145 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3674
