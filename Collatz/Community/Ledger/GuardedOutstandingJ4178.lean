set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4178.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4178, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4178 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4178.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4178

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










/-- Cell 0 at j = 4178: u = 0 + 4178*2 = 8356, B = 4813138, arrivals 200/135. -/
theorem cell0_arrivals :
    iter 200 4813138 = 1 ∧ iter 135 43318241 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4813138 ↔ P 43318241 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4813138 ≠ iter k 43318241 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4178: u = 1 + 4178*4 = 16713, B = 9626770, arrivals 98/128. -/
theorem cell1_arrivals :
    iter 98 9626770 = 1 ∧ iter 128 86640929 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9626770 ↔ P 86640929 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 127, value 2. -/
theorem cell1_meet : iter 127 9626770 = iter 127 86640929 := by
  decide +kernel
/-- Cell 2 at j = 4178: u = 7 + 4178*8 = 33431, B = 19256338, arrivals 99/202. -/
theorem cell2_arrivals :
    iter 99 19256338 = 1 ∧ iter 202 173307041 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19256338 ↔ P 173307041 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 19256338 ≠ iter k 173307041 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4178: u = 11 + 4178*16 = 66859, B = 38510866, arrivals 157/130. -/
theorem cell3_arrivals :
    iter 157 38510866 = 1 ∧ iter 130 346597793 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38510866 ↔ P 346597793 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 38510866 ≠ iter k 346597793 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4178: u = 19 + 4178*32 = 133715, B = 77019922, arrivals 69/69. -/
theorem cell4_arrivals :
    iter 69 77019922 = 1 ∧ iter 69 693179297 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77019922 ↔ P 693179297 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 35, value 289478. -/
theorem cell4_meet : iter 35 77019922 = iter 35 693179297 := by
  decide +kernel
/-- Cell 5 at j = 4178: u = 3 + 4178*64 = 267395, B = 154019602, arrivals 186/186. -/
theorem cell5_arrivals :
    iter 186 154019602 = 1 ∧ iter 186 1386176417 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154019602 ↔ P 1386176417 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 31, value 3087353. -/
theorem cell5_meet : iter 31 154019602 = iter 31 1386176417 := by
  decide +kernel
/-- Cell 6 at j = 4178: u = 99 + 4178*128 = 534883, B = 308092690, arrivals 141/160. -/
theorem cell6_arrivals :
    iter 141 308092690 = 1 ∧ iter 160 2772834209 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 308092690 ↔ P 2772834209 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 308092690 ≠ iter k 2772834209 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4178: u = 35 + 4178*256 = 1069603, B = 616091410, arrivals 126/61. -/
theorem cell7_arrivals :
    iter 126 616091410 = 1 ∧ iter 61 5544822689 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 616091410 ↔ P 5544822689 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 616091410 ≠ iter k 5544822689 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 4178: u = 419 + 4178*512 = 2139555, B = 1232383762, arrivals 124/124. -/
theorem cell8_arrivals :
    iter 124 1232383762 = 1 ∧ iter 124 11091453857 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1232383762 ↔ P 11091453857 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 208199585. -/
theorem cell8_meet : iter 20 1232383762 = iter 20 11091453857 := by
  decide +kernel
/-- Cell 9 at j = 4178: u = 675 + 4178*1024 = 4278947, B = 2464673554, arrivals 266/125. -/
theorem cell9_arrivals :
    iter 266 2464673554 = 1 ∧ iter 125 22182061985 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2464673554 ↔ P 22182061985 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2464673554 ≠ iter k 22182061985 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 4178: u = 163 + 4178*2048 = 8556707, B = 4928663314, arrivals 126/129. -/
theorem cell10_arrivals :
    iter 126 4928663314 = 1 ∧ iter 129 44357969825 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4928663314 ↔ P 44357969825 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4928663314 ≠ iter k 44357969825 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4178: u = 1187 + 4178*4096 = 17114275, B = 9857822482, arrivals 130/130. -/
theorem cell11_arrivals :
    iter 130 9857822482 = 1 ∧ iter 130 88720402337 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9857822482 ↔ P 88720402337 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 57, value 4694483. -/
theorem cell11_meet : iter 57 9857822482 = iter 57 88720402337 := by
  decide +kernel
/-- Cell 12 at j = 4178: u = 7331 + 4178*8192 = 34233507, B = 19718500114, arrivals 269/269. -/
theorem cell12_arrivals :
    iter 269 19718500114 = 1 ∧ iter 269 177466501025 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19718500114 ↔ P 177466501025 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 61, value 5282057. -/
theorem cell12_meet : iter 61 19718500114 = iter 61 177466501025 := by
  decide +kernel
/-- Cell 13 at j = 4178: u = 3235 + 4178*16384 = 68455587, B = 39430418194, arrivals 148/148. -/
theorem cell13_arrivals :
    iter 148 39430418194 = 1 ∧ iter 148 354873763745 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39430418194 ↔ P 354873763745 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 138, value 11. -/
theorem cell13_meet : iter 138 39430418194 = iter 138 354873763745 := by
  decide +kernel
/-- Cell 14 at j = 4178: u = 11427 + 4178*32768 = 136916131, B = 78863691538, arrivals 149/149. -/
theorem cell14_arrivals :
    iter 149 78863691538 = 1 ∧ iter 149 709773223841 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78863691538 ↔ P 709773223841 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 67, value 330086. -/
theorem cell14_meet : iter 67 78863691538 = iter 67 709773223841 := by
  decide +kernel
/-- Cell 16 at j = 4178: u = 27811 + 4178*131072 = 547646627, B = 315444457234, arrivals 246/246. -/
theorem cell16_arrivals :
    iter 246 315444457234 = 1 ∧ iter 246 2839000115105 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 315444457234 ↔ P 2839000115105 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 35, value 395196536. -/
theorem cell16_meet : iter 35 315444457234 = iter 35 2839000115105 := by
  decide +kernel
/-- Cell 17 at j = 4178: u = 224419 + 4178*262144 = 1095462051, B = 630986141458, arrivals 190/171. -/
theorem cell17_arrivals :
    iter 190 630986141458 = 1 ∧ iter 171 5678875273121 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 630986141458 ↔ P 5678875273121 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 630986141458 ≠ iter k 5678875273121 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4178: u = 93347 + 4178*524288 = 2190568611, B = 1261767520018, arrivals 99/199. -/
theorem cell18_arrivals :
    iter 99 1261767520018 = 1 ∧ iter 199 11355907680161 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1261767520018 ↔ P 11355907680161 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 198, value 2. -/
theorem cell18_meet : iter 198 1261767520018 = iter 198 11355907680161 := by
  decide +kernel
/-- Cell 28 at j = 4178: u = 409824419 + 4178*452984832 = 1892980452515, B = 1090356740648722, arrivals 280/269. -/
theorem cell28_arrivals :
    iter 280 1090356740648722 = 1 ∧ iter 269 9813210665838497 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1090356740648722 ↔ P 9813210665838497 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1090356740648722 ≠ iter k 9813210665838497 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 4178: [0, 2, 3, 6, 7, 9, 10, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4813138 ≠ iter k 43318241 ∧
    iter k 19256338 ≠ iter k 173307041 ∧
    iter k 38510866 ≠ iter k 346597793 ∧
    iter k 308092690 ≠ iter k 2772834209 ∧
    iter k 616091410 ≠ iter k 5544822689 ∧
    iter k 2464673554 ≠ iter k 22182061985 ∧
    iter k 4928663314 ≠ iter k 44357969825 ∧
    iter k 630986141458 ≠ iter k 5678875273121 ∧
    iter k 1090356740648722 ≠ iter k 9813210665838497 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ4178
