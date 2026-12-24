set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2178.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2178, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2178 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2178.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2178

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










/-- Cell 0 at j = 2178: u = 0 + 2178*2 = 4356, B = 2509138, arrivals 107/107. -/
theorem cell0_arrivals :
    iter 107 2509138 = 1 ∧ iter 107 22582241 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2509138 ↔ P 22582241 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 39, value 143228. -/
theorem cell0_meet : iter 39 2509138 = iter 39 22582241 := by
  decide +kernel
/-- Cell 1 at j = 2178: u = 1 + 2178*4 = 8713, B = 5018770, arrivals 135/135. -/
theorem cell1_arrivals :
    iter 135 5018770 = 1 ∧ iter 135 45168929 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5018770 ↔ P 45168929 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 19, value 188417. -/
theorem cell1_meet : iter 19 5018770 = iter 19 45168929 := by
  decide +kernel
/-- Cell 2 at j = 2178: u = 7 + 2178*8 = 17431, B = 10040338, arrivals 90/182. -/
theorem cell2_arrivals :
    iter 90 10040338 = 1 ∧ iter 182 90363041 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10040338 ↔ P 90363041 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 181, value 2. -/
theorem cell2_meet : iter 181 10040338 = iter 181 90363041 := by
  decide +kernel
/-- Cell 3 at j = 2178: u = 11 + 2178*16 = 34859, B = 20078866, arrivals 64/137. -/
theorem cell3_arrivals :
    iter 64 20078866 = 1 ∧ iter 137 180709793 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20078866 ↔ P 180709793 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 20078866 ≠ iter k 180709793 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2178: u = 19 + 2178*32 = 69715, B = 40155922, arrivals 81/111. -/
theorem cell4_arrivals :
    iter 81 40155922 = 1 ∧ iter 111 361403297 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40155922 ↔ P 361403297 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 110, value 2. -/
theorem cell4_meet : iter 110 40155922 = iter 110 361403297 := by
  decide +kernel
/-- Cell 5 at j = 2178: u = 3 + 2178*64 = 139395, B = 80291602, arrivals 109/139. -/
theorem cell5_arrivals :
    iter 109 80291602 = 1 ∧ iter 139 722624417 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80291602 ↔ P 722624417 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 138, value 2. -/
theorem cell5_meet : iter 138 80291602 = iter 138 722624417 := by
  decide +kernel
/-- Cell 6 at j = 2178: u = 99 + 2178*128 = 278883, B = 160636690, arrivals 132/132. -/
theorem cell6_arrivals :
    iter 132 160636690 = 1 ∧ iter 132 1445730209 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 160636690 ↔ P 1445730209 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 27, value 17173298. -/
theorem cell6_meet : iter 27 160636690 = iter 27 1445730209 := by
  decide +kernel
/-- Cell 7 at j = 2178: u = 35 + 2178*256 = 557603, B = 321179410, arrivals 130/130. -/
theorem cell7_arrivals :
    iter 130 321179410 = 1 ∧ iter 130 2890614689 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 321179410 ↔ P 2890614689 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 73, value 45938. -/
theorem cell7_meet : iter 73 321179410 = iter 73 2890614689 := by
  decide +kernel
/-- Cell 8 at j = 2178: u = 419 + 2178*512 = 1115555, B = 642559762, arrivals 69/69. -/
theorem cell8_arrivals :
    iter 69 642559762 = 1 ∧ iter 69 5783037857 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 642559762 ↔ P 5783037857 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 30, value 25760468. -/
theorem cell8_meet : iter 30 642559762 = iter 30 5783037857 := by
  decide +kernel
/-- Cell 9 at j = 2178: u = 675 + 2178*1024 = 2230947, B = 1285025554, arrivals 189/113. -/
theorem cell9_arrivals :
    iter 189 1285025554 = 1 ∧ iter 113 11565229985 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1285025554 ↔ P 11565229985 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 188, value 2. -/
theorem cell9_meet : iter 188 1285025554 = iter 188 11565229985 := by
  decide +kernel
/-- Cell 10 at j = 2178: u = 163 + 2178*2048 = 4460707, B = 2569367314, arrivals 117/171. -/
theorem cell10_arrivals :
    iter 117 2569367314 = 1 ∧ iter 171 23124305825 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2569367314 ↔ P 23124305825 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 170, value 2. -/
theorem cell10_meet : iter 170 2569367314 = iter 170 23124305825 := by
  decide +kernel
/-- Cell 11 at j = 2178: u = 1187 + 2178*4096 = 8922275, B = 5139230482, arrivals 118/183. -/
theorem cell11_arrivals :
    iter 118 5139230482 = 1 ∧ iter 183 46253074337 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5139230482 ↔ P 46253074337 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5139230482 ≠ iter k 46253074337 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2178: u = 7331 + 2178*8192 = 17849507, B = 10281316114, arrivals 127/135. -/
theorem cell12_arrivals :
    iter 127 10281316114 = 1 ∧ iter 135 92531845025 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10281316114 ↔ P 92531845025 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 134, value 2. -/
theorem cell12_meet : iter 134 10281316114 = iter 134 92531845025 := by
  decide +kernel
/-- Cell 13 at j = 2178: u = 3235 + 2178*16384 = 35687587, B = 20556050194, arrivals 155/193. -/
theorem cell13_arrivals :
    iter 155 20556050194 = 1 ∧ iter 193 185004451745 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20556050194 ↔ P 185004451745 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 192, value 2. -/
theorem cell13_meet : iter 192 20556050194 = iter 192 185004451745 := by
  decide +kernel
/-- Cell 14 at j = 2178: u = 11427 + 2178*32768 = 71380131, B = 41114955538, arrivals 121/137. -/
theorem cell14_arrivals :
    iter 121 41114955538 = 1 ∧ iter 137 370034599841 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41114955538 ↔ P 370034599841 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 136, value 2. -/
theorem cell14_meet : iter 136 41114955538 = iter 136 370034599841 := by
  decide +kernel
/-- Cell 16 at j = 2178: u = 27811 + 2178*131072 = 285502627, B = 164449513234, arrivals 123/123. -/
theorem cell16_arrivals :
    iter 123 164449513234 = 1 ∧ iter 123 1480045619105 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 164449513234 ↔ P 1480045619105 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 244179407. -/
theorem cell16_meet : iter 30 164449513234 = iter 30 1480045619105 := by
  decide +kernel
/-- Cell 17 at j = 2178: u = 224419 + 2178*262144 = 571174051, B = 328996253458, arrivals 197/178. -/
theorem cell17_arrivals :
    iter 197 328996253458 = 1 ∧ iter 178 2960966281121 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 328996253458 ↔ P 2960966281121 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 328996253458 ≠ iter k 2960966281121 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2178: u = 93347 + 2178*524288 = 1141992611, B = 657787744018, arrivals 198/190. -/
theorem cell18_arrivals :
    iter 198 657787744018 = 1 ∧ iter 190 5920089696161 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 657787744018 ↔ P 5920089696161 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 197, value 2. -/
theorem cell18_meet : iter 197 657787744018 = iter 197 5920089696161 := by
  decide +kernel
/-- Cell 28 at j = 2178: u = 409824419 + 2178*452984832 = 987010788515, B = 568518214184722, arrivals 187/187. -/
theorem cell28_arrivals :
    iter 187 568518214184722 = 1 ∧ iter 187 5116663927662497 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 568518214184722 ↔ P 5116663927662497 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 42, value 150240979028. -/
theorem cell28_meet : iter 42 568518214184722 = iter 42 5116663927662497 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 2178: [3, 11, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 20078866 ≠ iter k 180709793 ∧
    iter k 5139230482 ≠ iter k 46253074337 ∧
    iter k 328996253458 ≠ iter k 2960966281121 :=
  ⟨cell3_never_meet k, cell11_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2178
