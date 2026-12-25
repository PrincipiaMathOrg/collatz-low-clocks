set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1553.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1553, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1553 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1553.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1553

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










/-- Cell 0 at j = 1553: u = 0 + 1553*2 = 3106, B = 1789138, arrivals 67/151. -/
theorem cell0_arrivals :
    iter 67 1789138 = 1 ∧ iter 151 16102241 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1789138 ↔ P 16102241 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 150, value 2. -/
theorem cell0_meet : iter 150 1789138 = iter 150 16102241 := by
  decide +kernel
/-- Cell 1 at j = 1553: u = 1 + 1553*4 = 6213, B = 3578770, arrivals 68/179. -/
theorem cell1_arrivals :
    iter 68 3578770 = 1 ∧ iter 179 32208929 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3578770 ↔ P 32208929 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3578770 ≠ iter k 32208929 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1553: u = 7 + 1553*8 = 12431, B = 7160338, arrivals 145/145. -/
theorem cell2_arrivals :
    iter 145 7160338 = 1 ∧ iter 145 64443041 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7160338 ↔ P 64443041 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 82, value 1460. -/
theorem cell2_meet : iter 82 7160338 = iter 82 64443041 := by
  decide +kernel
/-- Cell 3 at j = 1553: u = 11 + 1553*16 = 24859, B = 14318866, arrivals 154/108. -/
theorem cell3_arrivals :
    iter 154 14318866 = 1 ∧ iter 108 128869793 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14318866 ↔ P 128869793 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 153, value 2. -/
theorem cell3_meet : iter 153 14318866 = iter 153 128869793 := by
  decide +kernel
/-- Cell 4 at j = 1553: u = 19 + 1553*32 = 49715, B = 28635922, arrivals 174/174. -/
theorem cell4_arrivals :
    iter 174 28635922 = 1 ∧ iter 174 257723297 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28635922 ↔ P 257723297 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 23, value 5442491. -/
theorem cell4_meet : iter 23 28635922 = iter 23 257723297 := by
  decide +kernel
/-- Cell 5 at j = 1553: u = 3 + 1553*64 = 99395, B = 57251602, arrivals 102/102. -/
theorem cell5_arrivals :
    iter 102 57251602 = 1 ∧ iter 102 515264417 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57251602 ↔ P 515264417 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 35, value 5809826. -/
theorem cell5_meet : iter 35 57251602 = iter 35 515264417 := by
  decide +kernel
/-- Cell 6 at j = 1553: u = 99 + 1553*128 = 198883, B = 114556690, arrivals 111/149. -/
theorem cell6_arrivals :
    iter 111 114556690 = 1 ∧ iter 149 1031010209 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114556690 ↔ P 1031010209 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 148, value 2. -/
theorem cell6_meet : iter 148 114556690 = iter 148 1031010209 := by
  decide +kernel
/-- Cell 7 at j = 1553: u = 35 + 1553*256 = 397603, B = 229019410, arrivals 74/74. -/
theorem cell7_arrivals :
    iter 74 229019410 = 1 ∧ iter 74 2061174689 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 229019410 ↔ P 2061174689 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 34391702. -/
theorem cell7_meet : iter 17 229019410 = iter 17 2061174689 := by
  decide +kernel
/-- Cell 8 at j = 1553: u = 419 + 1553*512 = 795555, B = 458239762, arrivals 113/78. -/
theorem cell8_arrivals :
    iter 113 458239762 = 1 ∧ iter 78 4124157857 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 458239762 ↔ P 4124157857 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 458239762 ≠ iter k 4124157857 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1553: u = 675 + 1553*1024 = 1590947, B = 916385554, arrivals 114/114. -/
theorem cell9_arrivals :
    iter 114 916385554 = 1 ∧ iter 114 8247469985 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 916385554 ↔ P 8247469985 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 41, value 4359080. -/
theorem cell9_meet : iter 41 916385554 = iter 41 8247469985 := by
  decide +kernel
/-- Cell 10 at j = 1553: u = 163 + 1553*2048 = 3180707, B = 1832087314, arrivals 126/107. -/
theorem cell10_arrivals :
    iter 126 1832087314 = 1 ∧ iter 107 16488785825 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1832087314 ↔ P 16488785825 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1832087314 ≠ iter k 16488785825 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1553: u = 1187 + 1553*4096 = 6362275, B = 3664670482, arrivals 78/162. -/
theorem cell11_arrivals :
    iter 78 3664670482 = 1 ∧ iter 162 32982034337 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3664670482 ↔ P 32982034337 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 161, value 2. -/
theorem cell11_meet : iter 161 3664670482 = iter 161 32982034337 := by
  decide +kernel
/-- Cell 12 at j = 1553: u = 7331 + 1553*8192 = 12729507, B = 7332196114, arrivals 144/144. -/
theorem cell12_arrivals :
    iter 144 7332196114 = 1 ∧ iter 144 65989765025 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7332196114 ↔ P 65989765025 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 134, value 11. -/
theorem cell12_meet : iter 134 7332196114 = iter 134 65989765025 := by
  decide +kernel
/-- Cell 13 at j = 1553: u = 3235 + 1553*16384 = 25447587, B = 14657810194, arrivals 221/183. -/
theorem cell13_arrivals :
    iter 221 14657810194 = 1 ∧ iter 183 131920291745 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14657810194 ↔ P 131920291745 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 220, value 2. -/
theorem cell13_meet : iter 220 14657810194 = iter 220 131920291745 := by
  decide +kernel
/-- Cell 14 at j = 1553: u = 11427 + 1553*32768 = 50900131, B = 29318475538, arrivals 222/249. -/
theorem cell14_arrivals :
    iter 222 29318475538 = 1 ∧ iter 249 263866279841 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29318475538 ↔ P 263866279841 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 29318475538 ≠ iter k 263866279841 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1553: u = 27811 + 1553*131072 = 203582627, B = 117263593234, arrivals 194/232. -/
theorem cell16_arrivals :
    iter 194 117263593234 = 1 ∧ iter 232 1055372339105 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117263593234 ↔ P 1055372339105 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 231, value 2. -/
theorem cell16_meet : iter 231 117263593234 = iter 231 1055372339105 := by
  decide +kernel
/-- Cell 17 at j = 1553: u = 224419 + 1553*262144 = 407334051, B = 234624413458, arrivals 160/168. -/
theorem cell17_arrivals :
    iter 160 234624413458 = 1 ∧ iter 168 2111619721121 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 234624413458 ↔ P 2111619721121 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 167, value 2. -/
theorem cell17_meet : iter 167 234624413458 = iter 167 2111619721121 := by
  decide +kernel
/-- Cell 18 at j = 1553: u = 93347 + 1553*524288 = 814312611, B = 469044064018, arrivals 196/196. -/
theorem cell18_arrivals :
    iter 196 469044064018 = 1 ∧ iter 196 4221396576161 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 469044064018 ↔ P 4221396576161 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 159, value 7688. -/
theorem cell18_meet : iter 159 469044064018 = iter 159 4221396576161 := by
  decide +kernel
/-- Cell 28 at j = 1553: u = 409824419 + 1553*452984832 = 703895268515, B = 405443674664722, arrivals 258/231. -/
theorem cell28_arrivals :
    iter 258 405443674664722 = 1 ∧ iter 231 3648993071982497 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 405443674664722 ↔ P 3648993071982497 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 405443674664722 ≠ iter k 3648993071982497 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 1553: [1, 8, 10, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3578770 ≠ iter k 32208929 ∧
    iter k 458239762 ≠ iter k 4124157857 ∧
    iter k 1832087314 ≠ iter k 16488785825 ∧
    iter k 29318475538 ≠ iter k 263866279841 ∧
    iter k 405443674664722 ≠ iter k 3648993071982497 :=
  ⟨cell1_never_meet k, cell8_never_meet k, cell10_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1553
