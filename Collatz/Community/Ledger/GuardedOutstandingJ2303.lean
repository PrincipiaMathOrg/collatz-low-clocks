set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2303.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2303, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2303 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2303.  For the 12 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2303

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










/-- Cell 0 at j = 2303: u = 0 + 2303*2 = 4606, B = 2653138, arrivals 180/131. -/
theorem cell0_arrivals :
    iter 180 2653138 = 1 ∧ iter 131 23878241 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2653138 ↔ P 23878241 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2653138 ≠ iter k 23878241 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2303: u = 1 + 2303*4 = 9213, B = 5306770, arrivals 113/254. -/
theorem cell1_arrivals :
    iter 113 5306770 = 1 ∧ iter 254 47760929 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5306770 ↔ P 47760929 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5306770 ≠ iter k 47760929 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2303: u = 7 + 2303*8 = 18431, B = 10616338, arrivals 87/114. -/
theorem cell2_arrivals :
    iter 87 10616338 = 1 ∧ iter 114 95547041 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10616338 ↔ P 95547041 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10616338 ≠ iter k 95547041 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2303: u = 11 + 2303*16 = 36859, B = 21230866, arrivals 88/145. -/
theorem cell3_arrivals :
    iter 88 21230866 = 1 ∧ iter 145 191077793 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21230866 ↔ P 191077793 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 21230866 ≠ iter k 191077793 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2303: u = 19 + 2303*32 = 73715, B = 42459922, arrivals 100/116. -/
theorem cell4_arrivals :
    iter 100 42459922 = 1 ∧ iter 116 382139297 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42459922 ↔ P 382139297 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 115, value 2. -/
theorem cell4_meet : iter 115 42459922 = iter 115 382139297 := by
  decide +kernel
/-- Cell 5 at j = 2303: u = 3 + 2303*64 = 147395, B = 84899602, arrivals 90/117. -/
theorem cell5_arrivals :
    iter 90 84899602 = 1 ∧ iter 117 764096417 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84899602 ↔ P 764096417 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 84899602 ≠ iter k 764096417 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2303: u = 99 + 2303*128 = 294883, B = 169852690, arrivals 194/91. -/
theorem cell6_arrivals :
    iter 194 169852690 = 1 ∧ iter 91 1528674209 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 169852690 ↔ P 1528674209 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 169852690 ≠ iter k 1528674209 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2303: u = 35 + 2303*256 = 589603, B = 339611410, arrivals 138/138. -/
theorem cell7_arrivals :
    iter 138 339611410 = 1 ∧ iter 138 3056502689 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 339611410 ↔ P 3056502689 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 76498850. -/
theorem cell7_meet : iter 18 339611410 = iter 18 3056502689 := by
  decide +kernel
/-- Cell 8 at j = 2303: u = 419 + 2303*512 = 1179555, B = 679423762, arrivals 131/123. -/
theorem cell8_arrivals :
    iter 131 679423762 = 1 ∧ iter 123 6114813857 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 679423762 ↔ P 6114813857 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 130, value 2. -/
theorem cell8_meet : iter 130 679423762 = iter 130 6114813857 := by
  decide +kernel
/-- Cell 9 at j = 2303: u = 675 + 2303*1024 = 2358947, B = 1358753554, arrivals 178/178. -/
theorem cell9_arrivals :
    iter 178 1358753554 = 1 ∧ iter 178 12228781985 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1358753554 ↔ P 12228781985 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 34, value 10213679. -/
theorem cell9_meet : iter 34 1358753554 = iter 34 12228781985 := by
  decide +kernel
/-- Cell 10 at j = 2303: u = 163 + 2303*2048 = 4716707, B = 2716823314, arrivals 141/179. -/
theorem cell10_arrivals :
    iter 141 2716823314 = 1 ∧ iter 179 24451409825 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2716823314 ↔ P 24451409825 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 178, value 2. -/
theorem cell10_meet : iter 178 2716823314 = iter 178 24451409825 := by
  decide +kernel
/-- Cell 11 at j = 2303: u = 1187 + 2303*4096 = 9434275, B = 5434142482, arrivals 180/180. -/
theorem cell11_arrivals :
    iter 180 5434142482 = 1 ∧ iter 180 48907282337 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5434142482 ↔ P 48907282337 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 174, value 20. -/
theorem cell11_meet : iter 174 5434142482 = iter 174 48907282337 := by
  decide +kernel
/-- Cell 12 at j = 2303: u = 7331 + 2303*8192 = 18873507, B = 10871140114, arrivals 192/181. -/
theorem cell12_arrivals :
    iter 192 10871140114 = 1 ∧ iter 181 97840261025 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10871140114 ↔ P 97840261025 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10871140114 ≠ iter k 97840261025 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2303: u = 3235 + 2303*16384 = 37735587, B = 21735698194, arrivals 177/182. -/
theorem cell13_arrivals :
    iter 177 21735698194 = 1 ∧ iter 182 195621283745 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21735698194 ↔ P 195621283745 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 21735698194 ≠ iter k 195621283745 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2303: u = 11427 + 2303*32768 = 75476131, B = 43474251538, arrivals 164/183. -/
theorem cell14_arrivals :
    iter 164 43474251538 = 1 ∧ iter 183 391268263841 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43474251538 ↔ P 391268263841 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 43474251538 ≠ iter k 391268263841 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2303: u = 27811 + 2303*131072 = 301886627, B = 173886697234, arrivals 185/158. -/
theorem cell16_arrivals :
    iter 185 173886697234 = 1 ∧ iter 158 1564980275105 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 173886697234 ↔ P 1564980275105 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 173886697234 ≠ iter k 1564980275105 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2303: u = 224419 + 2303*262144 = 603942051, B = 347870621458, arrivals 102/270. -/
theorem cell17_arrivals :
    iter 102 347870621458 = 1 ∧ iter 270 3130835593121 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 347870621458 ↔ P 3130835593121 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 269, value 2. -/
theorem cell17_meet : iter 269 347870621458 = iter 269 3130835593121 := by
  decide +kernel
/-- Cell 18 at j = 2303: u = 93347 + 2303*524288 = 1207528611, B = 695536480018, arrivals 187/206. -/
theorem cell18_arrivals :
    iter 187 695536480018 = 1 ∧ iter 206 6259828320161 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 695536480018 ↔ P 6259828320161 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 695536480018 ≠ iter k 6259828320161 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2303: u = 409824419 + 2303*452984832 = 1043633892515, B = 601133122088722, arrivals 295/184. -/
theorem cell28_arrivals :
    iter 295 601133122088722 = 1 ∧ iter 184 5410198098798497 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 601133122088722 ↔ P 5410198098798497 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 601133122088722 ≠ iter k 5410198098798497 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 12 opposite-parity cells at j = 2303: [0, 1, 2, 3, 5, 6, 12, 13, 14, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2653138 ≠ iter k 23878241 ∧
    iter k 5306770 ≠ iter k 47760929 ∧
    iter k 10616338 ≠ iter k 95547041 ∧
    iter k 21230866 ≠ iter k 191077793 ∧
    iter k 84899602 ≠ iter k 764096417 ∧
    iter k 169852690 ≠ iter k 1528674209 ∧
    iter k 10871140114 ≠ iter k 97840261025 ∧
    iter k 21735698194 ≠ iter k 195621283745 ∧
    iter k 43474251538 ≠ iter k 391268263841 ∧
    iter k 173886697234 ≠ iter k 1564980275105 ∧
    iter k 695536480018 ≠ iter k 6259828320161 ∧
    iter k 601133122088722 ≠ iter k 5410198098798497 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2303
