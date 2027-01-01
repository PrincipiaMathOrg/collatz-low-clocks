set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3612.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3612, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3612 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3612.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3612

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










/-- Cell 0 at j = 3612: u = 0 + 3612*2 = 7224, B = 4161106, arrivals 106/92. -/
theorem cell0_arrivals :
    iter 106 4161106 = 1 ∧ iter 92 37449953 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4161106 ↔ P 37449953 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 105, value 2. -/
theorem cell0_meet : iter 105 4161106 = iter 105 37449953 := by
  decide +kernel
/-- Cell 1 at j = 3612: u = 1 + 3612*4 = 14449, B = 8322706, arrivals 131/196. -/
theorem cell1_arrivals :
    iter 131 8322706 = 1 ∧ iter 196 74904353 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8322706 ↔ P 74904353 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8322706 ≠ iter k 74904353 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3612: u = 7 + 3612*8 = 28903, B = 16648210, arrivals 132/197. -/
theorem cell2_arrivals :
    iter 132 16648210 = 1 ∧ iter 197 149833889 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16648210 ↔ P 149833889 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16648210 ≠ iter k 149833889 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3612: u = 11 + 3612*16 = 57803, B = 33294610, arrivals 160/98. -/
theorem cell3_arrivals :
    iter 160 33294610 = 1 ∧ iter 98 299651489 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33294610 ↔ P 299651489 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 159, value 2. -/
theorem cell3_meet : iter 159 33294610 = iter 159 299651489 := by
  decide +kernel
/-- Cell 4 at j = 3612: u = 19 + 3612*32 = 115603, B = 66587410, arrivals 199/199. -/
theorem cell4_arrivals :
    iter 199 66587410 = 1 ∧ iter 199 599286689 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66587410 ↔ P 599286689 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 64, value 60203. -/
theorem cell4_meet : iter 64 66587410 = iter 64 599286689 := by
  decide +kernel
/-- Cell 5 at j = 3612: u = 3 + 3612*64 = 231171, B = 133154578, arrivals 162/143. -/
theorem cell5_arrivals :
    iter 162 133154578 = 1 ∧ iter 143 1198391201 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133154578 ↔ P 1198391201 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 133154578 ≠ iter k 1198391201 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3612: u = 99 + 3612*128 = 462435, B = 266362642, arrivals 163/163. -/
theorem cell6_arrivals :
    iter 163 266362642 = 1 ∧ iter 163 2397263777 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 266362642 ↔ P 2397263777 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 31, value 593255. -/
theorem cell6_meet : iter 31 266362642 = iter 31 2397263777 := by
  decide +kernel
/-- Cell 7 at j = 3612: u = 35 + 3612*256 = 924707, B = 532631314, arrivals 102/102. -/
theorem cell7_arrivals :
    iter 102 532631314 = 1 ∧ iter 102 4793681825 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 532631314 ↔ P 4793681825 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 53323274. -/
theorem cell7_meet : iter 16 532631314 = iter 16 4793681825 := by
  decide +kernel
/-- Cell 8 at j = 3612: u = 419 + 3612*512 = 1849763, B = 1065463570, arrivals 165/119. -/
theorem cell8_arrivals :
    iter 165 1065463570 = 1 ∧ iter 119 9589172129 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1065463570 ↔ P 9589172129 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 164, value 2. -/
theorem cell8_meet : iter 164 1065463570 = iter 164 9589172129 := by
  decide +kernel
/-- Cell 9 at j = 3612: u = 675 + 3612*1024 = 3699363, B = 2130833170, arrivals 204/204. -/
theorem cell9_arrivals :
    iter 204 2130833170 = 1 ∧ iter 204 19177498529 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2130833170 ↔ P 19177498529 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 32, value 192208322. -/
theorem cell9_meet : iter 32 2130833170 = iter 32 19177498529 := by
  decide +kernel
/-- Cell 10 at j = 3612: u = 163 + 3612*2048 = 7397539, B = 4260982546, arrivals 132/105. -/
theorem cell10_arrivals :
    iter 132 4260982546 = 1 ∧ iter 105 38348842913 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4260982546 ↔ P 38348842913 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4260982546 ≠ iter k 38348842913 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3612: u = 1187 + 3612*4096 = 14795939, B = 8522460946, arrivals 328/149. -/
theorem cell11_arrivals :
    iter 328 8522460946 = 1 ∧ iter 149 76702148513 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8522460946 ↔ P 76702148513 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8522460946 ≠ iter k 76702148513 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3612: u = 7331 + 3612*8192 = 29596835, B = 17047777042, arrivals 142/150. -/
theorem cell12_arrivals :
    iter 142 17047777042 = 1 ∧ iter 150 153429993377 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17047777042 ↔ P 153429993377 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 149, value 2. -/
theorem cell12_meet : iter 149 17047777042 = iter 149 153429993377 := by
  decide +kernel
/-- Cell 13 at j = 3612: u = 3235 + 3612*16384 = 59182243, B = 34088972050, arrivals 235/235. -/
theorem cell13_arrivals :
    iter 235 34088972050 = 1 ∧ iter 235 306800748449 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34088972050 ↔ P 306800748449 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 104, value 7916393. -/
theorem cell13_meet : iter 104 34088972050 = iter 104 306800748449 := by
  decide +kernel
/-- Cell 14 at j = 3612: u = 11427 + 3612*32768 = 118369443, B = 68180799250, arrivals 209/209. -/
theorem cell14_arrivals :
    iter 209 68180799250 = 1 ∧ iter 209 613627193249 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68180799250 ↔ P 613627193249 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 112, value 61850. -/
theorem cell14_meet : iter 112 68180799250 = iter 112 613627193249 := by
  decide +kernel
/-- Cell 16 at j = 3612: u = 27811 + 3612*131072 = 473459875, B = 272712888082, arrivals 108/108. -/
theorem cell16_arrivals :
    iter 108 272712888082 = 1 ∧ iter 108 2454415992737 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 272712888082 ↔ P 2454415992737 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 40, value 96092264. -/
theorem cell16_meet : iter 40 272712888082 = iter 40 2454415992737 := by
  decide +kernel
/-- Cell 17 at j = 3612: u = 224419 + 3612*262144 = 947088547, B = 545523003154, arrivals 212/250. -/
theorem cell17_arrivals :
    iter 212 545523003154 = 1 ∧ iter 250 4909707028385 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 545523003154 ↔ P 4909707028385 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 249, value 2. -/
theorem cell17_meet : iter 249 545523003154 = iter 249 4909707028385 := by
  decide +kernel
/-- Cell 18 at j = 3612: u = 93347 + 3612*524288 = 1893821603, B = 1090841243410, arrivals 113/110. -/
theorem cell18_arrivals :
    iter 113 1090841243410 = 1 ∧ iter 110 9817571190689 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1090841243410 ↔ P 9817571190689 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1090841243410 ≠ iter k 9817571190689 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3612: u = 409824419 + 3612*452984832 = 1636591037603, B = 942676437659410, arrivals 199/199. -/
theorem cell28_arrivals :
    iter 199 942676437659410 = 1 ∧ iter 199 8484087938934689 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 942676437659410 ↔ P 8484087938934689 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 172, value 629. -/
theorem cell28_meet : iter 172 942676437659410 = iter 172 8484087938934689 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3612: [1, 2, 5, 10, 11, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8322706 ≠ iter k 74904353 ∧
    iter k 16648210 ≠ iter k 149833889 ∧
    iter k 133154578 ≠ iter k 1198391201 ∧
    iter k 4260982546 ≠ iter k 38348842913 ∧
    iter k 8522460946 ≠ iter k 76702148513 ∧
    iter k 1090841243410 ≠ iter k 9817571190689 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell10_never_meet k, cell11_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3612
