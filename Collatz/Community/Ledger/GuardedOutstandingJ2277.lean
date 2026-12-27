set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2277.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2277, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2277 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2277.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2277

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










/-- Cell 0 at j = 2277: u = 0 + 2277*2 = 4554, B = 2623186, arrivals 161/104. -/
theorem cell0_arrivals :
    iter 161 2623186 = 1 ∧ iter 104 23608673 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2623186 ↔ P 23608673 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2623186 ≠ iter k 23608673 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2277: u = 1 + 2277*4 = 9109, B = 5246866, arrivals 78/116. -/
theorem cell1_arrivals :
    iter 78 5246866 = 1 ∧ iter 116 47221793 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5246866 ↔ P 47221793 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 115, value 2. -/
theorem cell1_meet : iter 115 5246866 = iter 115 47221793 := by
  decide +kernel
/-- Cell 2 at j = 2277: u = 7 + 2277*8 = 18223, B = 10496530, arrivals 117/190. -/
theorem cell2_arrivals :
    iter 117 10496530 = 1 ∧ iter 190 94468769 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10496530 ↔ P 94468769 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10496530 ≠ iter k 94468769 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2277: u = 11 + 2277*16 = 36443, B = 20991250, arrivals 191/164. -/
theorem cell3_arrivals :
    iter 191 20991250 = 1 ∧ iter 164 188921249 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20991250 ↔ P 188921249 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 20991250 ≠ iter k 188921249 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2277: u = 19 + 2277*32 = 72883, B = 41980690, arrivals 108/108. -/
theorem cell4_arrivals :
    iter 108 41980690 = 1 ∧ iter 108 377826209 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41980690 ↔ P 377826209 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 51, value 142166. -/
theorem cell4_meet : iter 51 41980690 = iter 51 377826209 := by
  decide +kernel
/-- Cell 5 at j = 2277: u = 3 + 2277*64 = 145731, B = 83941138, arrivals 109/128. -/
theorem cell5_arrivals :
    iter 109 83941138 = 1 ∧ iter 128 755470241 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83941138 ↔ P 755470241 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 83941138 ≠ iter k 755470241 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2277: u = 99 + 2277*128 = 291555, B = 167935762, arrivals 105/83. -/
theorem cell6_arrivals :
    iter 105 167935762 = 1 ∧ iter 83 1511421857 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 167935762 ↔ P 1511421857 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 104, value 2. -/
theorem cell6_meet : iter 104 167935762 = iter 104 1511421857 := by
  decide +kernel
/-- Cell 7 at j = 2277: u = 35 + 2277*256 = 582947, B = 335777554, arrivals 84/84. -/
theorem cell7_arrivals :
    iter 84 335777554 = 1 ∧ iter 84 3021997985 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 335777554 ↔ P 3021997985 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 26, value 23931470. -/
theorem cell7_meet : iter 26 335777554 = iter 26 3021997985 := by
  decide +kernel
/-- Cell 8 at j = 2277: u = 419 + 2277*512 = 1166243, B = 671756050, arrivals 188/107. -/
theorem cell8_arrivals :
    iter 188 671756050 = 1 ∧ iter 107 6045804449 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 671756050 ↔ P 6045804449 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 671756050 ≠ iter k 6045804449 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2277: u = 675 + 2277*1024 = 2332323, B = 1343418130, arrivals 132/235. -/
theorem cell9_arrivals :
    iter 132 1343418130 = 1 ∧ iter 235 12090763169 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1343418130 ↔ P 12090763169 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1343418130 ≠ iter k 12090763169 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2277: u = 163 + 2277*2048 = 4663459, B = 2686152466, arrivals 133/236. -/
theorem cell10_arrivals :
    iter 133 2686152466 = 1 ∧ iter 236 24175372193 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2686152466 ↔ P 24175372193 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2686152466 ≠ iter k 24175372193 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2277: u = 1187 + 2277*4096 = 9327779, B = 5372800786, arrivals 126/172. -/
theorem cell11_arrivals :
    iter 126 5372800786 = 1 ∧ iter 172 48355207073 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5372800786 ↔ P 48355207073 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 171, value 2. -/
theorem cell11_meet : iter 171 5372800786 = iter 171 48355207073 := by
  decide +kernel
/-- Cell 12 at j = 2277: u = 7331 + 2277*8192 = 18660515, B = 10748456722, arrivals 127/211. -/
theorem cell12_arrivals :
    iter 127 10748456722 = 1 ∧ iter 211 96736110497 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10748456722 ↔ P 96736110497 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 210, value 2. -/
theorem cell12_meet : iter 210 10748456722 = iter 210 96736110497 := by
  decide +kernel
/-- Cell 13 at j = 2277: u = 3235 + 2277*16384 = 37309603, B = 21490331410, arrivals 112/239. -/
theorem cell13_arrivals :
    iter 112 21490331410 = 1 ∧ iter 239 193412982689 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21490331410 ↔ P 193412982689 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 21490331410 ≠ iter k 193412982689 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2277: u = 11427 + 2277*32768 = 74624163, B = 42983517970, arrivals 202/129. -/
theorem cell14_arrivals :
    iter 202 42983517970 = 1 ∧ iter 129 386851661729 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42983517970 ↔ P 386851661729 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 42983517970 ≠ iter k 386851661729 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2277: u = 27811 + 2277*131072 = 298478755, B = 171923762962, arrivals 204/196. -/
theorem cell16_arrivals :
    iter 204 171923762962 = 1 ∧ iter 196 1547313866657 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 171923762962 ↔ P 1547313866657 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 203, value 2. -/
theorem cell16_meet : iter 203 171923762962 = iter 203 1547313866657 := by
  decide +kernel
/-- Cell 17 at j = 2277: u = 224419 + 2277*262144 = 597126307, B = 343944752914, arrivals 132/132. -/
theorem cell17_arrivals :
    iter 132 343944752914 = 1 ∧ iter 132 3095502776225 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 343944752914 ↔ P 3095502776225 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 126, value 20. -/
theorem cell17_meet : iter 126 343944752914 = iter 126 3095502776225 := by
  decide +kernel
/-- Cell 18 at j = 2277: u = 93347 + 2277*524288 = 1193897123, B = 687684742930, arrivals 179/179. -/
theorem cell18_arrivals :
    iter 179 687684742930 = 1 ∧ iter 179 6189162686369 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 687684742930 ↔ P 6189162686369 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 80, value 6915761. -/
theorem cell18_meet : iter 80 687684742930 = iter 80 6189162686369 := by
  decide +kernel
/-- Cell 28 at j = 2277: u = 409824419 + 2277*452984832 = 1031856286883, B = 594349221244690, arrivals 314/138. -/
theorem cell28_arrivals :
    iter 314 594349221244690 = 1 ∧ iter 138 5349142991202209 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 594349221244690 ↔ P 5349142991202209 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 313, value 2. -/
theorem cell28_meet : iter 313 594349221244690 = iter 313 5349142991202209 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 2277: [0, 2, 3, 5, 8, 9, 10, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2623186 ≠ iter k 23608673 ∧
    iter k 10496530 ≠ iter k 94468769 ∧
    iter k 20991250 ≠ iter k 188921249 ∧
    iter k 83941138 ≠ iter k 755470241 ∧
    iter k 671756050 ≠ iter k 6045804449 ∧
    iter k 1343418130 ≠ iter k 12090763169 ∧
    iter k 2686152466 ≠ iter k 24175372193 ∧
    iter k 21490331410 ≠ iter k 193412982689 ∧
    iter k 42983517970 ≠ iter k 386851661729 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2277
