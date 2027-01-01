set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4061.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4061, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4061 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4061.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4061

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










/-- Cell 0 at j = 4061: u = 0 + 4061*2 = 8122, B = 4678354, arrivals 119/287. -/
theorem cell0_arrivals :
    iter 119 4678354 = 1 ∧ iter 287 42105185 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4678354 ↔ P 42105185 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 286, value 2. -/
theorem cell0_meet : iter 286 4678354 = iter 286 42105185 := by
  decide +kernel
/-- Cell 1 at j = 4061: u = 1 + 4061*4 = 16245, B = 9357202, arrivals 101/147. -/
theorem cell1_arrivals :
    iter 101 9357202 = 1 ∧ iter 147 84214817 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9357202 ↔ P 84214817 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 146, value 2. -/
theorem cell1_meet : iter 146 9357202 = iter 146 84214817 := by
  decide +kernel
/-- Cell 2 at j = 4061: u = 7 + 4061*8 = 32495, B = 18717202, arrivals 129/91. -/
theorem cell2_arrivals :
    iter 129 18717202 = 1 ∧ iter 91 168454817 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18717202 ↔ P 168454817 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 128, value 2. -/
theorem cell2_meet : iter 128 18717202 = iter 128 168454817 := by
  decide +kernel
/-- Cell 3 at j = 4061: u = 11 + 4061*16 = 64987, B = 37432594, arrivals 92/92. -/
theorem cell3_arrivals :
    iter 92 37432594 = 1 ∧ iter 92 336893345 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37432594 ↔ P 336893345 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 23, value 2371457. -/
theorem cell3_meet : iter 23 37432594 = iter 23 336893345 := by
  decide +kernel
/-- Cell 4 at j = 4061: u = 19 + 4061*32 = 129971, B = 74863378, arrivals 142/107. -/
theorem cell4_arrivals :
    iter 142 74863378 = 1 ∧ iter 107 673770401 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74863378 ↔ P 673770401 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 74863378 ≠ iter k 673770401 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4061: u = 3 + 4061*64 = 259907, B = 149706514, arrivals 170/143. -/
theorem cell5_arrivals :
    iter 170 149706514 = 1 ∧ iter 143 1347358625 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149706514 ↔ P 1347358625 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 149706514 ≠ iter k 1347358625 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 4061: u = 99 + 4061*128 = 519907, B = 299466514, arrivals 125/133. -/
theorem cell6_arrivals :
    iter 125 299466514 = 1 ∧ iter 133 2695198625 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 299466514 ↔ P 2695198625 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 132, value 2. -/
theorem cell6_meet : iter 132 299466514 = iter 132 2695198625 := by
  decide +kernel
/-- Cell 7 at j = 4061: u = 35 + 4061*256 = 1039651, B = 598839058, arrivals 126/126. -/
theorem cell7_arrivals :
    iter 126 598839058 = 1 ∧ iter 126 5389551521 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 598839058 ↔ P 5389551521 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 97, value 911. -/
theorem cell7_meet : iter 97 598839058 = iter 97 5389551521 := by
  decide +kernel
/-- Cell 8 at j = 4061: u = 419 + 4061*512 = 2079651, B = 1197879058, arrivals 127/97. -/
theorem cell8_arrivals :
    iter 127 1197879058 = 1 ∧ iter 97 10780911521 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1197879058 ↔ P 10780911521 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 126, value 2. -/
theorem cell8_meet : iter 126 1197879058 = iter 126 10780911521 := by
  decide +kernel
/-- Cell 9 at j = 4061: u = 675 + 4061*1024 = 4159139, B = 2395664146, arrivals 166/136. -/
theorem cell9_arrivals :
    iter 166 2395664146 = 1 ∧ iter 136 21560977313 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2395664146 ↔ P 21560977313 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 165, value 2. -/
theorem cell9_meet : iter 165 2395664146 = iter 165 21560977313 := by
  decide +kernel
/-- Cell 10 at j = 4061: u = 163 + 4061*2048 = 8317091, B = 4790644498, arrivals 129/148. -/
theorem cell10_arrivals :
    iter 129 4790644498 = 1 ∧ iter 148 43115800481 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4790644498 ↔ P 43115800481 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4790644498 ≠ iter k 43115800481 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4061: u = 1187 + 4061*4096 = 16635043, B = 9581784850, arrivals 260/149. -/
theorem cell11_arrivals :
    iter 260 9581784850 = 1 ∧ iter 149 86236063649 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9581784850 ↔ P 86236063649 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9581784850 ≠ iter k 86236063649 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 4061: u = 7331 + 4061*8192 = 33275043, B = 19166424850, arrivals 204/242. -/
theorem cell12_arrivals :
    iter 204 19166424850 = 1 ∧ iter 242 172497823649 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19166424850 ↔ P 172497823649 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 241, value 2. -/
theorem cell12_meet : iter 241 19166424850 = iter 241 172497823649 := by
  decide +kernel
/-- Cell 13 at j = 4061: u = 3235 + 4061*16384 = 66538659, B = 38326267666, arrivals 151/178. -/
theorem cell13_arrivals :
    iter 151 38326267666 = 1 ∧ iter 178 344936408993 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38326267666 ↔ P 344936408993 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 38326267666 ≠ iter k 344936408993 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4061: u = 11427 + 4061*32768 = 133082275, B = 76655390482, arrivals 244/244. -/
theorem cell14_arrivals :
    iter 244 76655390482 = 1 ∧ iter 244 689898514337 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76655390482 ↔ P 689898514337 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 167, value 398. -/
theorem cell14_meet : iter 167 76655390482 = iter 167 689898514337 := by
  decide +kernel
/-- Cell 16 at j = 4061: u = 27811 + 4061*131072 = 532311203, B = 306611253010, arrivals 105/181. -/
theorem cell16_arrivals :
    iter 105 306611253010 = 1 ∧ iter 181 2759501277089 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 306611253010 ↔ P 2759501277089 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 180, value 2. -/
theorem cell16_meet : iter 180 306611253010 = iter 180 2759501277089 := by
  decide +kernel
/-- Cell 17 at j = 4061: u = 224419 + 4061*262144 = 1064791203, B = 613319733010, arrivals 106/136. -/
theorem cell17_arrivals :
    iter 106 613319733010 = 1 ∧ iter 136 5519877597089 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 613319733010 ↔ P 5519877597089 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 135, value 2. -/
theorem cell17_meet : iter 135 613319733010 = iter 135 5519877597089 := by
  decide +kernel
/-- Cell 18 at j = 4061: u = 93347 + 4061*524288 = 2129226915, B = 1226434703122, arrivals 183/202. -/
theorem cell18_arrivals :
    iter 183 1226434703122 = 1 ∧ iter 202 11037912328097 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1226434703122 ↔ P 11037912328097 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1226434703122 ≠ iter k 11037912328097 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4061: u = 409824419 + 4061*452984832 = 1839981227171, B = 1059829186850578, arrivals 242/310. -/
theorem cell28_arrivals :
    iter 242 1059829186850578 = 1 ∧ iter 310 9538462681655201 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1059829186850578 ↔ P 9538462681655201 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 309, value 2. -/
theorem cell28_meet : iter 309 1059829186850578 = iter 309 9538462681655201 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 4061: [4, 5, 10, 11, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 74863378 ≠ iter k 673770401 ∧
    iter k 149706514 ≠ iter k 1347358625 ∧
    iter k 4790644498 ≠ iter k 43115800481 ∧
    iter k 9581784850 ≠ iter k 86236063649 ∧
    iter k 38326267666 ≠ iter k 344936408993 ∧
    iter k 1226434703122 ≠ iter k 11037912328097 :=
  ⟨cell4_never_meet k, cell5_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ4061
