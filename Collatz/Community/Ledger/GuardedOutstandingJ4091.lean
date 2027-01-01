set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4091.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4091, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4091 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4091.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4091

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










/-- Cell 0 at j = 4091: u = 0 + 4091*2 = 8182, B = 4712914, arrivals 108/92. -/
theorem cell0_arrivals :
    iter 108 4712914 = 1 ∧ iter 92 42416225 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4712914 ↔ P 42416225 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 107, value 2. -/
theorem cell0_meet : iter 107 4712914 = iter 107 42416225 := by
  decide +kernel
/-- Cell 1 at j = 4091: u = 1 + 4091*4 = 16365, B = 9426322, arrivals 128/117. -/
theorem cell1_arrivals :
    iter 128 9426322 = 1 ∧ iter 117 84836897 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9426322 ↔ P 84836897 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9426322 ≠ iter k 84836897 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4091: u = 7 + 4091*8 = 32735, B = 18855442, arrivals 156/118. -/
theorem cell2_arrivals :
    iter 156 18855442 = 1 ∧ iter 118 169698977 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18855442 ↔ P 169698977 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 155, value 2. -/
theorem cell2_meet : iter 155 18855442 = iter 155 169698977 := by
  decide +kernel
/-- Cell 3 at j = 4091: u = 11 + 4091*16 = 65467, B = 37709074, arrivals 92/260. -/
theorem cell3_arrivals :
    iter 92 37709074 = 1 ∧ iter 260 339381665 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37709074 ↔ P 339381665 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 259, value 2. -/
theorem cell3_meet : iter 259 37709074 = iter 259 339381665 := by
  decide +kernel
/-- Cell 4 at j = 4091: u = 19 + 4091*32 = 130931, B = 75416338, arrivals 131/234. -/
theorem cell4_arrivals :
    iter 131 75416338 = 1 ∧ iter 234 678747041 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75416338 ↔ P 678747041 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 75416338 ≠ iter k 678747041 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4091: u = 3 + 4091*64 = 261827, B = 150812434, arrivals 94/197. -/
theorem cell5_arrivals :
    iter 94 150812434 = 1 ∧ iter 197 1357311905 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150812434 ↔ P 1357311905 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 150812434 ≠ iter k 1357311905 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 4091: u = 99 + 4091*128 = 523747, B = 301678354, arrivals 198/236. -/
theorem cell6_arrivals :
    iter 198 301678354 = 1 ∧ iter 236 2715105185 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 301678354 ↔ P 2715105185 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 235, value 2. -/
theorem cell6_meet : iter 235 301678354 = iter 235 2715105185 := by
  decide +kernel
/-- Cell 7 at j = 4091: u = 35 + 4091*256 = 1047331, B = 603262738, arrivals 161/161. -/
theorem cell7_arrivals :
    iter 161 603262738 = 1 ∧ iter 161 5429364641 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 603262738 ↔ P 5429364641 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 21, value 458619914. -/
theorem cell7_meet : iter 21 603262738 = iter 21 5429364641 := by
  decide +kernel
/-- Cell 8 at j = 4091: u = 419 + 4091*512 = 2095011, B = 1206726418, arrivals 97/97. -/
theorem cell8_arrivals :
    iter 97 1206726418 = 1 ∧ iter 97 10860537761 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1206726418 ↔ P 10860537761 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 54, value 18920. -/
theorem cell8_meet : iter 54 1206726418 = iter 54 10860537761 := by
  decide +kernel
/-- Cell 9 at j = 4091: u = 675 + 4091*1024 = 4189859, B = 2413358866, arrivals 98/98. -/
theorem cell9_arrivals :
    iter 98 2413358866 = 1 ∧ iter 98 21720229793 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2413358866 ↔ P 21720229793 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 42, value 1913321. -/
theorem cell9_meet : iter 42 2413358866 = iter 42 21720229793 := by
  decide +kernel
/-- Cell 10 at j = 4091: u = 163 + 4091*2048 = 8378531, B = 4826033938, arrivals 118/102. -/
theorem cell10_arrivals :
    iter 118 4826033938 = 1 ∧ iter 102 43434305441 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4826033938 ↔ P 43434305441 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 117, value 2. -/
theorem cell10_meet : iter 117 4826033938 = iter 117 43434305441 := by
  decide +kernel
/-- Cell 11 at j = 4091: u = 1187 + 4091*4096 = 16757923, B = 9652563730, arrivals 127/127. -/
theorem cell11_arrivals :
    iter 127 9652563730 = 1 ∧ iter 127 86873073569 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9652563730 ↔ P 86873073569 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 37, value 244882604. -/
theorem cell11_meet : iter 37 9652563730 = iter 37 86873073569 := by
  decide +kernel
/-- Cell 12 at j = 4091: u = 7331 + 4091*8192 = 33520803, B = 19307982610, arrivals 250/166. -/
theorem cell12_arrivals :
    iter 250 19307982610 = 1 ∧ iter 166 173771843489 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19307982610 ↔ P 173771843489 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 249, value 2. -/
theorem cell12_meet : iter 249 19307982610 = iter 249 173771843489 := by
  decide +kernel
/-- Cell 13 at j = 4091: u = 3235 + 4091*16384 = 67030179, B = 38609383186, arrivals 289/178. -/
theorem cell13_arrivals :
    iter 289 38609383186 = 1 ∧ iter 178 347484448673 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38609383186 ↔ P 347484448673 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 38609383186 ≠ iter k 347484448673 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4091: u = 11427 + 4091*32768 = 134065315, B = 77221621522, arrivals 122/187. -/
theorem cell14_arrivals :
    iter 122 77221621522 = 1 ∧ iter 187 694994593697 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77221621522 ↔ P 694994593697 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 77221621522 ≠ iter k 694994593697 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4091: u = 27811 + 4091*131072 = 536243363, B = 308876177170, arrivals 170/170. -/
theorem cell16_arrivals :
    iter 170 308876177170 = 1 ∧ iter 170 2779885594529 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 308876177170 ↔ P 2779885594529 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 611504408. -/
theorem cell16_meet : iter 28 308876177170 = iter 28 2779885594529 := by
  decide +kernel
/-- Cell 17 at j = 4091: u = 224419 + 4091*262144 = 1072655523, B = 617849581330, arrivals 247/247. -/
theorem cell17_arrivals :
    iter 247 617849581330 = 1 ∧ iter 247 5560646231969 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 617849581330 ↔ P 5560646231969 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 50, value 154986221. -/
theorem cell17_meet : iter 50 617849581330 = iter 50 5560646231969 := by
  decide +kernel
/-- Cell 18 at j = 4091: u = 93347 + 4091*524288 = 2144955555, B = 1235494399762, arrivals 107/110. -/
theorem cell18_arrivals :
    iter 107 1235494399762 = 1 ∧ iter 110 11119449597857 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1235494399762 ↔ P 11119449597857 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1235494399762 ≠ iter k 11119449597857 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4091: u = 409824419 + 4091*452984832 = 1853570772131, B = 1067656764747538, arrivals 280/280. -/
theorem cell28_arrivals :
    iter 280 1067656764747538 = 1 ∧ iter 280 9608910882727841 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1067656764747538 ↔ P 9608910882727841 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 131, value 12120068. -/
theorem cell28_meet : iter 131 1067656764747538 = iter 131 9608910882727841 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 4091: [1, 4, 5, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9426322 ≠ iter k 84836897 ∧
    iter k 75416338 ≠ iter k 678747041 ∧
    iter k 150812434 ≠ iter k 1357311905 ∧
    iter k 38609383186 ≠ iter k 347484448673 ∧
    iter k 77221621522 ≠ iter k 694994593697 ∧
    iter k 1235494399762 ≠ iter k 11119449597857 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ4091
