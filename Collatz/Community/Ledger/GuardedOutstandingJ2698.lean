set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2698.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2698, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2698 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2698.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2698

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










/-- Cell 0 at j = 2698: u = 0 + 2698*2 = 5396, B = 3108178, arrivals 90/82. -/
theorem cell0_arrivals :
    iter 90 3108178 = 1 ∧ iter 82 27973601 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3108178 ↔ P 27973601 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 89, value 2. -/
theorem cell0_meet : iter 89 3108178 = iter 89 27973601 := by
  decide +kernel
/-- Cell 1 at j = 2698: u = 1 + 2698*4 = 10793, B = 6216850, arrivals 72/129. -/
theorem cell1_arrivals :
    iter 72 6216850 = 1 ∧ iter 129 55951649 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6216850 ↔ P 55951649 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6216850 ≠ iter k 55951649 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2698: u = 7 + 2698*8 = 21591, B = 12436498, arrivals 106/92. -/
theorem cell2_arrivals :
    iter 106 12436498 = 1 ∧ iter 92 111928481 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12436498 ↔ P 111928481 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 105, value 2. -/
theorem cell2_meet : iter 105 12436498 = iter 105 111928481 := by
  decide +kernel
/-- Cell 3 at j = 2698: u = 11 + 2698*16 = 43179, B = 24871186, arrivals 107/177. -/
theorem cell3_arrivals :
    iter 107 24871186 = 1 ∧ iter 177 223840673 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24871186 ↔ P 223840673 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 176, value 2. -/
theorem cell3_meet : iter 176 24871186 = iter 176 223840673 := by
  decide +kernel
/-- Cell 4 at j = 2698: u = 19 + 2698*32 = 86355, B = 49740562, arrivals 75/108. -/
theorem cell4_arrivals :
    iter 75 49740562 = 1 ∧ iter 108 447665057 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49740562 ↔ P 447665057 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 49740562 ≠ iter k 447665057 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2698: u = 3 + 2698*64 = 172675, B = 99460882, arrivals 179/144. -/
theorem cell5_arrivals :
    iter 179 99460882 = 1 ∧ iter 144 895147937 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99460882 ↔ P 895147937 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 99460882 ≠ iter k 895147937 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2698: u = 99 + 2698*128 = 345443, B = 198975250, arrivals 115/88. -/
theorem cell6_arrivals :
    iter 115 198975250 = 1 ∧ iter 88 1790777249 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 198975250 ↔ P 1790777249 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 198975250 ≠ iter k 1790777249 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2698: u = 35 + 2698*256 = 690723, B = 397856530, arrivals 89/89. -/
theorem cell7_arrivals :
    iter 89 397856530 = 1 ∧ iter 89 3580708769 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 397856530 ↔ P 3580708769 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 23, value 8401763. -/
theorem cell7_meet : iter 23 397856530 = iter 23 3580708769 := by
  decide +kernel
/-- Cell 8 at j = 2698: u = 419 + 2698*512 = 1381795, B = 795914002, arrivals 174/90. -/
theorem cell8_arrivals :
    iter 174 795914002 = 1 ∧ iter 90 7163226017 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 795914002 ↔ P 7163226017 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 173, value 2. -/
theorem cell8_meet : iter 173 795914002 = iter 173 7163226017 := by
  decide +kernel
/-- Cell 9 at j = 2698: u = 675 + 2698*1024 = 2763427, B = 1591734034, arrivals 202/202. -/
theorem cell9_arrivals :
    iter 202 1591734034 = 1 ∧ iter 202 14325606305 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1591734034 ↔ P 14325606305 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 73, value 682985. -/
theorem cell9_meet : iter 73 1591734034 = iter 73 14325606305 := by
  decide +kernel
/-- Cell 10 at j = 2698: u = 163 + 2698*2048 = 5525667, B = 3182784274, arrivals 138/176. -/
theorem cell10_arrivals :
    iter 138 3182784274 = 1 ∧ iter 176 28645058465 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3182784274 ↔ P 28645058465 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 175, value 2. -/
theorem cell10_meet : iter 175 3182784274 = iter 175 28645058465 := by
  decide +kernel
/-- Cell 11 at j = 2698: u = 1187 + 2698*4096 = 11052195, B = 6366064402, arrivals 215/139. -/
theorem cell11_arrivals :
    iter 215 6366064402 = 1 ∧ iter 139 57294579617 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6366064402 ↔ P 57294579617 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 214, value 2. -/
theorem cell11_meet : iter 214 6366064402 = iter 214 57294579617 := by
  decide +kernel
/-- Cell 12 at j = 2698: u = 7331 + 2698*8192 = 22109347, B = 12734983954, arrivals 205/205. -/
theorem cell12_arrivals :
    iter 205 12734983954 = 1 ∧ iter 205 114614855585 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12734983954 ↔ P 114614855585 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 44, value 7572251. -/
theorem cell12_meet : iter 44 12734983954 = iter 44 114614855585 := by
  decide +kernel
/-- Cell 13 at j = 2698: u = 3235 + 2698*16384 = 44207267, B = 25463385874, arrivals 179/117. -/
theorem cell13_arrivals :
    iter 179 25463385874 = 1 ∧ iter 117 229170472865 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25463385874 ↔ P 229170472865 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 178, value 2. -/
theorem cell13_meet : iter 178 25463385874 = iter 178 229170472865 := by
  decide +kernel
/-- Cell 14 at j = 2698: u = 11427 + 2698*32768 = 88419491, B = 50929626898, arrivals 188/226. -/
theorem cell14_arrivals :
    iter 188 50929626898 = 1 ∧ iter 226 458366642081 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50929626898 ↔ P 458366642081 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 225, value 2. -/
theorem cell14_meet : iter 225 50929626898 = iter 225 458366642081 := by
  decide +kernel
/-- Cell 16 at j = 2698: u = 27811 + 2698*131072 = 353660067, B = 203708198674, arrivals 120/204. -/
theorem cell16_arrivals :
    iter 120 203708198674 = 1 ∧ iter 204 1833373788065 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 203708198674 ↔ P 1833373788065 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 203, value 2. -/
theorem cell16_meet : iter 203 203708198674 = iter 203 1833373788065 := by
  decide +kernel
/-- Cell 17 at j = 2698: u = 224419 + 2698*262144 = 707488931, B = 407513624338, arrivals 99/248. -/
theorem cell17_arrivals :
    iter 99 407513624338 = 1 ∧ iter 248 3667622619041 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 407513624338 ↔ P 3667622619041 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 407513624338 ≠ iter k 3667622619041 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2698: u = 93347 + 2698*524288 = 1414622371, B = 814822485778, arrivals 206/222. -/
theorem cell18_arrivals :
    iter 206 814822485778 = 1 ∧ iter 222 7333402372001 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 814822485778 ↔ P 7333402372001 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 221, value 2. -/
theorem cell18_meet : iter 221 814822485778 = iter 221 7333402372001 := by
  decide +kernel
/-- Cell 28 at j = 2698: u = 409824419 + 2698*452984832 = 1222562901155, B = 704196231065362, arrivals 254/197. -/
theorem cell28_arrivals :
    iter 254 704196231065362 = 1 ∧ iter 197 6337766079588257 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 704196231065362 ↔ P 6337766079588257 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 704196231065362 ≠ iter k 6337766079588257 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 2698: [1, 4, 5, 6, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6216850 ≠ iter k 55951649 ∧
    iter k 49740562 ≠ iter k 447665057 ∧
    iter k 99460882 ≠ iter k 895147937 ∧
    iter k 198975250 ≠ iter k 1790777249 ∧
    iter k 407513624338 ≠ iter k 3667622619041 ∧
    iter k 704196231065362 ≠ iter k 6337766079588257 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2698
