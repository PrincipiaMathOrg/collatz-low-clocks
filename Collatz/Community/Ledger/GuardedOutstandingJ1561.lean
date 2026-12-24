set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1561.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1561, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1561 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1561.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1561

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










/-- Cell 0 at j = 1561: u = 0 + 1561*2 = 3122, B = 1798354, arrivals 78/105. -/
theorem cell0_arrivals :
    iter 78 1798354 = 1 ∧ iter 105 16185185 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1798354 ↔ P 16185185 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1798354 ≠ iter k 16185185 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1561: u = 1 + 1561*4 = 6245, B = 3597202, arrivals 63/79. -/
theorem cell1_arrivals :
    iter 63 3597202 = 1 ∧ iter 79 32374817 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3597202 ↔ P 32374817 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 78, value 2. -/
theorem cell1_meet : iter 78 3597202 = iter 78 32374817 := by
  decide +kernel
/-- Cell 2 at j = 1561: u = 7 + 1561*8 = 12495, B = 7197202, arrivals 96/145. -/
theorem cell2_arrivals :
    iter 96 7197202 = 1 ∧ iter 145 64774817 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7197202 ↔ P 64774817 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7197202 ≠ iter k 64774817 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1561: u = 11 + 1561*16 = 24987, B = 14392594, arrivals 165/97. -/
theorem cell3_arrivals :
    iter 165 14392594 = 1 ∧ iter 97 129533345 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14392594 ↔ P 129533345 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 164, value 2. -/
theorem cell3_meet : iter 164 14392594 = iter 164 129533345 := by
  decide +kernel
/-- Cell 4 at j = 1561: u = 19 + 1561*32 = 49971, B = 28783378, arrivals 98/98. -/
theorem cell4_arrivals :
    iter 98 28783378 = 1 ∧ iter 98 259050401 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28783378 ↔ P 259050401 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 51, value 3611. -/
theorem cell4_meet : iter 51 28783378 = iter 51 259050401 := by
  decide +kernel
/-- Cell 5 at j = 1561: u = 3 + 1561*64 = 99907, B = 57546514, arrivals 110/110. -/
theorem cell5_arrivals :
    iter 110 57546514 = 1 ∧ iter 110 517918625 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57546514 ↔ P 517918625 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 86, value 2198. -/
theorem cell5_meet : iter 86 57546514 = iter 86 517918625 := by
  decide +kernel
/-- Cell 6 at j = 1561: u = 99 + 1561*128 = 199907, B = 115146514, arrivals 168/168. -/
theorem cell6_arrivals :
    iter 168 115146514 = 1 ∧ iter 168 1036318625 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115146514 ↔ P 1036318625 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 39, value 2190926. -/
theorem cell6_meet : iter 39 115146514 = iter 39 1036318625 := by
  decide +kernel
/-- Cell 7 at j = 1561: u = 35 + 1561*256 = 399651, B = 230199058, arrivals 101/101. -/
theorem cell7_arrivals :
    iter 101 230199058 = 1 ∧ iter 101 2071791521 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 230199058 ↔ P 2071791521 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 34568849. -/
theorem cell7_meet : iter 17 230199058 = iter 17 2071791521 := by
  decide +kernel
/-- Cell 8 at j = 1561: u = 419 + 1561*512 = 799651, B = 460599058, arrivals 113/70. -/
theorem cell8_arrivals :
    iter 113 460599058 = 1 ∧ iter 70 4145391521 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 460599058 ↔ P 4145391521 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 460599058 ≠ iter k 4145391521 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1561: u = 675 + 1561*1024 = 1599139, B = 921104146, arrivals 103/103. -/
theorem cell9_arrivals :
    iter 103 921104146 = 1 ∧ iter 103 8289937313 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 921104146 ↔ P 8289937313 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 27, value 3647153. -/
theorem cell9_meet : iter 27 921104146 = iter 27 8289937313 := by
  decide +kernel
/-- Cell 10 at j = 1561: u = 163 + 1561*2048 = 3197091, B = 1841524498, arrivals 88/156. -/
theorem cell10_arrivals :
    iter 88 1841524498 = 1 ∧ iter 156 16573720481 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1841524498 ↔ P 16573720481 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 155, value 2. -/
theorem cell10_meet : iter 155 1841524498 = iter 155 16573720481 := by
  decide +kernel
/-- Cell 11 at j = 1561: u = 1187 + 1561*4096 = 6395043, B = 3683544850, arrivals 105/162. -/
theorem cell11_arrivals :
    iter 105 3683544850 = 1 ∧ iter 162 33151903649 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3683544850 ↔ P 33151903649 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3683544850 ≠ iter k 33151903649 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1561: u = 7331 + 1561*8192 = 12795043, B = 7369944850, arrivals 155/174. -/
theorem cell12_arrivals :
    iter 155 7369944850 = 1 ∧ iter 174 66329503649 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7369944850 ↔ P 66329503649 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7369944850 ≠ iter k 66329503649 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1561: u = 3235 + 1561*16384 = 25578659, B = 14733307666, arrivals 91/175. -/
theorem cell13_arrivals :
    iter 91 14733307666 = 1 ∧ iter 175 132599768993 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14733307666 ↔ P 132599768993 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 174, value 2. -/
theorem cell13_meet : iter 174 14733307666 = iter 174 132599768993 := by
  decide +kernel
/-- Cell 14 at j = 1561: u = 11427 + 1561*32768 = 51162275, B = 29469470482, arrivals 165/165. -/
theorem cell14_arrivals :
    iter 165 29469470482 = 1 ∧ iter 165 265225234337 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29469470482 ↔ P 265225234337 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 84, value 6176. -/
theorem cell14_meet : iter 84 29469470482 = iter 84 265225234337 := by
  decide +kernel
/-- Cell 16 at j = 1561: u = 27811 + 1561*131072 = 204631203, B = 117867573010, arrivals 148/148. -/
theorem cell16_arrivals :
    iter 148 117867573010 = 1 ∧ iter 148 1060808157089 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117867573010 ↔ P 1060808157089 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 62, value 584696. -/
theorem cell16_meet : iter 62 117867573010 = iter 62 1060808157089 := by
  decide +kernel
/-- Cell 17 at j = 1561: u = 224419 + 1561*262144 = 409431203, B = 235832373010, arrivals 152/179. -/
theorem cell17_arrivals :
    iter 152 235832373010 = 1 ∧ iter 179 2122491357089 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 235832373010 ↔ P 2122491357089 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 235832373010 ≠ iter k 2122491357089 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1561: u = 93347 + 1561*524288 = 818506915, B = 471459983122, arrivals 123/123. -/
theorem cell18_arrivals :
    iter 123 471459983122 = 1 ∧ iter 123 4243139848097 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 471459983122 ↔ P 4243139848097 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 70, value 19979705. -/
theorem cell18_meet : iter 70 471459983122 = iter 70 4243139848097 := by
  decide +kernel
/-- Cell 28 at j = 1561: u = 409824419 + 1561*452984832 = 707519147171, B = 407531028770578, arrivals 220/220. -/
theorem cell28_arrivals :
    iter 220 407531028770578 = 1 ∧ iter 220 3667779258935201 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 407531028770578 ↔ P 3667779258935201 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 36, value 85094140835. -/
theorem cell28_meet : iter 36 407531028770578 = iter 36 3667779258935201 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1561: [0, 2, 8, 11, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1798354 ≠ iter k 16185185 ∧
    iter k 7197202 ≠ iter k 64774817 ∧
    iter k 460599058 ≠ iter k 4145391521 ∧
    iter k 3683544850 ≠ iter k 33151903649 ∧
    iter k 7369944850 ≠ iter k 66329503649 ∧
    iter k 235832373010 ≠ iter k 2122491357089 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell8_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1561
