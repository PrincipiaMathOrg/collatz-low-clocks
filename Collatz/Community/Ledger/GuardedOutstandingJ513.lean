set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 513.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 513, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 513 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 513.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ513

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










/-- Cell 0 at j = 513: u = 0 + 513*2 = 1026, B = 591058, arrivals 59/143. -/
theorem cell0_arrivals :
    iter 59 591058 = 1 ∧ iter 143 5319521 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 591058 ↔ P 5319521 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 142, value 2. -/
theorem cell0_meet : iter 142 591058 = iter 142 5319521 := by
  decide +kernel
/-- Cell 1 at j = 513: u = 1 + 513*4 = 2053, B = 1182610, arrivals 106/255. -/
theorem cell1_arrivals :
    iter 106 1182610 = 1 ∧ iter 255 10643489 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1182610 ↔ P 10643489 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1182610 ≠ iter k 10643489 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 513: u = 7 + 513*8 = 4111, B = 2368018, arrivals 83/83. -/
theorem cell2_arrivals :
    iter 83 2368018 = 1 ∧ iter 83 21312161 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2368018 ↔ P 21312161 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 37, value 20027. -/
theorem cell2_meet : iter 37 2368018 = iter 37 21312161 := by
  decide +kernel
/-- Cell 3 at j = 513: u = 11 + 513*16 = 8219, B = 4734226, arrivals 84/165. -/
theorem cell3_arrivals :
    iter 84 4734226 = 1 ∧ iter 165 42608033 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4734226 ↔ P 42608033 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 4734226 ≠ iter k 42608033 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 513: u = 19 + 513*32 = 16435, B = 9466642, arrivals 85/185. -/
theorem cell4_arrivals :
    iter 85 9466642 = 1 ∧ iter 185 85199777 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9466642 ↔ P 85199777 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 184, value 2. -/
theorem cell4_meet : iter 184 9466642 = iter 184 85199777 := by
  decide +kernel
/-- Cell 5 at j = 513: u = 3 + 513*64 = 32835, B = 18913042, arrivals 91/102. -/
theorem cell5_arrivals :
    iter 91 18913042 = 1 ∧ iter 102 170217377 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18913042 ↔ P 170217377 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 18913042 ≠ iter k 170217377 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 513: u = 99 + 513*128 = 65763, B = 37879570, arrivals 130/149. -/
theorem cell6_arrivals :
    iter 130 37879570 = 1 ∧ iter 149 340916129 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37879570 ↔ P 340916129 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 37879570 ≠ iter k 340916129 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 513: u = 35 + 513*256 = 131363, B = 75665170, arrivals 88/88. -/
theorem cell7_arrivals :
    iter 88 75665170 = 1 ∧ iter 88 680986529 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75665170 ↔ P 680986529 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 11362592. -/
theorem cell7_meet : iter 17 75665170 = iter 17 680986529 := by
  decide +kernel
/-- Cell 8 at j = 513: u = 419 + 513*512 = 263075, B = 151531282, arrivals 197/113. -/
theorem cell8_arrivals :
    iter 197 151531282 = 1 ∧ iter 113 1363781537 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151531282 ↔ P 1363781537 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 196, value 2. -/
theorem cell8_meet : iter 196 151531282 = iter 196 1363781537 := by
  decide +kernel
/-- Cell 9 at j = 513: u = 675 + 513*1024 = 525987, B = 302968594, arrivals 160/160. -/
theorem cell9_arrivals :
    iter 160 302968594 = 1 ∧ iter 160 2726717345 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 302968594 ↔ P 2726717345 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 28790822. -/
theorem cell9_meet : iter 24 302968594 = iter 24 2726717345 := by
  decide +kernel
/-- Cell 10 at j = 513: u = 163 + 513*2048 = 1050787, B = 605253394, arrivals 175/199. -/
theorem cell10_arrivals :
    iter 175 605253394 = 1 ∧ iter 199 5447280545 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 605253394 ↔ P 5447280545 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 198, value 2. -/
theorem cell10_meet : iter 198 605253394 = iter 198 5447280545 := by
  decide +kernel
/-- Cell 11 at j = 513: u = 1187 + 513*4096 = 2102435, B = 1211002642, arrivals 124/124. -/
theorem cell11_arrivals :
    iter 124 1211002642 = 1 ∧ iter 124 10899023777 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1211002642 ↔ P 10899023777 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 56, value 1153406. -/
theorem cell11_meet : iter 56 1211002642 = iter 56 10899023777 := by
  decide +kernel
/-- Cell 12 at j = 513: u = 7331 + 513*8192 = 4209827, B = 2424860434, arrivals 109/182. -/
theorem cell12_arrivals :
    iter 109 2424860434 = 1 ∧ iter 182 21823743905 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2424860434 ↔ P 21823743905 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2424860434 ≠ iter k 21823743905 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 513: u = 3235 + 513*16384 = 8408227, B = 4843138834, arrivals 94/175. -/
theorem cell13_arrivals :
    iter 94 4843138834 = 1 ∧ iter 175 43588249505 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4843138834 ↔ P 43588249505 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 4843138834 ≠ iter k 43588249505 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 513: u = 11427 + 513*32768 = 16821411, B = 9689132818, arrivals 157/195. -/
theorem cell14_arrivals :
    iter 157 9689132818 = 1 ∧ iter 195 87202195361 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9689132818 ↔ P 87202195361 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 194, value 2. -/
theorem cell14_meet : iter 194 9689132818 = iter 194 87202195361 := by
  decide +kernel
/-- Cell 16 at j = 513: u = 27811 + 513*131072 = 67267747, B = 38746222354, arrivals 186/270. -/
theorem cell16_arrivals :
    iter 186 38746222354 = 1 ∧ iter 270 348716001185 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38746222354 ↔ P 348716001185 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 269, value 2. -/
theorem cell16_meet : iter 269 38746222354 = iter 269 348716001185 := by
  decide +kernel
/-- Cell 17 at j = 513: u = 224419 + 513*262144 = 134704291, B = 77589671698, arrivals 114/271. -/
theorem cell17_arrivals :
    iter 114 77589671698 = 1 ∧ iter 271 698307045281 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77589671698 ↔ P 698307045281 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 77589671698 ≠ iter k 698307045281 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 513: u = 93347 + 513*524288 = 269053091, B = 154974580498, arrivals 131/329. -/
theorem cell18_arrivals :
    iter 131 154974580498 = 1 ∧ iter 329 1394771224481 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154974580498 ↔ P 1394771224481 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 328, value 2. -/
theorem cell18_meet : iter 328 154974580498 = iter 328 1394771224481 := by
  decide +kernel
/-- Cell 28 at j = 513: u = 409824419 + 513*452984832 = 232791043235, B = 134087640903442, arrivals 212/212. -/
theorem cell28_arrivals :
    iter 212 134087640903442 = 1 ∧ iter 212 1206788768130977 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134087640903442 ↔ P 1206788768130977 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 44, value 8858756828. -/
theorem cell28_meet : iter 44 134087640903442 = iter 44 1206788768130977 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 513: [1, 3, 5, 6, 12, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1182610 ≠ iter k 10643489 ∧
    iter k 4734226 ≠ iter k 42608033 ∧
    iter k 18913042 ≠ iter k 170217377 ∧
    iter k 37879570 ≠ iter k 340916129 ∧
    iter k 2424860434 ≠ iter k 21823743905 ∧
    iter k 4843138834 ≠ iter k 43588249505 ∧
    iter k 77589671698 ≠ iter k 698307045281 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ513
