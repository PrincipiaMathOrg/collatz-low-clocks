set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2542.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2542, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2542 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2542.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2542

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










/-- Cell 0 at j = 2542: u = 0 + 2542*2 = 5084, B = 2928466, arrivals 85/204. -/
theorem cell0_arrivals :
    iter 85 2928466 = 1 ∧ iter 204 26356193 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2928466 ↔ P 26356193 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2928466 ≠ iter k 26356193 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2542: u = 1 + 2542*4 = 10169, B = 5857426, arrivals 86/48. -/
theorem cell1_arrivals :
    iter 86 5857426 = 1 ∧ iter 48 52716833 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5857426 ↔ P 52716833 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 85, value 2. -/
theorem cell1_meet : iter 85 5857426 = iter 85 52716833 := by
  decide +kernel
/-- Cell 2 at j = 2542: u = 7 + 2542*8 = 20343, B = 11717650, arrivals 141/160. -/
theorem cell2_arrivals :
    iter 141 11717650 = 1 ∧ iter 160 105458849 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11717650 ↔ P 105458849 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11717650 ≠ iter k 105458849 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2542: u = 11 + 2542*16 = 40683, B = 23433490, arrivals 134/115. -/
theorem cell3_arrivals :
    iter 134 23433490 = 1 ∧ iter 115 210901409 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23433490 ↔ P 210901409 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 23433490 ≠ iter k 210901409 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2542: u = 19 + 2542*32 = 81363, B = 46865170, arrivals 116/162. -/
theorem cell4_arrivals :
    iter 116 46865170 = 1 ∧ iter 162 421786529 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46865170 ↔ P 421786529 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 161, value 2. -/
theorem cell4_meet : iter 161 46865170 = iter 161 421786529 := by
  decide +kernel
/-- Cell 5 at j = 2542: u = 3 + 2542*64 = 162691, B = 93710098, arrivals 152/152. -/
theorem cell5_arrivals :
    iter 152 93710098 = 1 ∧ iter 152 843390881 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93710098 ↔ P 843390881 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 31, value 16905935. -/
theorem cell5_meet : iter 31 93710098 = iter 31 843390881 := by
  decide +kernel
/-- Cell 6 at j = 2542: u = 99 + 2542*128 = 325475, B = 187473682, arrivals 107/107. -/
theorem cell6_arrivals :
    iter 107 187473682 = 1 ∧ iter 107 1687263137 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 187473682 ↔ P 1687263137 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 40, value 1783559. -/
theorem cell6_meet : iter 40 187473682 = iter 40 1687263137 := by
  decide +kernel
/-- Cell 7 at j = 2542: u = 35 + 2542*256 = 650787, B = 374853394, arrivals 146/146. -/
theorem cell7_arrivals :
    iter 146 374853394 = 1 ∧ iter 146 3373680545 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 374853394 ↔ P 3373680545 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 33, value 626168. -/
theorem cell7_meet : iter 33 374853394 = iter 33 3373680545 := by
  decide +kernel
/-- Cell 8 at j = 2542: u = 419 + 2542*512 = 1301923, B = 749907730, arrivals 136/136. -/
theorem cell8_arrivals :
    iter 136 749907730 = 1 ∧ iter 136 6749169569 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 749907730 ↔ P 6749169569 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 84459881. -/
theorem cell8_meet : iter 19 749907730 = iter 19 6749169569 := by
  decide +kernel
/-- Cell 9 at j = 2542: u = 675 + 2542*1024 = 2603683, B = 1499721490, arrivals 94/140. -/
theorem cell9_arrivals :
    iter 94 1499721490 = 1 ∧ iter 140 13497493409 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1499721490 ↔ P 13497493409 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 139, value 2. -/
theorem cell9_meet : iter 139 1499721490 = iter 139 13497493409 := by
  decide +kernel
/-- Cell 10 at j = 2542: u = 163 + 2542*2048 = 5206179, B = 2998759186, arrivals 95/157. -/
theorem cell10_arrivals :
    iter 95 2998759186 = 1 ∧ iter 157 26988832673 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2998759186 ↔ P 26988832673 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 156, value 2. -/
theorem cell10_meet : iter 156 2998759186 = iter 156 26988832673 := by
  decide +kernel
/-- Cell 11 at j = 2542: u = 1187 + 2542*4096 = 10413219, B = 5998014226, arrivals 96/150. -/
theorem cell11_arrivals :
    iter 96 5998014226 = 1 ∧ iter 150 53982128033 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5998014226 ↔ P 53982128033 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 149, value 2. -/
theorem cell11_meet : iter 149 5998014226 = iter 149 53982128033 := by
  decide +kernel
/-- Cell 12 at j = 2542: u = 7331 + 2542*8192 = 20831395, B = 11998883602, arrivals 151/281. -/
theorem cell12_arrivals :
    iter 151 11998883602 = 1 ∧ iter 281 107989952417 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11998883602 ↔ P 107989952417 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 280, value 2. -/
theorem cell12_meet : iter 280 11998883602 = iter 280 107989952417 := by
  decide +kernel
/-- Cell 13 at j = 2542: u = 3235 + 2542*16384 = 41651363, B = 23991185170, arrivals 217/128. -/
theorem cell13_arrivals :
    iter 217 23991185170 = 1 ∧ iter 128 215920666529 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23991185170 ↔ P 215920666529 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 23991185170 ≠ iter k 215920666529 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2542: u = 11427 + 2542*32768 = 83307683, B = 47985225490, arrivals 115/153. -/
theorem cell14_arrivals :
    iter 115 47985225490 = 1 ∧ iter 153 431867029409 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47985225490 ↔ P 431867029409 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 152, value 2. -/
theorem cell14_meet : iter 152 47985225490 = iter 152 431867029409 := by
  decide +kernel
/-- Cell 16 at j = 2542: u = 27811 + 2542*131072 = 333212835, B = 191930593042, arrivals 220/117. -/
theorem cell16_arrivals :
    iter 220 191930593042 = 1 ∧ iter 117 1727375337377 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 191930593042 ↔ P 1727375337377 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 191930593042 ≠ iter k 1727375337377 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2542: u = 224419 + 2542*262144 = 666594467, B = 383958413074, arrivals 148/278. -/
theorem cell17_arrivals :
    iter 148 383958413074 = 1 ∧ iter 278 3455625717665 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 383958413074 ↔ P 3455625717665 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 277, value 2. -/
theorem cell17_meet : iter 277 383958413074 = iter 277 3455625717665 := by
  decide +kernel
/-- Cell 18 at j = 2542: u = 93347 + 2542*524288 = 1332833443, B = 767712063250, arrivals 222/176. -/
theorem cell18_arrivals :
    iter 222 767712063250 = 1 ∧ iter 176 6909408569249 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 767712063250 ↔ P 6909408569249 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 221, value 2. -/
theorem cell18_meet : iter 221 767712063250 = iter 221 6909408569249 := by
  decide +kernel
/-- Cell 28 at j = 2542: u = 409824419 + 2542*452984832 = 1151897267363, B = 663492826001170, arrivals 254/254. -/
theorem cell28_arrivals :
    iter 254 663492826001170 = 1 ∧ iter 254 5971435434010529 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 663492826001170 ↔ P 5971435434010529 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 45, value 197257159802. -/
theorem cell28_meet : iter 45 663492826001170 = iter 45 5971435434010529 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2542: [0, 2, 3, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2928466 ≠ iter k 26356193 ∧
    iter k 11717650 ≠ iter k 105458849 ∧
    iter k 23433490 ≠ iter k 210901409 ∧
    iter k 23991185170 ≠ iter k 215920666529 ∧
    iter k 191930593042 ≠ iter k 1727375337377 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2542
