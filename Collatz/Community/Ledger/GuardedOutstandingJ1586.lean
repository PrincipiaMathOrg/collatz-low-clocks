set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1586.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1586, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1586 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1586.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1586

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










/-- Cell 0 at j = 1586: u = 0 + 1586*2 = 3172, B = 1827154, arrivals 78/94. -/
theorem cell0_arrivals :
    iter 78 1827154 = 1 ∧ iter 94 16444385 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1827154 ↔ P 16444385 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 93, value 2. -/
theorem cell0_meet : iter 93 1827154 = iter 93 16444385 := by
  decide +kernel
/-- Cell 1 at j = 1586: u = 1 + 1586*4 = 6345, B = 3654802, arrivals 171/171. -/
theorem cell1_arrivals :
    iter 171 3654802 = 1 ∧ iter 171 32893217 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3654802 ↔ P 32893217 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 21, value 102908. -/
theorem cell1_meet : iter 21 3654802 = iter 21 32893217 := by
  decide +kernel
/-- Cell 2 at j = 1586: u = 7 + 1586*8 = 12695, B = 7312402, arrivals 161/99. -/
theorem cell2_arrivals :
    iter 161 7312402 = 1 ∧ iter 99 65811617 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7312402 ↔ P 65811617 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 160, value 2. -/
theorem cell2_meet : iter 160 7312402 = iter 160 65811617 := by
  decide +kernel
/-- Cell 3 at j = 1586: u = 11 + 1586*16 = 25387, B = 14622994, arrivals 257/100. -/
theorem cell3_arrivals :
    iter 257 14622994 = 1 ∧ iter 100 131606945 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14622994 ↔ P 131606945 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 14622994 ≠ iter k 131606945 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1586: u = 19 + 1586*32 = 50771, B = 29244178, arrivals 71/201. -/
theorem cell4_arrivals :
    iter 71 29244178 = 1 ∧ iter 201 263197601 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29244178 ↔ P 263197601 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 200, value 2. -/
theorem cell4_meet : iter 200 29244178 = iter 200 263197601 := by
  decide +kernel
/-- Cell 5 at j = 1586: u = 3 + 1586*64 = 101507, B = 58468114, arrivals 99/99. -/
theorem cell5_arrivals :
    iter 99 58468114 = 1 ∧ iter 99 526213025 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58468114 ↔ P 526213025 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 30, value 781337. -/
theorem cell5_meet : iter 30 58468114 = iter 30 526213025 := by
  decide +kernel
/-- Cell 6 at j = 1586: u = 99 + 1586*128 = 203107, B = 116989714, arrivals 103/176. -/
theorem cell6_arrivals :
    iter 103 116989714 = 1 ∧ iter 176 1052907425 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116989714 ↔ P 1052907425 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 116989714 ≠ iter k 1052907425 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1586: u = 35 + 1586*256 = 406051, B = 233885458, arrivals 134/139. -/
theorem cell7_arrivals :
    iter 134 233885458 = 1 ∧ iter 139 2104969121 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 233885458 ↔ P 2104969121 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 233885458 ≠ iter k 2104969121 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1586: u = 419 + 1586*512 = 812451, B = 467971858, arrivals 235/235. -/
theorem cell8_arrivals :
    iter 235 467971858 = 1 ∧ iter 235 4211746721 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 467971858 ↔ P 4211746721 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 79059422. -/
theorem cell8_meet : iter 20 467971858 = iter 20 4211746721 := by
  decide +kernel
/-- Cell 9 at j = 1586: u = 675 + 1586*1024 = 1624739, B = 935849746, arrivals 152/152. -/
theorem cell9_arrivals :
    iter 152 935849746 = 1 ∧ iter 152 8422647713 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 935849746 ↔ P 8422647713 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 77, value 2032877. -/
theorem cell9_meet : iter 77 935849746 = iter 77 8422647713 := by
  decide +kernel
/-- Cell 10 at j = 1586: u = 163 + 1586*2048 = 3248291, B = 1871015698, arrivals 180/88. -/
theorem cell10_arrivals :
    iter 180 1871015698 = 1 ∧ iter 88 16839141281 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1871015698 ↔ P 16839141281 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 179, value 2. -/
theorem cell10_meet : iter 179 1871015698 = iter 179 16839141281 := by
  decide +kernel
/-- Cell 11 at j = 1586: u = 1187 + 1586*4096 = 6497443, B = 3742527250, arrivals 254/246. -/
theorem cell11_arrivals :
    iter 254 3742527250 = 1 ∧ iter 246 33682745249 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3742527250 ↔ P 33682745249 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 253, value 2. -/
theorem cell11_meet : iter 253 3742527250 = iter 253 33682745249 := by
  decide +kernel
/-- Cell 12 at j = 1586: u = 7331 + 1586*8192 = 12999843, B = 7487909650, arrivals 163/171. -/
theorem cell12_arrivals :
    iter 163 7487909650 = 1 ∧ iter 171 67391186849 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7487909650 ↔ P 67391186849 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 170, value 2. -/
theorem cell12_meet : iter 170 7487909650 = iter 170 67391186849 := by
  decide +kernel
/-- Cell 13 at j = 1586: u = 3235 + 1586*16384 = 25988259, B = 14969237266, arrivals 140/91. -/
theorem cell13_arrivals :
    iter 140 14969237266 = 1 ∧ iter 91 134723135393 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14969237266 ↔ P 134723135393 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 14969237266 ≠ iter k 134723135393 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1586: u = 11427 + 1586*32768 = 51981475, B = 29941329682, arrivals 127/184. -/
theorem cell14_arrivals :
    iter 127 29941329682 = 1 ∧ iter 184 269471967137 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29941329682 ↔ P 269471967137 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 29941329682 ≠ iter k 269471967137 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1586: u = 27811 + 1586*131072 = 207908003, B = 119755009810, arrivals 113/251. -/
theorem cell16_arrivals :
    iter 113 119755009810 = 1 ∧ iter 251 1077795088289 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119755009810 ↔ P 1077795088289 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 250, value 2. -/
theorem cell16_meet : iter 250 119755009810 = iter 250 1077795088289 := by
  decide +kernel
/-- Cell 17 at j = 1586: u = 224419 + 1586*262144 = 415984803, B = 239607246610, arrivals 95/168. -/
theorem cell17_arrivals :
    iter 95 239607246610 = 1 ∧ iter 168 2156465219489 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 239607246610 ↔ P 2156465219489 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 239607246610 ≠ iter k 2156465219489 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1586: u = 93347 + 1586*524288 = 831614115, B = 479009730322, arrivals 245/245. -/
theorem cell18_arrivals :
    iter 245 479009730322 = 1 ∧ iter 245 4311087572897 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 479009730322 ↔ P 4311087572897 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 53, value 45059456. -/
theorem cell18_meet : iter 53 479009730322 = iter 53 4311087572897 := by
  decide +kernel
/-- Cell 28 at j = 1586: u = 409824419 + 1586*452984832 = 718843767971, B = 414054010351378, arrivals 204/277. -/
theorem cell28_arrivals :
    iter 204 414054010351378 = 1 ∧ iter 277 3726486093162401 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 414054010351378 ↔ P 3726486093162401 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 414054010351378 ≠ iter k 3726486093162401 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 1586: [3, 6, 7, 13, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 14622994 ≠ iter k 131606945 ∧
    iter k 116989714 ≠ iter k 1052907425 ∧
    iter k 233885458 ≠ iter k 2104969121 ∧
    iter k 14969237266 ≠ iter k 134723135393 ∧
    iter k 29941329682 ≠ iter k 269471967137 ∧
    iter k 239607246610 ≠ iter k 2156465219489 ∧
    iter k 414054010351378 ≠ iter k 3726486093162401 :=
  ⟨cell3_never_meet k, cell6_never_meet k, cell7_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1586
