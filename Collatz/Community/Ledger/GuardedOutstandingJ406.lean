set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 406.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 406, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 406 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 406.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ406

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










/-- Cell 0 at j = 406: u = 0 + 406*2 = 812, B = 467794, arrivals 130/87. -/
theorem cell0_arrivals :
    iter 130 467794 = 1 ∧ iter 87 4210145 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 467794 ↔ P 4210145 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 467794 ≠ iter k 4210145 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 406: u = 1 + 406*4 = 1625, B = 936082, arrivals 104/112. -/
theorem cell1_arrivals :
    iter 104 936082 = 1 ∧ iter 112 8424737 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 936082 ↔ P 8424737 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 111, value 2. -/
theorem cell1_meet : iter 111 936082 = iter 111 8424737 := by
  decide +kernel
/-- Cell 2 at j = 406: u = 7 + 406*8 = 3255, B = 1874962, arrivals 86/140. -/
theorem cell2_arrivals :
    iter 86 1874962 = 1 ∧ iter 140 16874657 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1874962 ↔ P 16874657 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 139, value 2. -/
theorem cell2_meet : iter 139 1874962 = iter 139 16874657 := by
  decide +kernel
/-- Cell 3 at j = 406: u = 11 + 406*16 = 6507, B = 3748114, arrivals 76/122. -/
theorem cell3_arrivals :
    iter 76 3748114 = 1 ∧ iter 122 33733025 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3748114 ↔ P 33733025 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 121, value 2. -/
theorem cell3_meet : iter 121 3748114 = iter 121 33733025 := by
  decide +kernel
/-- Cell 4 at j = 406: u = 19 + 406*32 = 13011, B = 7494418, arrivals 107/134. -/
theorem cell4_arrivals :
    iter 107 7494418 = 1 ∧ iter 134 67449761 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7494418 ↔ P 67449761 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 7494418 ≠ iter k 67449761 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 406: u = 3 + 406*64 = 25987, B = 14968594, arrivals 92/92. -/
theorem cell5_arrivals :
    iter 92 14968594 = 1 ∧ iter 92 134717345 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14968594 ↔ P 134717345 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 46, value 20027. -/
theorem cell5_meet : iter 46 14968594 = iter 46 134717345 := by
  decide +kernel
/-- Cell 6 at j = 406: u = 99 + 406*128 = 52067, B = 29990674, arrivals 82/82. -/
theorem cell6_arrivals :
    iter 82 29990674 = 1 ∧ iter 82 269916065 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29990674 ↔ P 269916065 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 34, value 676316. -/
theorem cell6_meet : iter 34 29990674 = iter 34 269916065 := by
  decide +kernel
/-- Cell 7 at j = 406: u = 35 + 406*256 = 103971, B = 59887378, arrivals 110/110. -/
theorem cell7_arrivals :
    iter 110 59887378 = 1 ∧ iter 110 538986401 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59887378 ↔ P 538986401 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 37, value 168815. -/
theorem cell7_meet : iter 37 59887378 = iter 37 538986401 := by
  decide +kernel
/-- Cell 8 at j = 406: u = 419 + 406*512 = 208291, B = 119975698, arrivals 184/184. -/
theorem cell8_arrivals :
    iter 184 119975698 = 1 ∧ iter 184 1079781281 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119975698 ↔ P 1079781281 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 31, value 2404937. -/
theorem cell8_meet : iter 31 119975698 = iter 31 1079781281 := by
  decide +kernel
/-- Cell 9 at j = 406: u = 675 + 406*1024 = 416419, B = 239857426, arrivals 150/150. -/
theorem cell9_arrivals :
    iter 150 239857426 = 1 ∧ iter 150 2158716833 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 239857426 ↔ P 2158716833 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 30, value 9615977. -/
theorem cell9_meet : iter 30 239857426 = iter 30 2158716833 := by
  decide +kernel
/-- Cell 10 at j = 406: u = 163 + 406*2048 = 831651, B = 479031058, arrivals 113/148. -/
theorem cell10_arrivals :
    iter 113 479031058 = 1 ∧ iter 148 4311279521 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 479031058 ↔ P 4311279521 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 479031058 ≠ iter k 4311279521 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 406: u = 1187 + 406*4096 = 1664163, B = 958557970, arrivals 130/130. -/
theorem cell11_arrivals :
    iter 130 958557970 = 1 ∧ iter 130 8627021729 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 958557970 ↔ P 8627021729 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 29, value 8539769. -/
theorem cell11_meet : iter 29 958557970 = iter 29 8627021729 := by
  decide +kernel
/-- Cell 12 at j = 406: u = 7331 + 406*8192 = 3333283, B = 1919971090, arrivals 115/188. -/
theorem cell12_arrivals :
    iter 115 1919971090 = 1 ∧ iter 188 17279739809 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1919971090 ↔ P 17279739809 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1919971090 ≠ iter k 17279739809 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 406: u = 3235 + 406*16384 = 6655139, B = 3833360146, arrivals 116/116. -/
theorem cell13_arrivals :
    iter 116 3833360146 = 1 ∧ iter 116 34500241313 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3833360146 ↔ P 34500241313 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 110, value 20. -/
theorem cell13_meet : iter 110 3833360146 = iter 110 34500241313 := by
  decide +kernel
/-- Cell 14 at j = 406: u = 11427 + 406*32768 = 13315235, B = 7669575442, arrivals 117/152. -/
theorem cell14_arrivals :
    iter 117 7669575442 = 1 ∧ iter 152 69026178977 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7669575442 ↔ P 69026178977 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 7669575442 ≠ iter k 69026178977 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 406: u = 27811 + 406*131072 = 53243043, B = 30667992850, arrivals 119/135. -/
theorem cell16_arrivals :
    iter 119 30667992850 = 1 ∧ iter 135 276011935649 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30667992850 ↔ P 276011935649 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 134, value 2. -/
theorem cell16_meet : iter 134 30667992850 = iter 134 276011935649 := by
  decide +kernel
/-- Cell 17 at j = 406: u = 224419 + 406*262144 = 106654883, B = 61433212690, arrivals 231/136. -/
theorem cell17_arrivals :
    iter 231 61433212690 = 1 ∧ iter 136 552898914209 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61433212690 ↔ P 552898914209 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 61433212690 ≠ iter k 552898914209 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 406: u = 93347 + 406*524288 = 212954275, B = 122661662482, arrivals 189/156. -/
theorem cell18_arrivals :
    iter 189 122661662482 = 1 ∧ iter 156 1103954962337 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122661662482 ↔ P 1103954962337 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 122661662482 ≠ iter k 1103954962337 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 406: u = 409824419 + 406*452984832 = 184321666211, B = 106169279737618, arrivals 218/237. -/
theorem cell28_arrivals :
    iter 218 106169279737618 = 1 ∧ iter 237 955523517638561 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106169279737618 ↔ P 955523517638561 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 106169279737618 ≠ iter k 955523517638561 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 406: [0, 4, 10, 12, 14, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 467794 ≠ iter k 4210145 ∧
    iter k 7494418 ≠ iter k 67449761 ∧
    iter k 479031058 ≠ iter k 4311279521 ∧
    iter k 1919971090 ≠ iter k 17279739809 ∧
    iter k 7669575442 ≠ iter k 69026178977 ∧
    iter k 61433212690 ≠ iter k 552898914209 ∧
    iter k 122661662482 ≠ iter k 1103954962337 ∧
    iter k 106169279737618 ≠ iter k 955523517638561 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ406
