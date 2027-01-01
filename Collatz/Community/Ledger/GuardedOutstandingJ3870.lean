set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3870.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3870, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3870 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3870.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3870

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










/-- Cell 0 at j = 3870: u = 0 + 3870*2 = 7740, B = 4458322, arrivals 146/184. -/
theorem cell0_arrivals :
    iter 146 4458322 = 1 ∧ iter 184 40124897 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4458322 ↔ P 40124897 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 183, value 2. -/
theorem cell0_meet : iter 183 4458322 = iter 183 40124897 := by
  decide +kernel
/-- Cell 1 at j = 3870: u = 1 + 3870*4 = 15481, B = 8917138, arrivals 185/109. -/
theorem cell1_arrivals :
    iter 185 8917138 = 1 ∧ iter 109 80254241 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8917138 ↔ P 80254241 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 184, value 2. -/
theorem cell1_meet : iter 184 8917138 = iter 184 80254241 := by
  decide +kernel
/-- Cell 2 at j = 3870: u = 7 + 3870*8 = 30967, B = 17837074, arrivals 110/129. -/
theorem cell2_arrivals :
    iter 110 17837074 = 1 ∧ iter 129 160533665 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17837074 ↔ P 160533665 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17837074 ≠ iter k 160533665 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3870: u = 11 + 3870*16 = 61931, B = 35672338, arrivals 141/187. -/
theorem cell3_arrivals :
    iter 141 35672338 = 1 ∧ iter 187 321051041 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35672338 ↔ P 321051041 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 186, value 2. -/
theorem cell3_meet : iter 186 35672338 = iter 186 321051041 := by
  decide +kernel
/-- Cell 4 at j = 3870: u = 19 + 3870*32 = 123859, B = 71342866, arrivals 142/215. -/
theorem cell4_arrivals :
    iter 142 71342866 = 1 ∧ iter 215 642085793 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71342866 ↔ P 642085793 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 71342866 ≠ iter k 642085793 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3870: u = 3 + 3870*64 = 247683, B = 142665490, arrivals 132/189. -/
theorem cell5_arrivals :
    iter 132 142665490 = 1 ∧ iter 189 1283989409 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142665490 ↔ P 1283989409 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 142665490 ≠ iter k 1283989409 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3870: u = 99 + 3870*128 = 495459, B = 285384466, arrivals 144/144. -/
theorem cell6_arrivals :
    iter 144 285384466 = 1 ∧ iter 144 2568460193 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 285384466 ↔ P 2568460193 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 31, value 17161760. -/
theorem cell6_meet : iter 31 285384466 = iter 31 2568460193 := by
  decide +kernel
/-- Cell 7 at j = 3870: u = 35 + 3870*256 = 990755, B = 570674962, arrivals 191/69. -/
theorem cell7_arrivals :
    iter 191 570674962 = 1 ∧ iter 69 5136074657 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 570674962 ↔ P 5136074657 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 190, value 2. -/
theorem cell7_meet : iter 190 570674962 = iter 190 5136074657 := by
  decide +kernel
/-- Cell 8 at j = 3870: u = 419 + 3870*512 = 1981859, B = 1141550866, arrivals 116/116. -/
theorem cell8_arrivals :
    iter 116 1141550866 = 1 ∧ iter 116 10273957793 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1141550866 ↔ P 10273957793 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 128569484. -/
theorem cell8_meet : iter 19 1141550866 = iter 19 10273957793 := by
  decide +kernel
/-- Cell 9 at j = 3870: u = 675 + 3870*1024 = 3963555, B = 2283007762, arrivals 193/174. -/
theorem cell9_arrivals :
    iter 193 2283007762 = 1 ∧ iter 174 20547069857 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2283007762 ↔ P 20547069857 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2283007762 ≠ iter k 20547069857 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3870: u = 163 + 3870*2048 = 7925923, B = 4565331730, arrivals 91/156. -/
theorem cell10_arrivals :
    iter 91 4565331730 = 1 ∧ iter 156 41087985569 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4565331730 ↔ P 41087985569 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4565331730 ≠ iter k 41087985569 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3870: u = 1187 + 3870*4096 = 15852707, B = 9131159314, arrivals 195/138. -/
theorem cell11_arrivals :
    iter 195 9131159314 = 1 ∧ iter 138 82180433825 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9131159314 ↔ P 82180433825 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9131159314 ≠ iter k 82180433825 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3870: u = 7331 + 3870*8192 = 31710371, B = 18265173778, arrivals 196/139. -/
theorem cell12_arrivals :
    iter 196 18265173778 = 1 ∧ iter 139 164386564001 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18265173778 ↔ P 164386564001 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18265173778 ≠ iter k 164386564001 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3870: u = 3235 + 3870*16384 = 63409315, B = 36523765522, arrivals 108/197. -/
theorem cell13_arrivals :
    iter 108 36523765522 = 1 ∧ iter 197 328713889697 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36523765522 ↔ P 328713889697 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 36523765522 ≠ iter k 328713889697 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3870: u = 11427 + 3870*32768 = 126823587, B = 73050386194, arrivals 95/225. -/
theorem cell14_arrivals :
    iter 95 73050386194 = 1 ∧ iter 225 657453475745 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73050386194 ↔ P 657453475745 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 224, value 2. -/
theorem cell14_meet : iter 224 73050386194 = iter 224 657453475745 := by
  decide +kernel
/-- Cell 16 at j = 3870: u = 27811 + 3870*131072 = 507276451, B = 292191235858, arrivals 143/200. -/
theorem cell16_arrivals :
    iter 143 292191235858 = 1 ∧ iter 200 2629721122721 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 292191235858 ↔ P 2629721122721 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 292191235858 ≠ iter k 2629721122721 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3870: u = 224419 + 3870*262144 = 1014721699, B = 584479698706, arrivals 201/239. -/
theorem cell17_arrivals :
    iter 201 584479698706 = 1 ∧ iter 239 5260317288353 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 584479698706 ↔ P 5260317288353 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 238, value 2. -/
theorem cell17_meet : iter 238 584479698706 = iter 238 5260317288353 := by
  decide +kernel
/-- Cell 18 at j = 3870: u = 93347 + 3870*524288 = 2029087907, B = 1168754634514, arrivals 267/324. -/
theorem cell18_arrivals :
    iter 267 1168754634514 = 1 ∧ iter 324 10518791710625 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1168754634514 ↔ P 10518791710625 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1168754634514 ≠ iter k 10518791710625 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3870: u = 409824419 + 3870*452984832 = 1753461124259, B = 1009993607573266, arrivals 226/245. -/
theorem cell28_arrivals :
    iter 226 1009993607573266 = 1 ∧ iter 245 9089942468159393 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1009993607573266 ↔ P 9089942468159393 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1009993607573266 ≠ iter k 9089942468159393 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 3870: [2, 4, 5, 9, 10, 11, 12, 13, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 17837074 ≠ iter k 160533665 ∧
    iter k 71342866 ≠ iter k 642085793 ∧
    iter k 142665490 ≠ iter k 1283989409 ∧
    iter k 2283007762 ≠ iter k 20547069857 ∧
    iter k 4565331730 ≠ iter k 41087985569 ∧
    iter k 9131159314 ≠ iter k 82180433825 ∧
    iter k 18265173778 ≠ iter k 164386564001 ∧
    iter k 36523765522 ≠ iter k 328713889697 ∧
    iter k 292191235858 ≠ iter k 2629721122721 ∧
    iter k 1168754634514 ≠ iter k 10518791710625 ∧
    iter k 1009993607573266 ≠ iter k 9089942468159393 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3870
