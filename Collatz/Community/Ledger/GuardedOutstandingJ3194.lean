set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3194.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3194, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3194 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3194.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3194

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










/-- Cell 0 at j = 3194: u = 0 + 3194*2 = 6388, B = 3679570, arrivals 79/79. -/
theorem cell0_arrivals :
    iter 79 3679570 = 1 ∧ iter 79 33116129 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3679570 ↔ P 33116129 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 48, value 33230. -/
theorem cell0_meet : iter 48 3679570 = iter 48 33116129 := by
  decide +kernel
/-- Cell 1 at j = 3194: u = 1 + 3194*4 = 12777, B = 7359634, arrivals 134/96. -/
theorem cell1_arrivals :
    iter 134 7359634 = 1 ∧ iter 96 66236705 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7359634 ↔ P 66236705 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 133, value 2. -/
theorem cell1_meet : iter 133 7359634 = iter 133 66236705 := by
  decide +kernel
/-- Cell 2 at j = 3194: u = 7 + 3194*8 = 25559, B = 14722066, arrivals 97/81. -/
theorem cell2_arrivals :
    iter 97 14722066 = 1 ∧ iter 81 132498593 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14722066 ↔ P 132498593 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 96, value 2. -/
theorem cell2_meet : iter 96 14722066 = iter 96 132498593 := by
  decide +kernel
/-- Cell 3 at j = 3194: u = 11 + 3194*16 = 51115, B = 29442322, arrivals 117/98. -/
theorem cell3_arrivals :
    iter 117 29442322 = 1 ∧ iter 98 264980897 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29442322 ↔ P 264980897 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 29442322 ≠ iter k 264980897 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3194: u = 19 + 3194*32 = 102227, B = 58882834, arrivals 137/118. -/
theorem cell4_arrivals :
    iter 137 58882834 = 1 ∧ iter 118 529945505 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58882834 ↔ P 529945505 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 58882834 ≠ iter k 529945505 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3194: u = 3 + 3194*64 = 204419, B = 117745426, arrivals 119/198. -/
theorem cell5_arrivals :
    iter 119 117745426 = 1 ∧ iter 198 1059708833 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117745426 ↔ P 1059708833 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 117745426 ≠ iter k 1059708833 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3194: u = 99 + 3194*128 = 408931, B = 235544338, arrivals 177/74. -/
theorem cell6_arrivals :
    iter 177 235544338 = 1 ∧ iter 74 2119899041 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 235544338 ↔ P 2119899041 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 235544338 ≠ iter k 2119899041 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3194: u = 35 + 3194*256 = 817699, B = 470994706, arrivals 140/224. -/
theorem cell7_arrivals :
    iter 140 470994706 = 1 ∧ iter 224 4238952353 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 470994706 ↔ P 4238952353 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 223, value 2. -/
theorem cell7_meet : iter 223 470994706 = iter 223 4238952353 := by
  decide +kernel
/-- Cell 8 at j = 3194: u = 419 + 3194*512 = 1635747, B = 942190354, arrivals 149/149. -/
theorem cell8_arrivals :
    iter 149 942190354 = 1 ∧ iter 149 8479713185 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 942190354 ↔ P 8479713185 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 358141844. -/
theorem cell8_meet : iter 22 942190354 = iter 22 8479713185 := by
  decide +kernel
/-- Cell 9 at j = 3194: u = 675 + 3194*1024 = 3271331, B = 1884286738, arrivals 161/180. -/
theorem cell9_arrivals :
    iter 161 1884286738 = 1 ∧ iter 180 16958580641 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1884286738 ↔ P 16958580641 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1884286738 ≠ iter k 16958580641 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3194: u = 163 + 3194*2048 = 6541475, B = 3767889682, arrivals 89/189. -/
theorem cell10_arrivals :
    iter 89 3767889682 = 1 ∧ iter 189 33911007137 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3767889682 ↔ P 33911007137 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 188, value 2. -/
theorem cell10_meet : iter 188 3767889682 = iter 188 33911007137 := by
  decide +kernel
/-- Cell 11 at j = 3194: u = 1187 + 3194*4096 = 13083811, B = 7536275218, arrivals 190/182. -/
theorem cell11_arrivals :
    iter 190 7536275218 = 1 ∧ iter 182 67826476961 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7536275218 ↔ P 67826476961 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 189, value 2. -/
theorem cell11_meet : iter 189 7536275218 = iter 189 67826476961 := by
  decide +kernel
/-- Cell 12 at j = 3194: u = 7331 + 3194*8192 = 26172579, B = 15075405586, arrivals 126/126. -/
theorem cell12_arrivals :
    iter 126 15075405586 = 1 ∧ iter 126 135678650273 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15075405586 ↔ P 135678650273 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 51, value 5672450. -/
theorem cell12_meet : iter 51 15075405586 = iter 51 135678650273 := by
  decide +kernel
/-- Cell 13 at j = 3194: u = 3235 + 3194*16384 = 52333731, B = 30144229138, arrivals 230/230. -/
theorem cell13_arrivals :
    iter 230 30144229138 = 1 ∧ iter 230 271298062241 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30144229138 ↔ P 271298062241 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 154, value 587. -/
theorem cell13_meet : iter 154 30144229138 = iter 154 271298062241 := by
  decide +kernel
/-- Cell 14 at j = 3194: u = 11427 + 3194*32768 = 104672419, B = 60291313426, arrivals 147/128. -/
theorem cell14_arrivals :
    iter 147 60291313426 = 1 ∧ iter 128 542621820833 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60291313426 ↔ P 542621820833 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 60291313426 ≠ iter k 542621820833 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3194: u = 27811 + 3194*131072 = 418671779, B = 241154944786, arrivals 84/195. -/
theorem cell16_arrivals :
    iter 84 241154944786 = 1 ∧ iter 195 2170394503073 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 241154944786 ↔ P 2170394503073 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 241154944786 ≠ iter k 2170394503073 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3194: u = 224419 + 3194*262144 = 837512355, B = 482407116562, arrivals 131/196. -/
theorem cell17_arrivals :
    iter 131 482407116562 = 1 ∧ iter 196 4341664049057 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 482407116562 ↔ P 4341664049057 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 482407116562 ≠ iter k 4341664049057 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3194: u = 93347 + 3194*524288 = 1674669219, B = 964609470226, arrivals 132/235. -/
theorem cell18_arrivals :
    iter 132 964609470226 = 1 ∧ iter 235 8681485232033 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 964609470226 ↔ P 8681485232033 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 964609470226 ≠ iter k 8681485232033 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3194: u = 409824419 + 3194*452984832 = 1447243377827, B = 833612185628434, arrivals 164/305. -/
theorem cell28_arrivals :
    iter 164 833612185628434 = 1 ∧ iter 305 7502509670655905 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 833612185628434 ↔ P 7502509670655905 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 833612185628434 ≠ iter k 7502509670655905 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 3194: [3, 4, 5, 6, 9, 14, 16, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 29442322 ≠ iter k 264980897 ∧
    iter k 58882834 ≠ iter k 529945505 ∧
    iter k 117745426 ≠ iter k 1059708833 ∧
    iter k 235544338 ≠ iter k 2119899041 ∧
    iter k 1884286738 ≠ iter k 16958580641 ∧
    iter k 60291313426 ≠ iter k 542621820833 ∧
    iter k 241154944786 ≠ iter k 2170394503073 ∧
    iter k 482407116562 ≠ iter k 4341664049057 ∧
    iter k 964609470226 ≠ iter k 8681485232033 ∧
    iter k 833612185628434 ≠ iter k 7502509670655905 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3194
