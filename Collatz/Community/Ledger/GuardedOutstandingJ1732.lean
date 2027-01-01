set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1732.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1732, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1732 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1732.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1732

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










/-- Cell 0 at j = 1732: u = 0 + 1732*2 = 3464, B = 1995346, arrivals 78/159. -/
theorem cell0_arrivals :
    iter 78 1995346 = 1 ∧ iter 159 17958113 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1995346 ↔ P 17958113 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1995346 ≠ iter k 17958113 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1732: u = 1 + 1732*4 = 6929, B = 3991186, arrivals 65/141. -/
theorem cell1_arrivals :
    iter 65 3991186 = 1 ∧ iter 141 35920673 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3991186 ↔ P 35920673 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 140, value 2. -/
theorem cell1_meet : iter 140 3991186 = iter 140 35920673 := by
  decide +kernel
/-- Cell 2 at j = 1732: u = 7 + 1732*8 = 13863, B = 7985170, arrivals 112/150. -/
theorem cell2_arrivals :
    iter 112 7985170 = 1 ∧ iter 150 71866529 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7985170 ↔ P 71866529 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 149, value 2. -/
theorem cell2_meet : iter 149 7985170 = iter 149 71866529 := by
  decide +kernel
/-- Cell 3 at j = 1732: u = 11 + 1732*16 = 27723, B = 15968530, arrivals 151/97. -/
theorem cell3_arrivals :
    iter 151 15968530 = 1 ∧ iter 97 143716769 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15968530 ↔ P 143716769 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 150, value 2. -/
theorem cell3_meet : iter 150 15968530 = iter 150 143716769 := by
  decide +kernel
/-- Cell 4 at j = 1732: u = 19 + 1732*32 = 55443, B = 31935250, arrivals 82/182. -/
theorem cell4_arrivals :
    iter 82 31935250 = 1 ∧ iter 182 287417249 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31935250 ↔ P 287417249 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 181, value 2. -/
theorem cell4_meet : iter 181 31935250 = iter 181 287417249 := by
  decide +kernel
/-- Cell 5 at j = 1732: u = 3 + 1732*64 = 110851, B = 63850258, arrivals 107/83. -/
theorem cell5_arrivals :
    iter 107 63850258 = 1 ∧ iter 83 574652321 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63850258 ↔ P 574652321 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 106, value 2. -/
theorem cell5_meet : iter 106 63850258 = iter 106 574652321 := by
  decide +kernel
/-- Cell 6 at j = 1732: u = 99 + 1732*128 = 221795, B = 127754002, arrivals 100/100. -/
theorem cell6_arrivals :
    iter 100 127754002 = 1 ∧ iter 100 1149786017 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127754002 ↔ P 1149786017 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 25, value 2023391. -/
theorem cell6_meet : iter 25 127754002 = iter 25 1149786017 := by
  decide +kernel
/-- Cell 7 at j = 1732: u = 35 + 1732*256 = 443427, B = 255414034, arrivals 63/63. -/
theorem cell7_arrivals :
    iter 63 255414034 = 1 ∧ iter 63 2298726305 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 255414034 ↔ P 2298726305 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 25570244. -/
theorem cell7_meet : iter 16 255414034 = iter 16 2298726305 := by
  decide +kernel
/-- Cell 8 at j = 1732: u = 419 + 1732*512 = 887203, B = 511029010, arrivals 102/86. -/
theorem cell8_arrivals :
    iter 102 511029010 = 1 ∧ iter 86 4599261089 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 511029010 ↔ P 4599261089 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 101, value 2. -/
theorem cell8_meet : iter 101 511029010 = iter 101 4599261089 := by
  decide +kernel
/-- Cell 9 at j = 1732: u = 675 + 1732*1024 = 1774243, B = 1021964050, arrivals 187/260. -/
theorem cell9_arrivals :
    iter 187 1021964050 = 1 ∧ iter 260 9197676449 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1021964050 ↔ P 9197676449 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1021964050 ≠ iter k 9197676449 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1732: u = 163 + 1732*2048 = 3547299, B = 2043244306, arrivals 177/196. -/
theorem cell10_arrivals :
    iter 177 2043244306 = 1 ∧ iter 196 18389198753 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2043244306 ↔ P 18389198753 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2043244306 ≠ iter k 18389198753 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1732: u = 1187 + 1732*4096 = 7095459, B = 4086984466, arrivals 132/124. -/
theorem cell11_arrivals :
    iter 132 4086984466 = 1 ∧ iter 124 36782860193 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4086984466 ↔ P 36782860193 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 131, value 2. -/
theorem cell11_meet : iter 131 4086984466 = iter 131 36782860193 := by
  decide +kernel
/-- Cell 12 at j = 1732: u = 7331 + 1732*8192 = 14195875, B = 8176824082, arrivals 122/263. -/
theorem cell12_arrivals :
    iter 122 8176824082 = 1 ∧ iter 263 73591416737 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8176824082 ↔ P 73591416737 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8176824082 ≠ iter k 73591416737 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1732: u = 3235 + 1732*16384 = 28380323, B = 16347066130, arrivals 107/107. -/
theorem cell13_arrivals :
    iter 107 16347066130 = 1 ∧ iter 107 147123595169 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16347066130 ↔ P 147123595169 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 44, value 87480020. -/
theorem cell13_meet : iter 44 16347066130 = iter 44 147123595169 := by
  decide +kernel
/-- Cell 14 at j = 1732: u = 11427 + 1732*32768 = 56765603, B = 32696987410, arrivals 92/219. -/
theorem cell14_arrivals :
    iter 92 32696987410 = 1 ∧ iter 219 294272886689 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32696987410 ↔ P 294272886689 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 32696987410 ≠ iter k 294272886689 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1732: u = 27811 + 1732*131072 = 227044515, B = 130777640722, arrivals 213/175. -/
theorem cell16_arrivals :
    iter 213 130777640722 = 1 ∧ iter 175 1176998766497 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130777640722 ↔ P 1176998766497 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 212, value 2. -/
theorem cell16_meet : iter 212 130777640722 = iter 212 1176998766497 := by
  decide +kernel
/-- Cell 17 at j = 1732: u = 224419 + 1732*262144 = 454257827, B = 261652508434, arrivals 111/195. -/
theorem cell17_arrivals :
    iter 111 261652508434 = 1 ∧ iter 195 2354872575905 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 261652508434 ↔ P 2354872575905 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 194, value 2. -/
theorem cell17_meet : iter 194 261652508434 = iter 194 2354872575905 := by
  decide +kernel
/-- Cell 18 at j = 1732: u = 93347 + 1732*524288 = 908160163, B = 523100253970, arrivals 180/215. -/
theorem cell18_arrivals :
    iter 180 523100253970 = 1 ∧ iter 215 4707902285729 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 523100253970 ↔ P 4707902285729 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 523100253970 ≠ iter k 4707902285729 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1732: u = 409824419 + 1732*452984832 = 784979553443, B = 452148222783250, arrivals 201/285. -/
theorem cell28_arrivals :
    iter 201 452148222783250 = 1 ∧ iter 285 4069334005049249 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 452148222783250 ↔ P 4069334005049249 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 284, value 2. -/
theorem cell28_meet : iter 284 452148222783250 = iter 284 4069334005049249 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1732: [0, 9, 10, 12, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1995346 ≠ iter k 17958113 ∧
    iter k 1021964050 ≠ iter k 9197676449 ∧
    iter k 2043244306 ≠ iter k 18389198753 ∧
    iter k 8176824082 ≠ iter k 73591416737 ∧
    iter k 32696987410 ≠ iter k 294272886689 ∧
    iter k 523100253970 ≠ iter k 4707902285729 :=
  ⟨cell0_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1732
