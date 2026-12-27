set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 772.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 772, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 772 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 772.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ772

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










/-- Cell 0 at j = 772: u = 0 + 772*2 = 1544, B = 889426, arrivals 196/69. -/
theorem cell0_arrivals :
    iter 196 889426 = 1 ∧ iter 69 8004833 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 889426 ↔ P 8004833 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 889426 ≠ iter k 8004833 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 772: u = 1 + 772*4 = 3089, B = 1779346, arrivals 170/105. -/
theorem cell1_arrivals :
    iter 170 1779346 = 1 ∧ iter 105 16014113 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1779346 ↔ P 16014113 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1779346 ≠ iter k 16014113 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 772: u = 7 + 772*8 = 6183, B = 3561490, arrivals 171/98. -/
theorem cell2_arrivals :
    iter 171 3561490 = 1 ∧ iter 98 32053409 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3561490 ↔ P 32053409 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3561490 ≠ iter k 32053409 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 772: u = 11 + 772*16 = 12363, B = 7121170, arrivals 134/134. -/
theorem cell3_arrivals :
    iter 134 7121170 = 1 ∧ iter 134 64090529 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7121170 ↔ P 64090529 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 83, value 6527. -/
theorem cell3_meet : iter 83 7121170 = iter 83 64090529 := by
  decide +kernel
/-- Cell 4 at j = 772: u = 19 + 772*32 = 24723, B = 14240530, arrivals 116/70. -/
theorem cell4_arrivals :
    iter 116 14240530 = 1 ∧ iter 70 128164769 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14240530 ↔ P 128164769 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 115, value 2. -/
theorem cell4_meet : iter 115 14240530 = iter 115 128164769 := by
  decide +kernel
/-- Cell 5 at j = 772: u = 3 + 772*64 = 49411, B = 28460818, arrivals 74/139. -/
theorem cell5_arrivals :
    iter 74 28460818 = 1 ∧ iter 139 256147361 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28460818 ↔ P 256147361 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 28460818 ≠ iter k 256147361 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 772: u = 99 + 772*128 = 98915, B = 56975122, arrivals 102/102. -/
theorem cell6_arrivals :
    iter 102 56975122 = 1 ∧ iter 102 512776097 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56975122 ↔ P 512776097 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 38, value 26768. -/
theorem cell6_meet : iter 38 56975122 = iter 38 512776097 := by
  decide +kernel
/-- Cell 7 at j = 772: u = 35 + 772*256 = 197667, B = 113856274, arrivals 76/76. -/
theorem cell7_arrivals :
    iter 76 113856274 = 1 ∧ iter 76 1024706465 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113856274 ↔ P 1024706465 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 11398484. -/
theorem cell7_meet : iter 16 113856274 = iter 16 1024706465 := by
  decide +kernel
/-- Cell 8 at j = 772: u = 419 + 772*512 = 395683, B = 227913490, arrivals 177/88. -/
theorem cell8_arrivals :
    iter 177 227913490 = 1 ∧ iter 88 2051221409 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 227913490 ↔ P 2051221409 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 227913490 ≠ iter k 2051221409 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 772: u = 675 + 772*1024 = 791203, B = 455733010, arrivals 178/178. -/
theorem cell9_arrivals :
    iter 178 455733010 = 1 ∧ iter 178 4101597089 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 455733010 ↔ P 4101597089 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 56, value 1302176. -/
theorem cell9_meet : iter 56 455733010 = iter 56 4101597089 := by
  decide +kernel
/-- Cell 10 at j = 772: u = 163 + 772*2048 = 1581219, B = 910782226, arrivals 206/144. -/
theorem cell10_arrivals :
    iter 206 910782226 = 1 ∧ iter 144 8197040033 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 910782226 ↔ P 8197040033 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 205, value 2. -/
theorem cell10_meet : iter 205 910782226 = iter 205 8197040033 := by
  decide +kernel
/-- Cell 11 at j = 772: u = 1187 + 772*4096 = 3163299, B = 1822060306, arrivals 107/107. -/
theorem cell11_arrivals :
    iter 107 1822060306 = 1 ∧ iter 107 16398542753 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1822060306 ↔ P 16398542753 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 27, value 64930754. -/
theorem cell11_meet : iter 27 1822060306 = iter 27 16398542753 := by
  decide +kernel
/-- Cell 12 at j = 772: u = 7331 + 772*8192 = 6331555, B = 3646975762, arrivals 124/181. -/
theorem cell12_arrivals :
    iter 124 3646975762 = 1 ∧ iter 181 32822781857 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3646975762 ↔ P 32822781857 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3646975762 ≠ iter k 32822781857 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 772: u = 3235 + 772*16384 = 12651683, B = 7287369490, arrivals 209/125. -/
theorem cell13_arrivals :
    iter 209 7287369490 = 1 ∧ iter 125 65586325409 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7287369490 ↔ P 65586325409 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 208, value 2. -/
theorem cell13_meet : iter 208 7287369490 = iter 208 65586325409 := by
  decide +kernel
/-- Cell 14 at j = 772: u = 11427 + 772*32768 = 25308323, B = 14577594130, arrivals 110/110. -/
theorem cell14_arrivals :
    iter 110 14577594130 = 1 ∧ iter 110 131198347169 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14577594130 ↔ P 131198347169 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 83, value 18326. -/
theorem cell14_meet : iter 83 14577594130 = iter 83 131198347169 := by
  decide +kernel
/-- Cell 16 at j = 772: u = 27811 + 772*131072 = 101215395, B = 58300067602, arrivals 131/131. -/
theorem cell16_arrivals :
    iter 131 58300067602 = 1 ∧ iter 131 524700608417 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58300067602 ↔ P 524700608417 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 52, value 296145011. -/
theorem cell16_meet : iter 52 58300067602 = iter 52 524700608417 := by
  decide +kernel
/-- Cell 17 at j = 772: u = 224419 + 772*262144 = 202599587, B = 116697362194, arrivals 151/148. -/
theorem cell17_arrivals :
    iter 151 116697362194 = 1 ∧ iter 148 1050276259745 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116697362194 ↔ P 1050276259745 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 116697362194 ≠ iter k 1050276259745 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 772: u = 93347 + 772*524288 = 404843683, B = 233189961490, arrivals 187/187. -/
theorem cell18_arrivals :
    iter 187 233189961490 = 1 ∧ iter 187 2098709653409 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 233189961490 ↔ P 2098709653409 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 37, value 73036523. -/
theorem cell18_meet : iter 37 233189961490 = iter 37 2098709653409 := by
  decide +kernel
/-- Cell 28 at j = 772: u = 409824419 + 772*452984832 = 350114114723, B = 201665730080530, arrivals 173/314. -/
theorem cell28_arrivals :
    iter 173 201665730080530 = 1 ∧ iter 314 1814991570724769 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 201665730080530 ↔ P 1814991570724769 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 201665730080530 ≠ iter k 1814991570724769 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 772: [0, 1, 2, 5, 8, 12, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 889426 ≠ iter k 8004833 ∧
    iter k 1779346 ≠ iter k 16014113 ∧
    iter k 3561490 ≠ iter k 32053409 ∧
    iter k 28460818 ≠ iter k 256147361 ∧
    iter k 227913490 ≠ iter k 2051221409 ∧
    iter k 3646975762 ≠ iter k 32822781857 ∧
    iter k 116697362194 ≠ iter k 1050276259745 ∧
    iter k 201665730080530 ≠ iter k 1814991570724769 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell8_never_meet k, cell12_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ772
