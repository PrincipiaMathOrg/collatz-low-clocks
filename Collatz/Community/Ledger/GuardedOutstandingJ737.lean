set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 737.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 737, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 737 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 737.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ737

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










/-- Cell 0 at j = 737: u = 0 + 737*2 = 1474, B = 849106, arrivals 58/142. -/
theorem cell0_arrivals :
    iter 58 849106 = 1 ∧ iter 142 7641953 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 849106 ↔ P 7641953 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 141, value 2. -/
theorem cell0_meet : iter 141 849106 = iter 141 7641953 := by
  decide +kernel
/-- Cell 1 at j = 737: u = 1 + 737*4 = 2949, B = 1698706, arrivals 59/154. -/
theorem cell1_arrivals :
    iter 59 1698706 = 1 ∧ iter 154 15288353 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1698706 ↔ P 15288353 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1698706 ≠ iter k 15288353 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 737: u = 7 + 737*8 = 5903, B = 3400210, arrivals 63/125. -/
theorem cell2_arrivals :
    iter 63 3400210 = 1 ∧ iter 125 30601889 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3400210 ↔ P 30601889 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 124, value 2. -/
theorem cell2_meet : iter 124 3400210 = iter 124 30601889 := by
  decide +kernel
/-- Cell 3 at j = 737: u = 11 + 737*16 = 11803, B = 6798610, arrivals 110/64. -/
theorem cell3_arrivals :
    iter 110 6798610 = 1 ∧ iter 64 61187489 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6798610 ↔ P 61187489 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 109, value 2. -/
theorem cell3_meet : iter 109 6798610 = iter 109 61187489 := by
  decide +kernel
/-- Cell 4 at j = 737: u = 19 + 737*32 = 23603, B = 13595410, arrivals 65/89. -/
theorem cell4_arrivals :
    iter 65 13595410 = 1 ∧ iter 89 122358689 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13595410 ↔ P 122358689 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 88, value 2. -/
theorem cell4_meet : iter 88 13595410 = iter 88 122358689 := by
  decide +kernel
/-- Cell 5 at j = 737: u = 3 + 737*64 = 47171, B = 27170578, arrivals 139/166. -/
theorem cell5_arrivals :
    iter 139 27170578 = 1 ∧ iter 166 244535201 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27170578 ↔ P 244535201 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 27170578 ≠ iter k 244535201 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 737: u = 99 + 737*128 = 94435, B = 54394642, arrivals 102/167. -/
theorem cell6_arrivals :
    iter 102 54394642 = 1 ∧ iter 167 489551777 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54394642 ↔ P 489551777 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 54394642 ≠ iter k 489551777 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 737: u = 35 + 737*256 = 188707, B = 108695314, arrivals 95/95. -/
theorem cell7_arrivals :
    iter 95 108695314 = 1 ∧ iter 95 978257825 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108695314 ↔ P 978257825 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 16322708. -/
theorem cell7_meet : iter 17 108695314 = iter 17 978257825 := by
  decide +kernel
/-- Cell 8 at j = 737: u = 419 + 737*512 = 377763, B = 217591570, arrivals 188/131. -/
theorem cell8_arrivals :
    iter 188 217591570 = 1 ∧ iter 131 1958324129 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 217591570 ↔ P 1958324129 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 217591570 ≠ iter k 1958324129 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 737: u = 675 + 737*1024 = 755363, B = 435089170, arrivals 97/97. -/
theorem cell9_arrivals :
    iter 97 435089170 = 1 ∧ iter 97 3915802529 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 435089170 ↔ P 3915802529 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 27564077. -/
theorem cell9_meet : iter 23 435089170 = iter 23 3915802529 := by
  decide +kernel
/-- Cell 10 at j = 737: u = 163 + 737*2048 = 1509539, B = 869494546, arrivals 144/152. -/
theorem cell10_arrivals :
    iter 144 869494546 = 1 ∧ iter 152 7825450913 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 869494546 ↔ P 7825450913 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 151, value 2. -/
theorem cell10_meet : iter 151 869494546 = iter 151 7825450913 := by
  decide +kernel
/-- Cell 11 at j = 737: u = 1187 + 737*4096 = 3019939, B = 1739484946, arrivals 172/248. -/
theorem cell11_arrivals :
    iter 172 1739484946 = 1 ∧ iter 248 15655364513 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1739484946 ↔ P 15655364513 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 247, value 2. -/
theorem cell11_meet : iter 247 1739484946 = iter 247 15655364513 := by
  decide +kernel
/-- Cell 12 at j = 737: u = 7331 + 737*8192 = 6044835, B = 3481825042, arrivals 135/211. -/
theorem cell12_arrivals :
    iter 135 3481825042 = 1 ∧ iter 211 31336425377 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3481825042 ↔ P 31336425377 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 210, value 2. -/
theorem cell12_meet : iter 210 3481825042 = iter 210 31336425377 := by
  decide +kernel
/-- Cell 13 at j = 737: u = 3235 + 737*16384 = 12078243, B = 6957068050, arrivals 182/182. -/
theorem cell13_arrivals :
    iter 182 6957068050 = 1 ∧ iter 182 62613612449 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6957068050 ↔ P 62613612449 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 33, value 34863941. -/
theorem cell13_meet : iter 33 6957068050 = iter 33 62613612449 := by
  decide +kernel
/-- Cell 14 at j = 737: u = 11427 + 737*32768 = 24161443, B = 13916991250, arrivals 86/86. -/
theorem cell14_arrivals :
    iter 86 13916991250 = 1 ∧ iter 86 125252921249 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13916991250 ↔ P 125252921249 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 44, value 24825224. -/
theorem cell14_meet : iter 44 13916991250 = iter 44 125252921249 := by
  decide +kernel
/-- Cell 16 at j = 737: u = 27811 + 737*131072 = 96627875, B = 55657656082, arrivals 120/120. -/
theorem cell16_arrivals :
    iter 120 55657656082 = 1 ∧ iter 120 500918904737 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55657656082 ↔ P 500918904737 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 35, value 69729275. -/
theorem cell16_meet : iter 35 55657656082 = iter 35 500918904737 := by
  decide +kernel
/-- Cell 17 at j = 737: u = 224419 + 737*262144 = 193424547, B = 111412539154, arrivals 178/140. -/
theorem cell17_arrivals :
    iter 178 111412539154 = 1 ∧ iter 140 1002712852385 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111412539154 ↔ P 1002712852385 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 177, value 2. -/
theorem cell17_meet : iter 177 111412539154 = iter 177 1002712852385 := by
  decide +kernel
/-- Cell 18 at j = 737: u = 93347 + 737*524288 = 386493603, B = 222620315410, arrivals 187/187. -/
theorem cell18_arrivals :
    iter 187 222620315410 = 1 ∧ iter 187 2003582838689 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 222620315410 ↔ P 2003582838689 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 84, value 1259327. -/
theorem cell18_meet : iter 84 222620315410 = iter 84 2003582838689 := by
  decide +kernel
/-- Cell 28 at j = 737: u = 409824419 + 737*452984832 = 334259645603, B = 192533555867410, arrivals 165/192. -/
theorem cell28_arrivals :
    iter 165 192533555867410 = 1 ∧ iter 192 1732802002806689 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 192533555867410 ↔ P 1732802002806689 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 192533555867410 ≠ iter k 1732802002806689 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 737: [1, 5, 6, 8, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1698706 ≠ iter k 15288353 ∧
    iter k 27170578 ≠ iter k 244535201 ∧
    iter k 54394642 ≠ iter k 489551777 ∧
    iter k 217591570 ≠ iter k 1958324129 ∧
    iter k 192533555867410 ≠ iter k 1732802002806689 :=
  ⟨cell1_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ737
