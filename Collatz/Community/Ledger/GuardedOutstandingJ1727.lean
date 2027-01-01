set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1727.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1727, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1727 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1727.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1727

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










/-- Cell 0 at j = 1727: u = 0 + 1727*2 = 3454, B = 1989586, arrivals 140/83. -/
theorem cell0_arrivals :
    iter 140 1989586 = 1 ∧ iter 83 17906273 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1989586 ↔ P 17906273 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1989586 ≠ iter k 17906273 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1727: u = 1 + 1727*4 = 6909, B = 3979666, arrivals 49/49. -/
theorem cell1_arrivals :
    iter 49 3979666 = 1 ∧ iter 49 35816993 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3979666 ↔ P 35816993 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 21, value 37352. -/
theorem cell1_meet : iter 21 3979666 = iter 21 35816993 := by
  decide +kernel
/-- Cell 2 at j = 1727: u = 7 + 1727*8 = 13823, B = 7962130, arrivals 85/169. -/
theorem cell2_arrivals :
    iter 85 7962130 = 1 ∧ iter 169 71659169 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7962130 ↔ P 71659169 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 168, value 2. -/
theorem cell2_meet : iter 168 7962130 = iter 168 71659169 := by
  decide +kernel
/-- Cell 3 at j = 1727: u = 11 + 1727*16 = 27643, B = 15922450, arrivals 113/113. -/
theorem cell3_arrivals :
    iter 113 15922450 = 1 ∧ iter 113 143302049 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15922450 ↔ P 143302049 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 56, value 15167. -/
theorem cell3_meet : iter 56 15922450 = iter 56 143302049 := by
  decide +kernel
/-- Cell 4 at j = 1727: u = 19 + 1727*32 = 55283, B = 31843090, arrivals 144/152. -/
theorem cell4_arrivals :
    iter 144 31843090 = 1 ∧ iter 152 286587809 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31843090 ↔ P 286587809 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 151, value 2. -/
theorem cell4_meet : iter 151 31843090 = iter 151 286587809 := by
  decide +kernel
/-- Cell 5 at j = 1727: u = 3 + 1727*64 = 110531, B = 63665938, arrivals 172/88. -/
theorem cell5_arrivals :
    iter 172 63665938 = 1 ∧ iter 88 572993441 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63665938 ↔ P 572993441 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 171, value 2. -/
theorem cell5_meet : iter 171 63665938 = iter 171 572993441 := by
  decide +kernel
/-- Cell 6 at j = 1727: u = 99 + 1727*128 = 221155, B = 127385362, arrivals 173/89. -/
theorem cell6_arrivals :
    iter 173 127385362 = 1 ∧ iter 89 1146468257 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127385362 ↔ P 1146468257 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 172, value 2. -/
theorem cell6_meet : iter 172 127385362 = iter 172 1146468257 := by
  decide +kernel
/-- Cell 7 at j = 1727: u = 35 + 1727*256 = 442147, B = 254676754, arrivals 239/239. -/
theorem cell7_arrivals :
    iter 239 254676754 = 1 ∧ iter 239 2292090785 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 254676754 ↔ P 2292090785 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 57366974. -/
theorem cell7_meet : iter 18 254676754 = iter 18 2292090785 := by
  decide +kernel
/-- Cell 8 at j = 1727: u = 419 + 1727*512 = 884643, B = 509554450, arrivals 194/194. -/
theorem cell8_arrivals :
    iter 194 509554450 = 1 ∧ iter 194 4585990049 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 509554450 ↔ P 4585990049 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 43, value 1817894. -/
theorem cell8_meet : iter 43 509554450 = iter 43 4585990049 := by
  decide +kernel
/-- Cell 9 at j = 1727: u = 675 + 1727*1024 = 1769123, B = 1019014930, arrivals 119/119. -/
theorem cell9_arrivals :
    iter 119 1019014930 = 1 ∧ iter 119 9171134369 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1019014930 ↔ P 9171134369 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 82, value 7688. -/
theorem cell9_meet : iter 82 1019014930 = iter 82 9171134369 := by
  decide +kernel
/-- Cell 10 at j = 1727: u = 163 + 1727*2048 = 3537059, B = 2037346066, arrivals 93/150. -/
theorem cell10_arrivals :
    iter 93 2037346066 = 1 ∧ iter 150 18336114593 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2037346066 ↔ P 18336114593 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2037346066 ≠ iter k 18336114593 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1727: u = 1187 + 1727*4096 = 7074979, B = 4075187986, arrivals 94/178. -/
theorem cell11_arrivals :
    iter 94 4075187986 = 1 ∧ iter 178 36676691873 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4075187986 ↔ P 36676691873 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 177, value 2. -/
theorem cell11_meet : iter 177 4075187986 = iter 177 36676691873 := by
  decide +kernel
/-- Cell 12 at j = 1727: u = 7331 + 1727*8192 = 14154915, B = 8153231122, arrivals 95/198. -/
theorem cell12_arrivals :
    iter 95 8153231122 = 1 ∧ iter 198 73379080097 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8153231122 ↔ P 73379080097 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8153231122 ≠ iter k 73379080097 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1727: u = 3235 + 1727*16384 = 28298403, B = 16299880210, arrivals 180/175. -/
theorem cell13_arrivals :
    iter 180 16299880210 = 1 ∧ iter 175 146698921889 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16299880210 ↔ P 146698921889 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 16299880210 ≠ iter k 146698921889 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1727: u = 11427 + 1727*32768 = 56601763, B = 32602615570, arrivals 97/238. -/
theorem cell14_arrivals :
    iter 97 32602615570 = 1 ∧ iter 238 293423540129 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32602615570 ↔ P 293423540129 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 32602615570 ≠ iter k 293423540129 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1727: u = 27811 + 1727*131072 = 226389155, B = 130400153362, arrivals 183/183. -/
theorem cell16_arrivals :
    iter 183 130400153362 = 1 ∧ iter 183 1173601380257 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130400153362 ↔ P 1173601380257 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 58, value 10349837. -/
theorem cell16_meet : iter 58 130400153362 = iter 58 1173601380257 := by
  decide +kernel
/-- Cell 17 at j = 1727: u = 224419 + 1727*262144 = 452947107, B = 260897533714, arrivals 127/157. -/
theorem cell17_arrivals :
    iter 127 260897533714 = 1 ∧ iter 157 2348077803425 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 260897533714 ↔ P 2348077803425 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 156, value 2. -/
theorem cell17_meet : iter 156 260897533714 = iter 156 2348077803425 := by
  decide +kernel
/-- Cell 18 at j = 1727: u = 93347 + 1727*524288 = 905538723, B = 521590304530, arrivals 185/180. -/
theorem cell18_arrivals :
    iter 185 521590304530 = 1 ∧ iter 180 4694312740769 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 521590304530 ↔ P 4694312740769 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 521590304530 ≠ iter k 4694312740769 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1727: u = 409824419 + 1727*452984832 = 782714629283, B = 450843626467090, arrivals 209/209. -/
theorem cell28_arrivals :
    iter 209 450843626467090 = 1 ∧ iter 209 4057592638203809 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 450843626467090 ↔ P 4057592638203809 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 40, value 52952618180. -/
theorem cell28_meet : iter 40 450843626467090 = iter 40 4057592638203809 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1727: [0, 10, 12, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1989586 ≠ iter k 17906273 ∧
    iter k 2037346066 ≠ iter k 18336114593 ∧
    iter k 8153231122 ≠ iter k 73379080097 ∧
    iter k 16299880210 ≠ iter k 146698921889 ∧
    iter k 32602615570 ≠ iter k 293423540129 ∧
    iter k 521590304530 ≠ iter k 4694312740769 :=
  ⟨cell0_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1727
