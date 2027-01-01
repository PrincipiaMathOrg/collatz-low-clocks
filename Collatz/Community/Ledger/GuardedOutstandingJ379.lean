set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 379.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 379, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 379 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 379.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ379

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










/-- Cell 0 at j = 379: u = 0 + 379*2 = 758, B = 436690, arrivals 122/141. -/
theorem cell0_arrivals :
    iter 122 436690 = 1 ∧ iter 141 3930209 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 436690 ↔ P 3930209 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 436690 ≠ iter k 3930209 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 379: u = 1 + 379*4 = 1517, B = 873874, arrivals 123/169. -/
theorem cell1_arrivals :
    iter 123 873874 = 1 ∧ iter 169 7864865 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 873874 ↔ P 7864865 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 168, value 2. -/
theorem cell1_meet : iter 168 873874 = iter 168 7864865 := by
  decide +kernel
/-- Cell 2 at j = 379: u = 7 + 379*8 = 3039, B = 1750546, arrivals 170/170. -/
theorem cell2_arrivals :
    iter 170 1750546 = 1 ∧ iter 170 15754913 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1750546 ↔ P 15754913 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 53, value 13340. -/
theorem cell2_meet : iter 53 1750546 = iter 53 15754913 := by
  decide +kernel
/-- Cell 3 at j = 379: u = 11 + 379*16 = 6075, B = 3499282, arrivals 98/209. -/
theorem cell3_arrivals :
    iter 98 3499282 = 1 ∧ iter 209 31493537 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3499282 ↔ P 31493537 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 3499282 ≠ iter k 31493537 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 379: u = 19 + 379*32 = 12147, B = 6996754, arrivals 126/102. -/
theorem cell4_arrivals :
    iter 126 6996754 = 1 ∧ iter 102 62970785 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6996754 ↔ P 62970785 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 125, value 2. -/
theorem cell4_meet : iter 125 6996754 = iter 125 62970785 := by
  decide +kernel
/-- Cell 5 at j = 379: u = 3 + 379*64 = 24259, B = 13973266, arrivals 100/165. -/
theorem cell5_arrivals :
    iter 100 13973266 = 1 ∧ iter 165 125759393 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13973266 ↔ P 125759393 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 13973266 ≠ iter k 125759393 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 379: u = 99 + 379*128 = 48611, B = 28000018, arrivals 120/104. -/
theorem cell6_arrivals :
    iter 120 28000018 = 1 ∧ iter 104 252000161 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28000018 ↔ P 252000161 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 119, value 2. -/
theorem cell6_meet : iter 119 28000018 = iter 119 252000161 := by
  decide +kernel
/-- Cell 7 at j = 379: u = 35 + 379*256 = 97059, B = 55906066, arrivals 140/140. -/
theorem cell7_arrivals :
    iter 140 55906066 = 1 ∧ iter 140 503154593 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55906066 ↔ P 503154593 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 21, value 42501611. -/
theorem cell7_meet : iter 21 55906066 = iter 21 503154593 := by
  decide +kernel
/-- Cell 8 at j = 379: u = 419 + 379*512 = 194467, B = 112013074, arrivals 106/92. -/
theorem cell8_arrivals :
    iter 106 112013074 = 1 ∧ iter 92 1008117665 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112013074 ↔ P 1008117665 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 105, value 2. -/
theorem cell8_meet : iter 105 112013074 = iter 105 1008117665 := by
  decide +kernel
/-- Cell 9 at j = 379: u = 675 + 379*1024 = 388771, B = 223932178, arrivals 234/188. -/
theorem cell9_arrivals :
    iter 234 223932178 = 1 ∧ iter 188 2015389601 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 223932178 ↔ P 2015389601 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 233, value 2. -/
theorem cell9_meet : iter 233 223932178 = iter 233 2015389601 := by
  decide +kernel
/-- Cell 10 at j = 379: u = 163 + 379*2048 = 776355, B = 447180562, arrivals 78/132. -/
theorem cell10_arrivals :
    iter 78 447180562 = 1 ∧ iter 132 4024625057 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 447180562 ↔ P 4024625057 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 131, value 2. -/
theorem cell10_meet : iter 131 447180562 = iter 131 4024625057 := by
  decide +kernel
/-- Cell 11 at j = 379: u = 1187 + 379*4096 = 1553571, B = 894856978, arrivals 171/171. -/
theorem cell11_arrivals :
    iter 171 894856978 = 1 ∧ iter 171 8053712801 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 894856978 ↔ P 8053712801 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 51, value 336710. -/
theorem cell11_meet : iter 51 894856978 = iter 51 8053712801 := by
  decide +kernel
/-- Cell 12 at j = 379: u = 7331 + 379*8192 = 3112099, B = 1792569106, arrivals 126/199. -/
theorem cell12_arrivals :
    iter 126 1792569106 = 1 ∧ iter 199 16133121953 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1792569106 ↔ P 16133121953 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1792569106 ≠ iter k 16133121953 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 379: u = 3235 + 379*16384 = 6212771, B = 3578556178, arrivals 173/135. -/
theorem cell13_arrivals :
    iter 173 3578556178 = 1 ∧ iter 135 32207005601 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3578556178 ↔ P 32207005601 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 172, value 2. -/
theorem cell13_meet : iter 172 3578556178 = iter 172 32207005601 := by
  decide +kernel
/-- Cell 14 at j = 379: u = 11427 + 379*32768 = 12430499, B = 7159967506, arrivals 220/285. -/
theorem cell14_arrivals :
    iter 220 7159967506 = 1 ∧ iter 285 64439707553 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7159967506 ↔ P 64439707553 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 7159967506 ≠ iter k 64439707553 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 379: u = 27811 + 379*131072 = 49704099, B = 28629561106, arrivals 130/130. -/
theorem cell16_arrivals :
    iter 130 28629561106 = 1 ∧ iter 130 257666049953 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28629561106 ↔ P 257666049953 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 56680004. -/
theorem cell16_meet : iter 28 28629561106 = iter 28 257666049953 := by
  decide +kernel
/-- Cell 17 at j = 379: u = 224419 + 379*262144 = 99576995, B = 57356349202, arrivals 215/131. -/
theorem cell17_arrivals :
    iter 215 57356349202 = 1 ∧ iter 131 516207142817 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57356349202 ↔ P 516207142817 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 214, value 2. -/
theorem cell17_meet : iter 214 57356349202 = iter 214 516207142817 := by
  decide +kernel
/-- Cell 18 at j = 379: u = 93347 + 379*524288 = 198798499, B = 114507935506, arrivals 132/270. -/
theorem cell18_arrivals :
    iter 132 114507935506 = 1 ∧ iter 270 1030571419553 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114507935506 ↔ P 1030571419553 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 269, value 2. -/
theorem cell18_meet : iter 269 114507935506 = iter 269 1030571419553 := by
  decide +kernel
/-- Cell 28 at j = 379: u = 409824419 + 379*452984832 = 172091075747, B = 99124459630354, arrivals 221/294. -/
theorem cell28_arrivals :
    iter 221 99124459630354 = 1 ∧ iter 294 892120136673185 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99124459630354 ↔ P 892120136673185 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 99124459630354 ≠ iter k 892120136673185 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 379: [0, 3, 5, 12, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 436690 ≠ iter k 3930209 ∧
    iter k 3499282 ≠ iter k 31493537 ∧
    iter k 13973266 ≠ iter k 125759393 ∧
    iter k 1792569106 ≠ iter k 16133121953 ∧
    iter k 7159967506 ≠ iter k 64439707553 ∧
    iter k 99124459630354 ≠ iter k 892120136673185 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell5_never_meet k, cell12_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ379
