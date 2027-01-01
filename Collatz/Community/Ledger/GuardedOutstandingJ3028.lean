set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3028.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3028, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3028 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3028.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3028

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










/-- Cell 0 at j = 3028: u = 0 + 3028*2 = 6056, B = 3488338, arrivals 106/144. -/
theorem cell0_arrivals :
    iter 106 3488338 = 1 ∧ iter 144 31395041 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3488338 ↔ P 31395041 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 143, value 2. -/
theorem cell0_meet : iter 143 3488338 = iter 143 31395041 := by
  decide +kernel
/-- Cell 1 at j = 3028: u = 1 + 3028*4 = 12113, B = 6977170, arrivals 126/107. -/
theorem cell1_arrivals :
    iter 126 6977170 = 1 ∧ iter 107 62794529 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6977170 ↔ P 62794529 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6977170 ≠ iter k 62794529 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3028: u = 7 + 3028*8 = 24231, B = 13957138, arrivals 165/173. -/
theorem cell2_arrivals :
    iter 165 13957138 = 1 ∧ iter 173 125614241 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13957138 ↔ P 125614241 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 172, value 2. -/
theorem cell2_meet : iter 172 13957138 = iter 172 125614241 := by
  decide +kernel
/-- Cell 3 at j = 3028: u = 11 + 3028*16 = 48459, B = 27912466, arrivals 109/204. -/
theorem cell3_arrivals :
    iter 109 27912466 = 1 ∧ iter 204 251212193 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27912466 ↔ P 251212193 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 27912466 ≠ iter k 251212193 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3028: u = 19 + 3028*32 = 96915, B = 55823122, arrivals 148/121. -/
theorem cell4_arrivals :
    iter 148 55823122 = 1 ∧ iter 121 502408097 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55823122 ↔ P 502408097 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 55823122 ≠ iter k 502408097 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3028: u = 3 + 3028*64 = 193795, B = 111626002, arrivals 138/111. -/
theorem cell5_arrivals :
    iter 138 111626002 = 1 ∧ iter 111 1004634017 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111626002 ↔ P 1004634017 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 111626002 ≠ iter k 1004634017 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3028: u = 99 + 3028*128 = 387683, B = 223305490, arrivals 112/169. -/
theorem cell6_arrivals :
    iter 112 223305490 = 1 ∧ iter 169 2009749409 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 223305490 ↔ P 2009749409 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 223305490 ≠ iter k 2009749409 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3028: u = 35 + 3028*256 = 775203, B = 446517010, arrivals 78/78. -/
theorem cell7_arrivals :
    iter 78 446517010 = 1 ∧ iter 78 4018653089 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 446517010 ↔ P 4018653089 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 44702120. -/
theorem cell7_meet : iter 16 446517010 = iter 16 4018653089 := by
  decide +kernel
/-- Cell 8 at j = 3028: u = 419 + 3028*512 = 1550755, B = 893234962, arrivals 171/171. -/
theorem cell8_arrivals :
    iter 171 893234962 = 1 ∧ iter 171 8039114657 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 893234962 ↔ P 8039114657 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 153, value 938. -/
theorem cell8_meet : iter 153 893234962 = iter 153 8039114657 := by
  decide +kernel
/-- Cell 9 at j = 3028: u = 675 + 3028*1024 = 3101347, B = 1786375954, arrivals 126/199. -/
theorem cell9_arrivals :
    iter 126 1786375954 = 1 ∧ iter 199 16077383585 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1786375954 ↔ P 16077383585 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1786375954 ≠ iter k 16077383585 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3028: u = 163 + 3028*2048 = 6201507, B = 3572068114, arrivals 154/219. -/
theorem cell10_arrivals :
    iter 154 3572068114 = 1 ∧ iter 219 32148613025 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3572068114 ↔ P 32148613025 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3572068114 ≠ iter k 32148613025 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3028: u = 1187 + 3028*4096 = 12403875, B = 7144632082, arrivals 117/323. -/
theorem cell11_arrivals :
    iter 117 7144632082 = 1 ∧ iter 323 64301688737 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7144632082 ↔ P 64301688737 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 322, value 2. -/
theorem cell11_meet : iter 322 7144632082 = iter 322 64301688737 := by
  decide +kernel
/-- Cell 12 at j = 3028: u = 7331 + 3028*8192 = 24812707, B = 14292119314, arrivals 175/175. -/
theorem cell12_arrivals :
    iter 175 14292119314 = 1 ∧ iter 175 128629073825 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14292119314 ↔ P 128629073825 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 157, value 938. -/
theorem cell12_meet : iter 157 14292119314 = iter 157 128629073825 := by
  decide +kernel
/-- Cell 13 at j = 3028: u = 3235 + 3028*16384 = 49613987, B = 28577656594, arrivals 260/260. -/
theorem cell13_arrivals :
    iter 260 28577656594 = 1 ∧ iter 260 257198909345 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28577656594 ↔ P 257198909345 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 167, value 1334. -/
theorem cell13_meet : iter 167 28577656594 = iter 167 257198909345 := by
  decide +kernel
/-- Cell 14 at j = 3028: u = 11427 + 3028*32768 = 99232931, B = 57158168338, arrivals 139/177. -/
theorem cell14_arrivals :
    iter 139 57158168338 = 1 ∧ iter 177 514423515041 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57158168338 ↔ P 514423515041 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 176, value 2. -/
theorem cell14_meet : iter 176 57158168338 = iter 176 514423515041 := by
  decide +kernel
/-- Cell 16 at j = 3028: u = 27811 + 3028*131072 = 396913827, B = 228622364434, arrivals 149/149. -/
theorem cell16_arrivals :
    iter 149 228622364434 = 1 ∧ iter 149 2057601279905 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 228622364434 ↔ P 2057601279905 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 72, value 2422163. -/
theorem cell16_meet : iter 72 228622364434 = iter 72 2057601279905 := by
  decide +kernel
/-- Cell 17 at j = 3028: u = 224419 + 3028*262144 = 793996451, B = 457341955858, arrivals 150/226. -/
theorem cell17_arrivals :
    iter 150 457341955858 = 1 ∧ iter 226 4116077602721 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 457341955858 ↔ P 4116077602721 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 225, value 2. -/
theorem cell17_meet : iter 225 457341955858 = iter 225 4116077602721 := by
  decide +kernel
/-- Cell 18 at j = 3028: u = 93347 + 3028*524288 = 1587637411, B = 914479148818, arrivals 124/246. -/
theorem cell18_arrivals :
    iter 124 914479148818 = 1 ∧ iter 246 8230312339361 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 914479148818 ↔ P 8230312339361 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 245, value 2. -/
theorem cell18_meet : iter 245 914479148818 = iter 245 8230312339361 := by
  decide +kernel
/-- Cell 28 at j = 3028: u = 409824419 + 3028*452984832 = 1372047895715, B = 790299587931922, arrivals 208/194. -/
theorem cell28_arrivals :
    iter 208 790299587931922 = 1 ∧ iter 194 7112696291387297 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 790299587931922 ↔ P 7112696291387297 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 207, value 2. -/
theorem cell28_meet : iter 207 790299587931922 = iter 207 7112696291387297 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3028: [1, 3, 4, 5, 6, 9, 10]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6977170 ≠ iter k 62794529 ∧
    iter k 27912466 ≠ iter k 251212193 ∧
    iter k 55823122 ≠ iter k 502408097 ∧
    iter k 111626002 ≠ iter k 1004634017 ∧
    iter k 223305490 ≠ iter k 2009749409 ∧
    iter k 1786375954 ≠ iter k 16077383585 ∧
    iter k 3572068114 ≠ iter k 32148613025 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k⟩

end GuardedOutstandingJ3028
