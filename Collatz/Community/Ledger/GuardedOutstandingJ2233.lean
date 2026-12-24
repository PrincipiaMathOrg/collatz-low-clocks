set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2233.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2233, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2233 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2233.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2233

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










/-- Cell 0 at j = 2233: u = 0 + 2233*2 = 4466, B = 2572498, arrivals 53/150. -/
theorem cell0_arrivals :
    iter 53 2572498 = 1 ∧ iter 150 23152481 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2572498 ↔ P 23152481 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2572498 ≠ iter k 23152481 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2233: u = 1 + 2233*4 = 8933, B = 5145490, arrivals 54/54. -/
theorem cell1_arrivals :
    iter 54 5145490 = 1 ∧ iter 54 46309409 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5145490 ↔ P 46309409 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 47, value 128. -/
theorem cell1_meet : iter 47 5145490 = iter 47 46309409 := by
  decide +kernel
/-- Cell 2 at j = 2233: u = 7 + 2233*8 = 17871, B = 10293778, arrivals 79/87. -/
theorem cell2_arrivals :
    iter 79 10293778 = 1 ∧ iter 87 92644001 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10293778 ↔ P 92644001 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 86, value 2. -/
theorem cell2_meet : iter 86 10293778 = iter 86 92644001 := by
  decide +kernel
/-- Cell 3 at j = 2233: u = 11 + 2233*16 = 35739, B = 20585746, arrivals 164/145. -/
theorem cell3_arrivals :
    iter 164 20585746 = 1 ∧ iter 145 185271713 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20585746 ↔ P 185271713 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 20585746 ≠ iter k 185271713 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2233: u = 19 + 2233*32 = 71475, B = 41169682, arrivals 127/127. -/
theorem cell4_arrivals :
    iter 127 41169682 = 1 ∧ iter 127 370527137 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41169682 ↔ P 370527137 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 112, value 38. -/
theorem cell4_meet : iter 112 41169682 = iter 112 370527137 := by
  decide +kernel
/-- Cell 5 at j = 2233: u = 3 + 2233*64 = 142915, B = 82319122, arrivals 174/185. -/
theorem cell5_arrivals :
    iter 174 82319122 = 1 ∧ iter 185 740872097 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82319122 ↔ P 740872097 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 82319122 ≠ iter k 740872097 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2233: u = 99 + 2233*128 = 285923, B = 164691730, arrivals 91/91. -/
theorem cell6_arrivals :
    iter 91 164691730 = 1 ∧ iter 91 1482225569 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 164691730 ↔ P 1482225569 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 19, value 18548741. -/
theorem cell6_meet : iter 19 164691730 = iter 19 1482225569 := by
  decide +kernel
/-- Cell 7 at j = 2233: u = 35 + 2233*256 = 571683, B = 329289490, arrivals 60/60. -/
theorem cell7_arrivals :
    iter 60 329289490 = 1 ∧ iter 60 2963605409 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 329289490 ↔ P 2963605409 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 49449197. -/
theorem cell7_meet : iter 17 329289490 = iter 17 2963605409 := by
  decide +kernel
/-- Cell 8 at j = 2233: u = 419 + 2233*512 = 1143715, B = 658779922, arrivals 142/131. -/
theorem cell8_arrivals :
    iter 142 658779922 = 1 ∧ iter 131 5929019297 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 658779922 ↔ P 5929019297 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 658779922 ≠ iter k 5929019297 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2233: u = 675 + 2233*1024 = 2287267, B = 1317465874, arrivals 151/116. -/
theorem cell9_arrivals :
    iter 151 1317465874 = 1 ∧ iter 116 11857192865 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1317465874 ↔ P 11857192865 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1317465874 ≠ iter k 11857192865 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2233: u = 163 + 2233*2048 = 4573347, B = 2634247954, arrivals 160/190. -/
theorem cell10_arrivals :
    iter 160 2634247954 = 1 ∧ iter 190 23708231585 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2634247954 ↔ P 23708231585 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 189, value 2. -/
theorem cell10_meet : iter 189 2634247954 = iter 189 23708231585 := by
  decide +kernel
/-- Cell 11 at j = 2233: u = 1187 + 2233*4096 = 9147555, B = 5268991762, arrivals 191/64. -/
theorem cell11_arrivals :
    iter 191 5268991762 = 1 ∧ iter 64 47420925857 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5268991762 ↔ P 47420925857 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5268991762 ≠ iter k 47420925857 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2233: u = 7331 + 2233*8192 = 18300067, B = 10540838674, arrivals 97/219. -/
theorem cell12_arrivals :
    iter 97 10540838674 = 1 ∧ iter 219 94867548065 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10540838674 ↔ P 94867548065 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 218, value 2. -/
theorem cell12_meet : iter 218 10540838674 = iter 218 94867548065 := by
  decide +kernel
/-- Cell 13 at j = 2233: u = 3235 + 2233*16384 = 36588707, B = 21075095314, arrivals 193/120. -/
theorem cell13_arrivals :
    iter 193 21075095314 = 1 ∧ iter 120 189675857825 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21075095314 ↔ P 189675857825 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 21075095314 ≠ iter k 189675857825 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2233: u = 11427 + 2233*32768 = 73182371, B = 42153045778, arrivals 164/202. -/
theorem cell14_arrivals :
    iter 164 42153045778 = 1 ∧ iter 202 379377412001 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42153045778 ↔ P 379377412001 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 201, value 2. -/
theorem cell14_meet : iter 201 42153045778 = iter 201 379377412001 := by
  decide +kernel
/-- Cell 16 at j = 2233: u = 27811 + 2233*131072 = 292711587, B = 168601874194, arrivals 166/166. -/
theorem cell16_arrivals :
    iter 166 168601874194 = 1 ∧ iter 166 1517416867745 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 168601874194 ↔ P 1517416867745 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 33, value 281638073. -/
theorem cell16_meet : iter 33 168601874194 = iter 33 1517416867745 := by
  decide +kernel
/-- Cell 17 at j = 2233: u = 224419 + 2233*262144 = 585591971, B = 337300975378, arrivals 178/186. -/
theorem cell17_arrivals :
    iter 178 337300975378 = 1 ∧ iter 186 3035708778401 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 337300975378 ↔ P 3035708778401 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 185, value 2. -/
theorem cell17_meet : iter 185 337300975378 = iter 185 3035708778401 := by
  decide +kernel
/-- Cell 18 at j = 2233: u = 93347 + 2233*524288 = 1170828451, B = 674397187858, arrivals 125/244. -/
theorem cell18_arrivals :
    iter 125 674397187858 = 1 ∧ iter 244 6069574690721 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 674397187858 ↔ P 6069574690721 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 674397187858 ≠ iter k 6069574690721 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2233: u = 409824419 + 2233*452984832 = 1011924954275, B = 582868773662482, arrivals 146/146. -/
theorem cell28_arrivals :
    iter 146 582868773662482 = 1 ∧ iter 146 5245818962962337 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 582868773662482 ↔ P 5245818962962337 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 47, value 14440628234. -/
theorem cell28_meet : iter 47 582868773662482 = iter 47 5245818962962337 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2233: [0, 3, 5, 8, 9, 11, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2572498 ≠ iter k 23152481 ∧
    iter k 20585746 ≠ iter k 185271713 ∧
    iter k 82319122 ≠ iter k 740872097 ∧
    iter k 658779922 ≠ iter k 5929019297 ∧
    iter k 1317465874 ≠ iter k 11857192865 ∧
    iter k 5268991762 ≠ iter k 47420925857 ∧
    iter k 21075095314 ≠ iter k 189675857825 ∧
    iter k 674397187858 ≠ iter k 6069574690721 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell5_never_meet k, cell8_never_meet k, cell9_never_meet k, cell11_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2233
