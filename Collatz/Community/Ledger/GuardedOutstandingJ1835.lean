set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1835.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1835, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1835 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1835.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1835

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










/-- Cell 0 at j = 1835: u = 0 + 1835*2 = 3670, B = 2114002, arrivals 99/72. -/
theorem cell0_arrivals :
    iter 99 2114002 = 1 ∧ iter 72 19026017 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2114002 ↔ P 19026017 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2114002 ≠ iter k 19026017 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1835: u = 1 + 1835*4 = 7341, B = 4228498, arrivals 73/111. -/
theorem cell1_arrivals :
    iter 73 4228498 = 1 ∧ iter 111 38056481 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4228498 ↔ P 38056481 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 110, value 2. -/
theorem cell1_meet : iter 110 4228498 = iter 110 38056481 := by
  decide +kernel
/-- Cell 2 at j = 1835: u = 7 + 1835*8 = 14687, B = 8459794, arrivals 101/58. -/
theorem cell2_arrivals :
    iter 101 8459794 = 1 ∧ iter 58 76138145 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8459794 ↔ P 76138145 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8459794 ≠ iter k 76138145 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1835: u = 11 + 1835*16 = 29371, B = 16917778, arrivals 132/132. -/
theorem cell3_arrivals :
    iter 132 16917778 = 1 ∧ iter 132 152260001 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16917778 ↔ P 152260001 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 44, value 30179. -/
theorem cell3_meet : iter 44 16917778 = iter 44 152260001 := by
  decide +kernel
/-- Cell 4 at j = 1835: u = 19 + 1835*32 = 58739, B = 33833746, arrivals 152/103. -/
theorem cell4_arrivals :
    iter 152 33833746 = 1 ∧ iter 103 304503713 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33833746 ↔ P 304503713 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 33833746 ≠ iter k 304503713 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1835: u = 3 + 1835*64 = 117443, B = 67647250, arrivals 123/91. -/
theorem cell5_arrivals :
    iter 123 67647250 = 1 ∧ iter 91 608825249 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67647250 ↔ P 608825249 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 122, value 2. -/
theorem cell5_meet : iter 122 67647250 = iter 122 608825249 := by
  decide +kernel
/-- Cell 6 at j = 1835: u = 99 + 1835*128 = 234979, B = 135347986, arrivals 105/105. -/
theorem cell6_arrivals :
    iter 105 135347986 = 1 ∧ iter 105 1218131873 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135347986 ↔ P 1218131873 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 28, value 2411624. -/
theorem cell6_meet : iter 28 135347986 = iter 28 1218131873 := by
  decide +kernel
/-- Cell 7 at j = 1835: u = 35 + 1835*256 = 469795, B = 270602002, arrivals 201/201. -/
theorem cell7_arrivals :
    iter 201 270602002 = 1 ∧ iter 201 2435418017 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 270602002 ↔ P 2435418017 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 20, value 137146952. -/
theorem cell7_meet : iter 20 270602002 = iter 20 2435418017 := by
  decide +kernel
/-- Cell 8 at j = 1835: u = 419 + 1835*512 = 939939, B = 541404946, arrivals 126/213. -/
theorem cell8_arrivals :
    iter 126 541404946 = 1 ∧ iter 213 4872644513 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 541404946 ↔ P 4872644513 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 541404946 ≠ iter k 4872644513 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1835: u = 675 + 1835*1024 = 1879715, B = 1082715922, arrivals 146/146. -/
theorem cell9_arrivals :
    iter 146 1082715922 = 1 ∧ iter 146 9744443297 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1082715922 ↔ P 9744443297 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 56, value 114581. -/
theorem cell9_meet : iter 56 1082715922 = iter 56 9744443297 := by
  decide +kernel
/-- Cell 10 at j = 1835: u = 163 + 1835*2048 = 3758243, B = 2164748050, arrivals 112/166. -/
theorem cell10_arrivals :
    iter 112 2164748050 = 1 ∧ iter 166 19482732449 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2164748050 ↔ P 19482732449 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 165, value 2. -/
theorem cell10_meet : iter 165 2164748050 = iter 165 19482732449 := by
  decide +kernel
/-- Cell 11 at j = 1835: u = 1187 + 1835*4096 = 7517347, B = 4329991954, arrivals 181/205. -/
theorem cell11_arrivals :
    iter 181 4329991954 = 1 ∧ iter 205 38969927585 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4329991954 ↔ P 38969927585 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 204, value 2. -/
theorem cell11_meet : iter 204 4329991954 = iter 204 38969927585 := by
  decide +kernel
/-- Cell 12 at j = 1835: u = 7331 + 1835*8192 = 15039651, B = 8662839058, arrivals 168/98. -/
theorem cell12_arrivals :
    iter 168 8662839058 = 1 ∧ iter 98 77965551521 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8662839058 ↔ P 77965551521 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 167, value 2. -/
theorem cell12_meet : iter 167 8662839058 = iter 167 77965551521 := by
  decide +kernel
/-- Cell 13 at j = 1835: u = 3235 + 1835*16384 = 30067875, B = 17319096082, arrivals 131/183. -/
theorem cell13_arrivals :
    iter 131 17319096082 = 1 ∧ iter 183 155871864737 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17319096082 ↔ P 155871864737 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 182, value 2. -/
theorem cell13_meet : iter 182 17319096082 = iter 182 155871864737 := by
  decide +kernel
/-- Cell 14 at j = 1835: u = 11427 + 1835*32768 = 60140707, B = 34641047314, arrivals 170/208. -/
theorem cell14_arrivals :
    iter 170 34641047314 = 1 ∧ iter 208 311769425825 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34641047314 ↔ P 311769425825 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 207, value 2. -/
theorem cell14_meet : iter 207 34641047314 = iter 207 311769425825 := by
  decide +kernel
/-- Cell 16 at j = 1835: u = 27811 + 1835*131072 = 240544931, B = 138553880338, arrivals 186/118. -/
theorem cell16_arrivals :
    iter 186 138553880338 = 1 ∧ iter 118 1246984923041 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138553880338 ↔ P 1246984923041 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 185, value 2. -/
theorem cell16_meet : iter 185 138553880338 = iter 185 1246984923041 := by
  decide +kernel
/-- Cell 17 at j = 1835: u = 224419 + 1835*262144 = 481258659, B = 277204987666, arrivals 154/173. -/
theorem cell17_arrivals :
    iter 154 277204987666 = 1 ∧ iter 173 2494844888993 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 277204987666 ↔ P 2494844888993 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 277204987666 ≠ iter k 2494844888993 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1835: u = 93347 + 1835*524288 = 962161827, B = 554205212434, arrivals 120/212. -/
theorem cell18_arrivals :
    iter 120 554205212434 = 1 ∧ iter 212 4987846911905 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 554205212434 ↔ P 4987846911905 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 211, value 2. -/
theorem cell18_meet : iter 211 554205212434 = iter 211 4987846911905 := by
  decide +kernel
/-- Cell 28 at j = 1835: u = 409824419 + 1835*452984832 = 831636991139, B = 479022906896146, arrivals 179/179. -/
theorem cell28_arrivals :
    iter 179 479022906896146 = 1 ∧ iter 179 4311206162065313 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 479022906896146 ↔ P 4311206162065313 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 41, value 253180526897. -/
theorem cell28_meet : iter 41 479022906896146 = iter 41 4311206162065313 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1835: [0, 2, 4, 8, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2114002 ≠ iter k 19026017 ∧
    iter k 8459794 ≠ iter k 76138145 ∧
    iter k 33833746 ≠ iter k 304503713 ∧
    iter k 541404946 ≠ iter k 4872644513 ∧
    iter k 277204987666 ≠ iter k 2494844888993 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell8_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1835
