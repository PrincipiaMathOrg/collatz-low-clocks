set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3708.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3708, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3708 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3708.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3708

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










/-- Cell 0 at j = 3708: u = 0 + 3708*2 = 7416, B = 4271698, arrivals 157/157. -/
theorem cell0_arrivals :
    iter 157 4271698 = 1 ∧ iter 157 38445281 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4271698 ↔ P 38445281 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 91, value 47. -/
theorem cell0_meet : iter 91 4271698 = iter 91 38445281 := by
  decide +kernel
/-- Cell 1 at j = 3708: u = 1 + 3708*4 = 14833, B = 8543890, arrivals 69/169. -/
theorem cell1_arrivals :
    iter 69 8543890 = 1 ∧ iter 169 76895009 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8543890 ↔ P 76895009 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 168, value 2. -/
theorem cell1_meet : iter 168 8543890 = iter 168 76895009 := by
  decide +kernel
/-- Cell 2 at j = 3708: u = 7 + 3708*8 = 29671, B = 17090578, arrivals 243/132. -/
theorem cell2_arrivals :
    iter 243 17090578 = 1 ∧ iter 132 153815201 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17090578 ↔ P 153815201 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17090578 ≠ iter k 153815201 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3708: u = 11 + 3708*16 = 59339, B = 34179346, arrivals 76/160. -/
theorem cell3_arrivals :
    iter 76 34179346 = 1 ∧ iter 160 307614113 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34179346 ↔ P 307614113 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 159, value 2. -/
theorem cell3_meet : iter 159 34179346 = iter 159 307614113 := by
  decide +kernel
/-- Cell 4 at j = 3708: u = 19 + 3708*32 = 118675, B = 68356882, arrivals 226/77. -/
theorem cell4_arrivals :
    iter 226 68356882 = 1 ∧ iter 77 615211937 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68356882 ↔ P 615211937 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 68356882 ≠ iter k 615211937 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3708: u = 3 + 3708*64 = 237315, B = 136693522, arrivals 181/162. -/
theorem cell5_arrivals :
    iter 181 136693522 = 1 ∧ iter 162 1230241697 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136693522 ↔ P 1230241697 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 136693522 ≠ iter k 1230241697 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3708: u = 99 + 3708*128 = 474723, B = 273440530, arrivals 158/158. -/
theorem cell6_arrivals :
    iter 158 273440530 = 1 ∧ iter 158 2460964769 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 273440530 ↔ P 2460964769 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 70, value 2815877. -/
theorem cell6_meet : iter 70 273440530 = iter 70 2460964769 := by
  decide +kernel
/-- Cell 7 at j = 3708: u = 35 + 3708*256 = 949283, B = 546787090, arrivals 164/164. -/
theorem cell7_arrivals :
    iter 164 546787090 = 1 ∧ iter 164 4921083809 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 546787090 ↔ P 4921083809 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 54740450. -/
theorem cell7_meet : iter 16 546787090 = iter 16 4921083809 := by
  decide +kernel
/-- Cell 8 at j = 3708: u = 419 + 3708*512 = 1898915, B = 1093775122, arrivals 165/138. -/
theorem cell8_arrivals :
    iter 165 1093775122 = 1 ∧ iter 138 9843976097 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1093775122 ↔ P 9843976097 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1093775122 ≠ iter k 9843976097 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3708: u = 675 + 3708*1024 = 3797667, B = 2187456274, arrivals 128/82. -/
theorem cell9_arrivals :
    iter 128 2187456274 = 1 ∧ iter 82 19687106465 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2187456274 ↔ P 19687106465 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 127, value 2. -/
theorem cell9_meet : iter 127 2187456274 = iter 127 19687106465 := by
  decide +kernel
/-- Cell 10 at j = 3708: u = 163 + 3708*2048 = 7594147, B = 4374228754, arrivals 78/178. -/
theorem cell10_arrivals :
    iter 78 4374228754 = 1 ∧ iter 178 39368058785 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4374228754 ↔ P 39368058785 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 177, value 2. -/
theorem cell10_meet : iter 177 4374228754 = iter 177 39368058785 := by
  decide +kernel
/-- Cell 11 at j = 3708: u = 1187 + 3708*4096 = 15189155, B = 8748953362, arrivals 168/168. -/
theorem cell11_arrivals :
    iter 168 8748953362 = 1 ∧ iter 168 78740580257 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8748953362 ↔ P 78740580257 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 54, value 411500. -/
theorem cell11_meet : iter 54 8748953362 = iter 54 78740580257 := by
  decide +kernel
/-- Cell 12 at j = 3708: u = 7331 + 3708*8192 = 30383267, B = 17500761874, arrivals 253/115. -/
theorem cell12_arrivals :
    iter 253 17500761874 = 1 ∧ iter 115 157506856865 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17500761874 ↔ P 157506856865 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 252, value 2. -/
theorem cell12_meet : iter 252 17500761874 = iter 252 157506856865 := by
  decide +kernel
/-- Cell 13 at j = 3708: u = 3235 + 3708*16384 = 60755107, B = 34994941714, arrivals 181/181. -/
theorem cell13_arrivals :
    iter 181 34994941714 = 1 ∧ iter 181 314954475425 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34994941714 ↔ P 314954475425 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 152, value 911. -/
theorem cell13_meet : iter 152 34994941714 = iter 152 314954475425 := by
  decide +kernel
/-- Cell 14 at j = 3708: u = 11427 + 3708*32768 = 121515171, B = 69992738578, arrivals 171/182. -/
theorem cell14_arrivals :
    iter 171 69992738578 = 1 ∧ iter 182 629934647201 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69992738578 ↔ P 629934647201 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 69992738578 ≠ iter k 629934647201 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3708: u = 27811 + 3708*131072 = 486042787, B = 279960645394, arrivals 116/116. -/
theorem cell16_arrivals :
    iter 116 279960645394 = 1 ∧ iter 116 2519645808545 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 279960645394 ↔ P 2519645808545 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 33, value 1402966190. -/
theorem cell16_meet : iter 33 279960645394 = iter 33 2519645808545 := by
  decide +kernel
/-- Cell 17 at j = 3708: u = 224419 + 3708*262144 = 972254371, B = 560018517778, arrivals 136/201. -/
theorem cell17_arrivals :
    iter 136 560018517778 = 1 ∧ iter 201 5040166660001 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 560018517778 ↔ P 5040166660001 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 560018517778 ≠ iter k 5040166660001 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3708: u = 93347 + 3708*524288 = 1944153251, B = 1119832272658, arrivals 194/156. -/
theorem cell18_arrivals :
    iter 194 1119832272658 = 1 ∧ iter 156 10078490453921 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1119832272658 ↔ P 10078490453921 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 193, value 2. -/
theorem cell18_meet : iter 193 1119832272658 = iter 193 10078490453921 := by
  decide +kernel
/-- Cell 28 at j = 3708: u = 409824419 + 3708*452984832 = 1680077581475, B = 967724686929682, arrivals 264/245. -/
theorem cell28_arrivals :
    iter 264 967724686929682 = 1 ∧ iter 245 8709522182367137 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 967724686929682 ↔ P 8709522182367137 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 967724686929682 ≠ iter k 8709522182367137 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 3708: [2, 4, 5, 8, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 17090578 ≠ iter k 153815201 ∧
    iter k 68356882 ≠ iter k 615211937 ∧
    iter k 136693522 ≠ iter k 1230241697 ∧
    iter k 1093775122 ≠ iter k 9843976097 ∧
    iter k 69992738578 ≠ iter k 629934647201 ∧
    iter k 560018517778 ≠ iter k 5040166660001 ∧
    iter k 967724686929682 ≠ iter k 8709522182367137 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3708
