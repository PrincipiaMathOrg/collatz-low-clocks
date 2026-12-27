set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1559.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1559, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1559 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1559.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1559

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










/-- Cell 0 at j = 1559: u = 0 + 1559*2 = 3118, B = 1796050, arrivals 170/97. -/
theorem cell0_arrivals :
    iter 170 1796050 = 1 ∧ iter 97 16164449 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1796050 ↔ P 16164449 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1796050 ≠ iter k 16164449 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1559: u = 1 + 1559*4 = 6237, B = 3592594, arrivals 125/98. -/
theorem cell1_arrivals :
    iter 125 3592594 = 1 ∧ iter 98 32333345 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3592594 ↔ P 32333345 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3592594 ≠ iter k 32333345 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1559: u = 7 + 1559*8 = 12479, B = 7187986, arrivals 126/210. -/
theorem cell2_arrivals :
    iter 126 7187986 = 1 ∧ iter 210 64691873 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7187986 ↔ P 64691873 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 209, value 2. -/
theorem cell2_meet : iter 209 7187986 = iter 209 64691873 := by
  decide +kernel
/-- Cell 3 at j = 1559: u = 11 + 1559*16 = 24955, B = 14374162, arrivals 192/192. -/
theorem cell3_arrivals :
    iter 192 14374162 = 1 ∧ iter 192 129367457 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14374162 ↔ P 129367457 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 110, value 470. -/
theorem cell3_meet : iter 110 14374162 = iter 110 129367457 := by
  decide +kernel
/-- Cell 4 at j = 1559: u = 19 + 1559*32 = 49907, B = 28746514, arrivals 147/155. -/
theorem cell4_arrivals :
    iter 147 28746514 = 1 ∧ iter 155 258718625 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28746514 ↔ P 258718625 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 154, value 2. -/
theorem cell4_meet : iter 154 28746514 = iter 154 258718625 := by
  decide +kernel
/-- Cell 5 at j = 1559: u = 3 + 1559*64 = 99779, B = 57472786, arrivals 194/99. -/
theorem cell5_arrivals :
    iter 194 57472786 = 1 ∧ iter 99 517255073 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57472786 ↔ P 517255073 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 57472786 ≠ iter k 517255073 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1559: u = 99 + 1559*128 = 199651, B = 114999058, arrivals 100/195. -/
theorem cell6_arrivals :
    iter 100 114999058 = 1 ∧ iter 195 1034991521 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114999058 ↔ P 1034991521 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 114999058 ≠ iter k 1034991521 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1559: u = 35 + 1559*256 = 399139, B = 229904146, arrivals 185/177. -/
theorem cell7_arrivals :
    iter 185 229904146 = 1 ∧ iter 177 2069137313 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 229904146 ↔ P 2069137313 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 184, value 2. -/
theorem cell7_meet : iter 184 229904146 = iter 184 2069137313 := by
  decide +kernel
/-- Cell 8 at j = 1559: u = 419 + 1559*512 = 798627, B = 460009234, arrivals 151/132. -/
theorem cell8_arrivals :
    iter 151 460009234 = 1 ∧ iter 132 4140083105 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 460009234 ↔ P 4140083105 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 460009234 ≠ iter k 4140083105 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1559: u = 675 + 1559*1024 = 1597091, B = 919924498, arrivals 133/95. -/
theorem cell9_arrivals :
    iter 133 919924498 = 1 ∧ iter 95 8279320481 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 919924498 ↔ P 8279320481 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 132, value 2. -/
theorem cell9_meet : iter 132 919924498 = iter 132 8279320481 := by
  decide +kernel
/-- Cell 10 at j = 1559: u = 163 + 1559*2048 = 3192995, B = 1839165202, arrivals 161/134. -/
theorem cell10_arrivals :
    iter 161 1839165202 = 1 ∧ iter 134 16552486817 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1839165202 ↔ P 16552486817 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1839165202 ≠ iter k 16552486817 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1559: u = 1187 + 1559*4096 = 6386851, B = 3678826258, arrivals 219/200. -/
theorem cell11_arrivals :
    iter 219 3678826258 = 1 ∧ iter 200 33109436321 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3678826258 ↔ P 33109436321 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3678826258 ≠ iter k 33109436321 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1559: u = 7331 + 1559*8192 = 12778659, B = 7360507666, arrivals 155/285. -/
theorem cell12_arrivals :
    iter 155 7360507666 = 1 ∧ iter 285 66244568993 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7360507666 ↔ P 66244568993 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 284, value 2. -/
theorem cell12_meet : iter 284 7360507666 = iter 284 66244568993 := by
  decide +kernel
/-- Cell 13 at j = 1559: u = 3235 + 1559*16384 = 25545891, B = 14714433298, arrivals 191/159. -/
theorem cell13_arrivals :
    iter 191 14714433298 = 1 ∧ iter 159 132429899681 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14714433298 ↔ P 132429899681 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 190, value 2. -/
theorem cell13_meet : iter 190 14714433298 = iter 190 132429899681 := by
  decide +kernel
/-- Cell 14 at j = 1559: u = 11427 + 1559*32768 = 51096739, B = 29431721746, arrivals 176/184. -/
theorem cell14_arrivals :
    iter 176 29431721746 = 1 ∧ iter 184 264885495713 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29431721746 ↔ P 264885495713 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 183, value 2. -/
theorem cell14_meet : iter 183 29431721746 = iter 183 264885495713 := by
  decide +kernel
/-- Cell 16 at j = 1559: u = 27811 + 1559*131072 = 204369059, B = 117716578066, arrivals 159/162. -/
theorem cell16_arrivals :
    iter 159 117716578066 = 1 ∧ iter 162 1059449202593 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117716578066 ↔ P 1059449202593 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 117716578066 ≠ iter k 1059449202593 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1559: u = 224419 + 1559*262144 = 408906915, B = 235530383122, arrivals 141/149. -/
theorem cell17_arrivals :
    iter 141 235530383122 = 1 ∧ iter 149 2119773448097 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 235530383122 ↔ P 2119773448097 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 148, value 2. -/
theorem cell17_meet : iter 148 235530383122 = iter 148 2119773448097 := by
  decide +kernel
/-- Cell 18 at j = 1559: u = 93347 + 1559*524288 = 817458339, B = 470856003346, arrivals 169/142. -/
theorem cell18_arrivals :
    iter 169 470856003346 = 1 ∧ iter 142 4237704030113 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 470856003346 ↔ P 4237704030113 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 470856003346 ≠ iter k 4237704030113 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1559: u = 409824419 + 1559*452984832 = 706613177507, B = 407009190244114, arrivals 212/212. -/
theorem cell28_arrivals :
    iter 212 407009190244114 = 1 ∧ iter 212 3663082712197025 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 407009190244114 ↔ P 3663082712197025 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 38, value 63738884117. -/
theorem cell28_meet : iter 38 407009190244114 = iter 38 3663082712197025 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 1559: [0, 1, 5, 6, 8, 10, 11, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1796050 ≠ iter k 16164449 ∧
    iter k 3592594 ≠ iter k 32333345 ∧
    iter k 57472786 ≠ iter k 517255073 ∧
    iter k 114999058 ≠ iter k 1034991521 ∧
    iter k 460009234 ≠ iter k 4140083105 ∧
    iter k 1839165202 ≠ iter k 16552486817 ∧
    iter k 3678826258 ≠ iter k 33109436321 ∧
    iter k 117716578066 ≠ iter k 1059449202593 ∧
    iter k 470856003346 ≠ iter k 4237704030113 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1559
