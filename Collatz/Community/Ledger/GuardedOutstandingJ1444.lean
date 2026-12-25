set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1444.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1444, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1444 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1444.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1444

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










/-- Cell 0 at j = 1444: u = 0 + 1444*2 = 2888, B = 1663570, arrivals 135/230. -/
theorem cell0_arrivals :
    iter 135 1663570 = 1 ∧ iter 230 14972129 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1663570 ↔ P 14972129 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1663570 ≠ iter k 14972129 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1444: u = 1 + 1444*4 = 5777, B = 3327634, arrivals 90/182. -/
theorem cell1_arrivals :
    iter 90 3327634 = 1 ∧ iter 182 29948705 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3327634 ↔ P 29948705 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 181, value 2. -/
theorem cell1_meet : iter 181 3327634 = iter 181 29948705 := by
  decide +kernel
/-- Cell 2 at j = 1444: u = 7 + 1444*8 = 11559, B = 6658066, arrivals 110/137. -/
theorem cell2_arrivals :
    iter 110 6658066 = 1 ∧ iter 137 59922593 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6658066 ↔ P 59922593 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6658066 ≠ iter k 59922593 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1444: u = 11 + 1444*16 = 23115, B = 13314322, arrivals 165/95. -/
theorem cell3_arrivals :
    iter 165 13314322 = 1 ∧ iter 95 119828897 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13314322 ↔ P 119828897 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 164, value 2. -/
theorem cell3_meet : iter 164 13314322 = iter 164 119828897 := by
  decide +kernel
/-- Cell 4 at j = 1444: u = 19 + 1444*32 = 46227, B = 26626834, arrivals 139/139. -/
theorem cell4_arrivals :
    iter 139 26626834 = 1 ∧ iter 139 239641505 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26626834 ↔ P 239641505 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 31, value 177914. -/
theorem cell4_meet : iter 31 26626834 = iter 31 239641505 := by
  decide +kernel
/-- Cell 5 at j = 1444: u = 3 + 1444*64 = 92419, B = 53233426, arrivals 97/113. -/
theorem cell5_arrivals :
    iter 97 53233426 = 1 ∧ iter 113 479100833 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53233426 ↔ P 479100833 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 112, value 2. -/
theorem cell5_meet : iter 112 53233426 = iter 112 479100833 := by
  decide +kernel
/-- Cell 6 at j = 1444: u = 99 + 1444*128 = 184931, B = 106520338, arrivals 114/187. -/
theorem cell6_arrivals :
    iter 114 106520338 = 1 ∧ iter 187 958683041 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106520338 ↔ P 958683041 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 106520338 ≠ iter k 958683041 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1444: u = 35 + 1444*256 = 369699, B = 212946706, arrivals 142/142. -/
theorem cell7_arrivals :
    iter 142 212946706 = 1 ∧ iter 142 1916520353 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 212946706 ↔ P 1916520353 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 21318716. -/
theorem cell7_meet : iter 16 212946706 = iter 16 1916520353 := by
  decide +kernel
/-- Cell 8 at j = 1444: u = 419 + 1444*512 = 739747, B = 426094354, arrivals 100/189. -/
theorem cell8_arrivals :
    iter 100 426094354 = 1 ∧ iter 189 3834849185 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 426094354 ↔ P 3834849185 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 426094354 ≠ iter k 3834849185 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1444: u = 675 + 1444*1024 = 1479331, B = 852094738, arrivals 101/152. -/
theorem cell9_arrivals :
    iter 101 852094738 = 1 ∧ iter 152 7668852641 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 852094738 ↔ P 7668852641 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 852094738 ≠ iter k 7668852641 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1444: u = 163 + 1444*2048 = 2957475, B = 1703505682, arrivals 145/240. -/
theorem cell10_arrivals :
    iter 145 1703505682 = 1 ∧ iter 240 15331551137 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1703505682 ↔ P 15331551137 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1703505682 ≠ iter k 15331551137 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1444: u = 1187 + 1444*4096 = 5915811, B = 3407507218, arrivals 89/89. -/
theorem cell11_arrivals :
    iter 89 3407507218 = 1 ∧ iter 89 30667564961 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3407507218 ↔ P 30667564961 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 25, value 53968700. -/
theorem cell11_meet : iter 25 3407507218 = iter 25 30667564961 := by
  decide +kernel
/-- Cell 12 at j = 1444: u = 7331 + 1444*8192 = 11836579, B = 6817869586, arrivals 139/174. -/
theorem cell12_arrivals :
    iter 139 6817869586 = 1 ∧ iter 174 61360826273 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6817869586 ↔ P 61360826273 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6817869586 ≠ iter k 61360826273 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1444: u = 3235 + 1444*16384 = 23661731, B = 13629157138, arrivals 105/205. -/
theorem cell13_arrivals :
    iter 105 13629157138 = 1 ∧ iter 205 122662414241 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13629157138 ↔ P 122662414241 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 204, value 2. -/
theorem cell13_meet : iter 204 13629157138 = iter 204 122662414241 := by
  decide +kernel
/-- Cell 14 at j = 1444: u = 11427 + 1444*32768 = 47328419, B = 27261169426, arrivals 122/111. -/
theorem cell14_arrivals :
    iter 122 27261169426 = 1 ∧ iter 111 245350524833 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27261169426 ↔ P 245350524833 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 27261169426 ≠ iter k 245350524833 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1444: u = 27811 + 1444*131072 = 189295779, B = 109034368786, arrivals 159/124. -/
theorem cell16_arrivals :
    iter 159 109034368786 = 1 ∧ iter 124 981309319073 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109034368786 ↔ P 981309319073 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 109034368786 ≠ iter k 981309319073 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1444: u = 224419 + 1444*262144 = 378760355, B = 218165964562, arrivals 109/160. -/
theorem cell17_arrivals :
    iter 109 218165964562 = 1 ∧ iter 160 1963493681057 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 218165964562 ↔ P 1963493681057 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 218165964562 ≠ iter k 1963493681057 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1444: u = 93347 + 1444*524288 = 757165219, B = 436127166226, arrivals 172/172. -/
theorem cell18_arrivals :
    iter 172 436127166226 = 1 ∧ iter 172 3925144496033 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 436127166226 ↔ P 3925144496033 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 40, value 153672410. -/
theorem cell18_meet : iter 40 436127166226 = iter 40 3925144496033 := by
  decide +kernel
/-- Cell 28 at j = 1444: u = 409824419 + 1444*452984832 = 654519921827, B = 377003474972434, arrivals 166/185. -/
theorem cell28_arrivals :
    iter 166 377003474972434 = 1 ∧ iter 185 3393031274751905 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 377003474972434 ↔ P 3393031274751905 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 377003474972434 ≠ iter k 3393031274751905 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 1444: [0, 2, 6, 8, 9, 10, 12, 14, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1663570 ≠ iter k 14972129 ∧
    iter k 6658066 ≠ iter k 59922593 ∧
    iter k 106520338 ≠ iter k 958683041 ∧
    iter k 426094354 ≠ iter k 3834849185 ∧
    iter k 852094738 ≠ iter k 7668852641 ∧
    iter k 1703505682 ≠ iter k 15331551137 ∧
    iter k 6817869586 ≠ iter k 61360826273 ∧
    iter k 27261169426 ≠ iter k 245350524833 ∧
    iter k 109034368786 ≠ iter k 981309319073 ∧
    iter k 218165964562 ≠ iter k 1963493681057 ∧
    iter k 377003474972434 ≠ iter k 3393031274751905 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1444
