set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 153.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 153, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 153 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 153.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ153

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










/-- Cell 0 at j = 153: u = 0 + 153*2 = 306, B = 176338, arrivals 97/154. -/
theorem cell0_arrivals :
    iter 97 176338 = 1 ∧ iter 154 1587041 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 176338 ↔ P 1587041 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 176338 ≠ iter k 1587041 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 153: u = 1 + 153*4 = 613, B = 353170, arrivals 82/55. -/
theorem cell1_arrivals :
    iter 82 353170 = 1 ∧ iter 55 3178529 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 353170 ↔ P 3178529 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 353170 ≠ iter k 3178529 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 153: u = 7 + 153*8 = 1231, B = 709138, arrivals 37/213. -/
theorem cell2_arrivals :
    iter 37 709138 = 1 ∧ iter 213 6382241 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 709138 ↔ P 6382241 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 212, value 2. -/
theorem cell2_meet : iter 212 709138 = iter 212 6382241 := by
  decide +kernel
/-- Cell 3 at j = 153: u = 11 + 153*16 = 2459, B = 1416466, arrivals 157/73. -/
theorem cell3_arrivals :
    iter 157 1416466 = 1 ∧ iter 73 12748193 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1416466 ↔ P 12748193 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 156, value 2. -/
theorem cell3_meet : iter 156 1416466 = iter 156 12748193 := by
  decide +kernel
/-- Cell 4 at j = 153: u = 19 + 153*32 = 4915, B = 2831122, arrivals 177/139. -/
theorem cell4_arrivals :
    iter 177 2831122 = 1 ∧ iter 139 25480097 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2831122 ↔ P 25480097 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 176, value 2. -/
theorem cell4_meet : iter 176 2831122 = iter 176 25480097 := by
  decide +kernel
/-- Cell 5 at j = 153: u = 3 + 153*64 = 9795, B = 5642002, arrivals 121/113. -/
theorem cell5_arrivals :
    iter 121 5642002 = 1 ∧ iter 113 50778017 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5642002 ↔ P 50778017 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 120, value 2. -/
theorem cell5_meet : iter 120 5642002 = iter 120 50778017 := by
  decide +kernel
/-- Cell 6 at j = 153: u = 99 + 153*128 = 19683, B = 11337490, arrivals 160/76. -/
theorem cell6_arrivals :
    iter 160 11337490 = 1 ∧ iter 76 102037409 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11337490 ↔ P 102037409 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 159, value 2. -/
theorem cell6_meet : iter 159 11337490 = iter 159 102037409 := by
  decide +kernel
/-- Cell 7 at j = 153: u = 35 + 153*256 = 39203, B = 22581010, arrivals 134/134. -/
theorem cell7_arrivals :
    iter 134 22581010 = 1 ∧ iter 134 203229089 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22581010 ↔ P 203229089 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 3390977. -/
theorem cell7_meet : iter 17 22581010 = iter 17 203229089 := by
  decide +kernel
/-- Cell 8 at j = 153: u = 419 + 153*512 = 78755, B = 45362962, arrivals 238/135. -/
theorem cell8_arrivals :
    iter 238 45362962 = 1 ∧ iter 135 408266657 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45362962 ↔ P 408266657 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 45362962 ≠ iter k 408266657 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 153: u = 675 + 153*1024 = 157347, B = 90631954, arrivals 144/79. -/
theorem cell9_arrivals :
    iter 144 90631954 = 1 ∧ iter 79 815687585 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90631954 ↔ P 815687585 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 90631954 ≠ iter k 815687585 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 153: u = 163 + 153*2048 = 313507, B = 180580114, arrivals 137/164. -/
theorem cell10_arrivals :
    iter 137 180580114 = 1 ∧ iter 164 1625221025 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 180580114 ↔ P 1625221025 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 180580114 ≠ iter k 1625221025 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 153: u = 1187 + 153*4096 = 627875, B = 361656082, arrivals 111/111. -/
theorem cell11_arrivals :
    iter 111 361656082 = 1 ∧ iter 111 3254904737 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 361656082 ↔ P 3254904737 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 26, value 8591960. -/
theorem cell11_meet : iter 26 361656082 = iter 26 3254904737 := by
  decide +kernel
/-- Cell 12 at j = 153: u = 7331 + 153*8192 = 1260707, B = 726167314, arrivals 147/223. -/
theorem cell12_arrivals :
    iter 147 726167314 = 1 ∧ iter 223 6535505825 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 726167314 ↔ P 6535505825 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 222, value 2. -/
theorem cell12_meet : iter 222 726167314 = iter 222 6535505825 := by
  decide +kernel
/-- Cell 13 at j = 153: u = 3235 + 153*16384 = 2509987, B = 1445752594, arrivals 140/224. -/
theorem cell13_arrivals :
    iter 140 1445752594 = 1 ∧ iter 224 13011773345 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1445752594 ↔ P 13011773345 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 223, value 2. -/
theorem cell13_meet : iter 223 1445752594 = iter 223 13011773345 := by
  decide +kernel
/-- Cell 14 at j = 153: u = 11427 + 153*32768 = 5024931, B = 2894360338, arrivals 187/206. -/
theorem cell14_arrivals :
    iter 187 2894360338 = 1 ∧ iter 206 26049243041 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2894360338 ↔ P 26049243041 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 2894360338 ≠ iter k 26049243041 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 153: u = 27811 + 153*131072 = 20081827, B = 11567132434, arrivals 235/116. -/
theorem cell16_arrivals :
    iter 235 11567132434 = 1 ∧ iter 116 104104191905 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11567132434 ↔ P 104104191905 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 11567132434 ≠ iter k 104104191905 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 153: u = 224419 + 153*262144 = 40332451, B = 23231491858, arrivals 171/144. -/
theorem cell17_arrivals :
    iter 171 23231491858 = 1 ∧ iter 144 209083426721 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23231491858 ↔ P 209083426721 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 23231491858 ≠ iter k 209083426721 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 153: u = 93347 + 153*524288 = 80309411, B = 46258220818, arrivals 145/172. -/
theorem cell18_arrivals :
    iter 145 46258220818 = 1 ∧ iter 172 416323987361 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46258220818 ↔ P 416323987361 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 46258220818 ≠ iter k 416323987361 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 153: u = 409824419 + 153*452984832 = 69716503715, B = 40156706139922, arrivals 120/120. -/
theorem cell28_arrivals :
    iter 120 40156706139922 = 1 ∧ iter 120 361410355259297 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40156706139922 ↔ P 361410355259297 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 36, value 8384884013. -/
theorem cell28_meet : iter 36 40156706139922 = iter 36 361410355259297 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 153: [0, 1, 8, 9, 10, 14, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 176338 ≠ iter k 1587041 ∧
    iter k 353170 ≠ iter k 3178529 ∧
    iter k 45362962 ≠ iter k 408266657 ∧
    iter k 90631954 ≠ iter k 815687585 ∧
    iter k 180580114 ≠ iter k 1625221025 ∧
    iter k 2894360338 ≠ iter k 26049243041 ∧
    iter k 11567132434 ≠ iter k 104104191905 ∧
    iter k 23231491858 ≠ iter k 209083426721 ∧
    iter k 46258220818 ≠ iter k 416323987361 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ153
