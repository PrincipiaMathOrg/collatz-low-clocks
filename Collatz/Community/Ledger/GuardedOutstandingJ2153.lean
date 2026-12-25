set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2153.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2153, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2153 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2153.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2153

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










/-- Cell 0 at j = 2153: u = 0 + 2153*2 = 4306, B = 2480338, arrivals 99/99. -/
theorem cell0_arrivals :
    iter 99 2480338 = 1 ∧ iter 99 22323041 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2480338 ↔ P 22323041 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 74, value 4790. -/
theorem cell0_meet : iter 74 2480338 = iter 74 22323041 := by
  decide +kernel
/-- Cell 1 at j = 2153: u = 1 + 2153*4 = 8613, B = 4961170, arrivals 154/78. -/
theorem cell1_arrivals :
    iter 154 4961170 = 1 ∧ iter 78 44650529 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4961170 ↔ P 44650529 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 153, value 2. -/
theorem cell1_meet : iter 153 4961170 = iter 153 44650529 := by
  decide +kernel
/-- Cell 2 at j = 2153: u = 7 + 2153*8 = 17231, B = 9925138, arrivals 98/98. -/
theorem cell2_arrivals :
    iter 98 9925138 = 1 ∧ iter 98 89326241 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9925138 ↔ P 89326241 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 46, value 39836. -/
theorem cell2_meet : iter 46 9925138 = iter 46 89326241 := by
  decide +kernel
/-- Cell 3 at j = 2153: u = 11 + 2153*16 = 34459, B = 19848466, arrivals 110/175. -/
theorem cell3_arrivals :
    iter 110 19848466 = 1 ∧ iter 175 178636193 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19848466 ↔ P 178636193 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 19848466 ≠ iter k 178636193 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2153: u = 19 + 2153*32 = 68915, B = 39695122, arrivals 130/130. -/
theorem cell4_arrivals :
    iter 130 39695122 = 1 ∧ iter 130 357256097 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39695122 ↔ P 357256097 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 39, value 755291. -/
theorem cell4_meet : iter 39 39695122 = iter 39 357256097 := by
  decide +kernel
/-- Cell 5 at j = 2153: u = 3 + 2153*64 = 137795, B = 79370002, arrivals 104/139. -/
theorem cell5_arrivals :
    iter 104 79370002 = 1 ∧ iter 139 714330017 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79370002 ↔ P 714330017 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 79370002 ≠ iter k 714330017 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2153: u = 99 + 2153*128 = 275683, B = 158793490, arrivals 159/159. -/
theorem cell6_arrivals :
    iter 159 158793490 = 1 ∧ iter 159 1429141409 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 158793490 ↔ P 1429141409 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 24, value 135809966. -/
theorem cell6_meet : iter 24 158793490 = iter 24 1429141409 := by
  decide +kernel
/-- Cell 7 at j = 2153: u = 35 + 2153*256 = 551203, B = 317493010, arrivals 103/103. -/
theorem cell7_arrivals :
    iter 103 317493010 = 1 ∧ iter 103 2857437089 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 317493010 ↔ P 2857437089 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 47677727. -/
theorem cell7_meet : iter 17 317493010 = iter 17 2857437089 := by
  decide +kernel
/-- Cell 8 at j = 2153: u = 419 + 2153*512 = 1102755, B = 635186962, arrivals 188/188. -/
theorem cell8_arrivals :
    iter 188 635186962 = 1 ∧ iter 188 5716682657 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 635186962 ↔ P 5716682657 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 35769611. -/
theorem cell8_meet : iter 20 635186962 = iter 20 5716682657 := by
  decide +kernel
/-- Cell 9 at j = 2153: u = 675 + 2153*1024 = 2205347, B = 1270279954, arrivals 116/116. -/
theorem cell9_arrivals :
    iter 116 1270279954 = 1 ∧ iter 116 11432519585 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1270279954 ↔ P 11432519585 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 35766965. -/
theorem cell9_meet : iter 21 1270279954 = iter 21 11432519585 := by
  decide +kernel
/-- Cell 10 at j = 2153: u = 163 + 2153*2048 = 4409507, B = 2539876114, arrivals 109/109. -/
theorem cell10_arrivals :
    iter 109 2539876114 = 1 ∧ iter 109 22858885025 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2539876114 ↔ P 22858885025 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 80, value 25544. -/
theorem cell10_meet : iter 80 2539876114 = iter 80 22858885025 := by
  decide +kernel
/-- Cell 11 at j = 2153: u = 1187 + 2153*4096 = 8819875, B = 5080248082, arrivals 145/110. -/
theorem cell11_arrivals :
    iter 145 5080248082 = 1 ∧ iter 110 45722232737 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5080248082 ↔ P 45722232737 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5080248082 ≠ iter k 45722232737 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2153: u = 7331 + 2153*8192 = 17644707, B = 10163351314, arrivals 111/111. -/
theorem cell12_arrivals :
    iter 111 10163351314 = 1 ∧ iter 111 91470161825 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10163351314 ↔ P 91470161825 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 62, value 4083734. -/
theorem cell12_meet : iter 62 10163351314 = iter 62 91470161825 := by
  decide +kernel
/-- Cell 13 at j = 2153: u = 3235 + 2153*16384 = 35277987, B = 20320120594, arrivals 166/109. -/
theorem cell13_arrivals :
    iter 166 20320120594 = 1 ∧ iter 109 182881085345 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20320120594 ↔ P 182881085345 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 20320120594 ≠ iter k 182881085345 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2153: u = 11427 + 2153*32768 = 70560931, B = 40643096338, arrivals 110/140. -/
theorem cell14_arrivals :
    iter 110 40643096338 = 1 ∧ iter 140 365787867041 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40643096338 ↔ P 365787867041 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 139, value 2. -/
theorem cell14_meet : iter 139 40643096338 = iter 139 365787867041 := by
  decide +kernel
/-- Cell 16 at j = 2153: u = 27811 + 2153*131072 = 282225827, B = 162562076434, arrivals 169/177. -/
theorem cell16_arrivals :
    iter 169 162562076434 = 1 ∧ iter 177 1463058687905 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 162562076434 ↔ P 1463058687905 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 176, value 2. -/
theorem cell16_meet : iter 176 162562076434 = iter 176 1463058687905 := by
  decide +kernel
/-- Cell 17 at j = 2153: u = 224419 + 2153*262144 = 564620451, B = 325221379858, arrivals 170/170. -/
theorem cell17_arrivals :
    iter 170 325221379858 = 1 ∧ iter 170 2926992418721 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 325221379858 ↔ P 2926992418721 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 43, value 128918243. -/
theorem cell17_meet : iter 43 325221379858 = iter 43 2926992418721 := by
  decide +kernel
/-- Cell 18 at j = 2153: u = 93347 + 2153*524288 = 1128885411, B = 650237996818, arrivals 117/117. -/
theorem cell18_arrivals :
    iter 117 650237996818 = 1 ∧ iter 117 5852141971361 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 650237996818 ↔ P 5852141971361 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 87, value 17030. -/
theorem cell18_meet : iter 87 650237996818 = iter 87 5852141971361 := by
  decide +kernel
/-- Cell 28 at j = 2153: u = 409824419 + 2153*452984832 = 975686167715, B = 561995232603922, arrivals 306/119. -/
theorem cell28_arrivals :
    iter 306 561995232603922 = 1 ∧ iter 119 5057957093435297 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 561995232603922 ↔ P 5057957093435297 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 561995232603922 ≠ iter k 5057957093435297 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 2153: [3, 5, 11, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 19848466 ≠ iter k 178636193 ∧
    iter k 79370002 ≠ iter k 714330017 ∧
    iter k 5080248082 ≠ iter k 45722232737 ∧
    iter k 20320120594 ≠ iter k 182881085345 ∧
    iter k 561995232603922 ≠ iter k 5057957093435297 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell11_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2153
