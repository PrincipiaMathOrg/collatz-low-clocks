set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2201.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2201, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2201 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2201.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2201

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










/-- Cell 0 at j = 2201: u = 0 + 2201*2 = 4402, B = 2535634, arrivals 115/104. -/
theorem cell0_arrivals :
    iter 115 2535634 = 1 ∧ iter 104 22820705 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2535634 ↔ P 22820705 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2535634 ≠ iter k 22820705 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2201: u = 1 + 2201*4 = 8805, B = 5071762, arrivals 73/162. -/
theorem cell1_arrivals :
    iter 73 5071762 = 1 ∧ iter 162 45645857 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5071762 ↔ P 45645857 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5071762 ≠ iter k 45645857 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2201: u = 7 + 2201*8 = 17615, B = 10146322, arrivals 163/125. -/
theorem cell2_arrivals :
    iter 163 10146322 = 1 ∧ iter 125 91316897 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10146322 ↔ P 91316897 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 162, value 2. -/
theorem cell2_meet : iter 162 10146322 = iter 162 91316897 := by
  decide +kernel
/-- Cell 3 at j = 2201: u = 11 + 2201*16 = 35227, B = 20290834, arrivals 183/172. -/
theorem cell3_arrivals :
    iter 183 20290834 = 1 ∧ iter 172 182617505 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20290834 ↔ P 182617505 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 20290834 ≠ iter k 182617505 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2201: u = 19 + 2201*32 = 70451, B = 40579858, arrivals 76/203. -/
theorem cell4_arrivals :
    iter 76 40579858 = 1 ∧ iter 203 365218721 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40579858 ↔ P 365218721 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 40579858 ≠ iter k 365218721 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2201: u = 3 + 2201*64 = 140867, B = 81139474, arrivals 147/109. -/
theorem cell5_arrivals :
    iter 147 81139474 = 1 ∧ iter 109 730255265 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81139474 ↔ P 730255265 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 146, value 2. -/
theorem cell5_meet : iter 146 81139474 = iter 146 730255265 := by
  decide +kernel
/-- Cell 6 at j = 2201: u = 99 + 2201*128 = 281827, B = 162332434, arrivals 148/186. -/
theorem cell6_arrivals :
    iter 148 162332434 = 1 ∧ iter 186 1460991905 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 162332434 ↔ P 1460991905 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 185, value 2. -/
theorem cell6_meet : iter 185 162332434 = iter 185 1460991905 := by
  decide +kernel
/-- Cell 7 at j = 2201: u = 35 + 2201*256 = 563491, B = 324570898, arrivals 187/187. -/
theorem cell7_arrivals :
    iter 187 324570898 = 1 ∧ iter 187 2921138081 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 324570898 ↔ P 2921138081 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 48740609. -/
theorem cell7_meet : iter 17 324570898 = iter 17 2921138081 := by
  decide +kernel
/-- Cell 8 at j = 2201: u = 419 + 2201*512 = 1127331, B = 649342738, arrivals 150/180. -/
theorem cell8_arrivals :
    iter 150 649342738 = 1 ∧ iter 180 5844084641 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 649342738 ↔ P 5844084641 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 179, value 2. -/
theorem cell8_meet : iter 179 649342738 = iter 179 5844084641 := by
  decide +kernel
/-- Cell 9 at j = 2201: u = 675 + 2201*1024 = 2254499, B = 1298591506, arrivals 170/97. -/
theorem cell9_arrivals :
    iter 170 1298591506 = 1 ∧ iter 97 11687323553 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1298591506 ↔ P 11687323553 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1298591506 ≠ iter k 11687323553 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2201: u = 163 + 2201*2048 = 4507811, B = 2596499218, arrivals 171/171. -/
theorem cell10_arrivals :
    iter 171 2596499218 = 1 ∧ iter 171 23368492961 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2596499218 ↔ P 23368492961 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 70, value 110036. -/
theorem cell10_meet : iter 70 2596499218 = iter 70 23368492961 := by
  decide +kernel
/-- Cell 11 at j = 2201: u = 1187 + 2201*4096 = 9016483, B = 5193494290, arrivals 191/191. -/
theorem cell11_arrivals :
    iter 191 5193494290 = 1 ∧ iter 191 46741448609 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5193494290 ↔ P 46741448609 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 26, value 123383216. -/
theorem cell11_meet : iter 26 5193494290 = iter 26 46741448609 := by
  decide +kernel
/-- Cell 12 at j = 2201: u = 7331 + 2201*8192 = 18037923, B = 10389843730, arrivals 116/154. -/
theorem cell12_arrivals :
    iter 116 10389843730 = 1 ∧ iter 154 93508593569 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10389843730 ↔ P 93508593569 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 153, value 2. -/
theorem cell12_meet : iter 153 10389843730 = iter 153 93508593569 := by
  decide +kernel
/-- Cell 13 at j = 2201: u = 3235 + 2201*16384 = 36064419, B = 20773105426, arrivals 155/139. -/
theorem cell13_arrivals :
    iter 155 20773105426 = 1 ∧ iter 139 186957948833 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20773105426 ↔ P 186957948833 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 154, value 2. -/
theorem cell13_meet : iter 154 20773105426 = iter 154 186957948833 := by
  decide +kernel
/-- Cell 14 at j = 2201: u = 11427 + 2201*32768 = 72133795, B = 41549066002, arrivals 175/175. -/
theorem cell14_arrivals :
    iter 175 41549066002 = 1 ∧ iter 175 373941594017 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41549066002 ↔ P 373941594017 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 87, value 88139. -/
theorem cell14_meet : iter 87 41549066002 = iter 87 373941594017 := by
  decide +kernel
/-- Cell 16 at j = 2201: u = 27811 + 2201*131072 = 288517283, B = 166185955090, arrivals 196/196. -/
theorem cell16_arrivals :
    iter 196 166185955090 = 1 ∧ iter 196 1495673595809 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 166185955090 ↔ P 1495673595809 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 37, value 468454124. -/
theorem cell16_meet : iter 37 166185955090 = iter 37 1495673595809 := by
  decide +kernel
/-- Cell 17 at j = 2201: u = 224419 + 2201*262144 = 577203363, B = 332469137170, arrivals 178/186. -/
theorem cell17_arrivals :
    iter 178 332469137170 = 1 ∧ iter 186 2992222234529 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 332469137170 ↔ P 2992222234529 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 185, value 2. -/
theorem cell17_meet : iter 185 332469137170 = iter 185 2992222234529 := by
  decide +kernel
/-- Cell 18 at j = 2201: u = 93347 + 2201*524288 = 1154051235, B = 664733511442, arrivals 152/144. -/
theorem cell18_arrivals :
    iter 152 664733511442 = 1 ∧ iter 144 5982601602977 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 664733511442 ↔ P 5982601602977 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 151, value 2. -/
theorem cell18_meet : iter 151 664733511442 = iter 151 5982601602977 := by
  decide +kernel
/-- Cell 28 at j = 2201: u = 409824419 + 2201*452984832 = 997429439651, B = 574519357239058, arrivals 268/268. -/
theorem cell28_arrivals :
    iter 268 574519357239058 = 1 ∧ iter 268 5170674215151521 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 574519357239058 ↔ P 5170674215151521 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 36, value 119961984845. -/
theorem cell28_meet : iter 36 574519357239058 = iter 36 5170674215151521 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2201: [0, 1, 3, 4, 9]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2535634 ≠ iter k 22820705 ∧
    iter k 5071762 ≠ iter k 45645857 ∧
    iter k 20290834 ≠ iter k 182617505 ∧
    iter k 40579858 ≠ iter k 365218721 ∧
    iter k 1298591506 ≠ iter k 11687323553 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell9_never_meet k⟩

end GuardedOutstandingJ2201
