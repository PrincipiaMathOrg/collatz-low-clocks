set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 932.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 932, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 932 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 932.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ932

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










/-- Cell 0 at j = 932: u = 0 + 932*2 = 1864, B = 1073746, arrivals 109/136. -/
theorem cell0_arrivals :
    iter 109 1073746 = 1 ∧ iter 136 9663713 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1073746 ↔ P 9663713 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1073746 ≠ iter k 9663713 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 932: u = 1 + 932*4 = 3729, B = 2147986, arrivals 80/99. -/
theorem cell1_arrivals :
    iter 80 2147986 = 1 ∧ iter 99 19331873 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2147986 ↔ P 19331873 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2147986 ≠ iter k 19331873 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 932: u = 7 + 932*8 = 7463, B = 4298770, arrivals 103/130. -/
theorem cell2_arrivals :
    iter 103 4298770 = 1 ∧ iter 130 38688929 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4298770 ↔ P 38688929 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4298770 ≠ iter k 38688929 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 932: u = 11 + 932*16 = 14923, B = 8595730, arrivals 196/223. -/
theorem cell3_arrivals :
    iter 196 8595730 = 1 ∧ iter 223 77361569 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8595730 ↔ P 77361569 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 8595730 ≠ iter k 77361569 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 932: u = 19 + 932*32 = 29843, B = 17189650, arrivals 102/102. -/
theorem cell4_arrivals :
    iter 102 17189650 = 1 ∧ iter 102 154706849 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17189650 ↔ P 154706849 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 26, value 136127. -/
theorem cell4_meet : iter 26 17189650 = iter 26 154706849 := by
  decide +kernel
/-- Cell 5 at j = 932: u = 3 + 932*64 = 59651, B = 34359058, arrivals 106/87. -/
theorem cell5_arrivals :
    iter 106 34359058 = 1 ∧ iter 87 309231521 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34359058 ↔ P 309231521 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 34359058 ≠ iter k 309231521 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 932: u = 99 + 932*128 = 119395, B = 68771602, arrivals 161/161. -/
theorem cell6_arrivals :
    iter 161 68771602 = 1 ∧ iter 161 618944417 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68771602 ↔ P 618944417 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 29, value 1838054. -/
theorem cell6_meet : iter 29 68771602 = iter 29 618944417 := by
  decide +kernel
/-- Cell 7 at j = 932: u = 35 + 932*256 = 238627, B = 137449234, arrivals 108/108. -/
theorem cell7_arrivals :
    iter 108 137449234 = 1 ∧ iter 108 1237043105 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137449234 ↔ P 1237043105 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 13760444. -/
theorem cell7_meet : iter 16 137449234 = iter 16 1237043105 := by
  decide +kernel
/-- Cell 8 at j = 932: u = 419 + 932*512 = 477603, B = 275099410, arrivals 144/163. -/
theorem cell8_arrivals :
    iter 144 275099410 = 1 ∧ iter 163 2475894689 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 275099410 ↔ P 2475894689 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 275099410 ≠ iter k 2475894689 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 932: u = 675 + 932*1024 = 955043, B = 550104850, arrivals 145/202. -/
theorem cell9_arrivals :
    iter 145 550104850 = 1 ∧ iter 202 4950943649 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 550104850 ↔ P 4950943649 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 550104850 ≠ iter k 4950943649 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 932: u = 163 + 932*2048 = 1908899, B = 1099525906, arrivals 92/146. -/
theorem cell10_arrivals :
    iter 92 1099525906 = 1 ∧ iter 146 9895733153 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1099525906 ↔ P 9895733153 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 145, value 2. -/
theorem cell10_meet : iter 145 1099525906 = iter 145 9895733153 := by
  decide +kernel
/-- Cell 11 at j = 932: u = 1187 + 932*4096 = 3818659, B = 2199547666, arrivals 109/109. -/
theorem cell11_arrivals :
    iter 109 2199547666 = 1 ∧ iter 109 19795928993 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2199547666 ↔ P 19795928993 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 25, value 34836824. -/
theorem cell11_meet : iter 25 2199547666 = iter 25 19795928993 := by
  decide +kernel
/-- Cell 12 at j = 932: u = 7331 + 932*8192 = 7642275, B = 4401950482, arrivals 175/186. -/
theorem cell12_arrivals :
    iter 175 4401950482 = 1 ∧ iter 186 39617554337 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4401950482 ↔ P 39617554337 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4401950482 ≠ iter k 39617554337 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 932: u = 3235 + 932*16384 = 15273123, B = 8797318930, arrivals 168/214. -/
theorem cell13_arrivals :
    iter 168 8797318930 = 1 ∧ iter 214 79175870369 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8797318930 ↔ P 79175870369 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 213, value 2. -/
theorem cell13_meet : iter 213 8797318930 = iter 213 79175870369 := by
  decide +kernel
/-- Cell 14 at j = 932: u = 11427 + 932*32768 = 30551203, B = 17597493010, arrivals 299/177. -/
theorem cell14_arrivals :
    iter 299 17597493010 = 1 ∧ iter 177 158377437089 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17597493010 ↔ P 158377437089 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 298, value 2. -/
theorem cell14_meet : iter 298 17597493010 = iter 298 158377437089 := by
  decide +kernel
/-- Cell 16 at j = 932: u = 27811 + 932*131072 = 122186915, B = 70379663122, arrivals 339/217. -/
theorem cell16_arrivals :
    iter 339 70379663122 = 1 ∧ iter 217 633416968097 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70379663122 ↔ P 633416968097 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 338, value 2. -/
theorem cell16_meet : iter 338 70379663122 = iter 338 633416968097 := by
  decide +kernel
/-- Cell 17 at j = 932: u = 224419 + 932*262144 = 244542627, B = 140856553234, arrivals 153/115. -/
theorem cell17_arrivals :
    iter 153 140856553234 = 1 ∧ iter 115 1267708979105 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140856553234 ↔ P 1267708979105 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 152, value 2. -/
theorem cell17_meet : iter 152 140856553234 = iter 152 1267708979105 := by
  decide +kernel
/-- Cell 18 at j = 932: u = 93347 + 932*524288 = 488729763, B = 281508343570, arrivals 181/181. -/
theorem cell18_arrivals :
    iter 181 281508343570 = 1 ∧ iter 181 2533575092129 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 281508343570 ↔ P 2533575092129 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 122, value 6734. -/
theorem cell18_meet : iter 122 281508343570 = iter 122 2533575092129 := by
  decide +kernel
/-- Cell 28 at j = 932: u = 409824419 + 932*452984832 = 422591687843, B = 243412812197650, arrivals 197/197. -/
theorem cell28_arrivals :
    iter 197 243412812197650 = 1 ∧ iter 197 2190715309778849 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 243412812197650 ↔ P 2190715309778849 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 47, value 162825528404. -/
theorem cell28_meet : iter 47 243412812197650 = iter 47 2190715309778849 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 932: [0, 1, 2, 3, 5, 8, 9, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1073746 ≠ iter k 9663713 ∧
    iter k 2147986 ≠ iter k 19331873 ∧
    iter k 4298770 ≠ iter k 38688929 ∧
    iter k 8595730 ≠ iter k 77361569 ∧
    iter k 34359058 ≠ iter k 309231521 ∧
    iter k 275099410 ≠ iter k 2475894689 ∧
    iter k 550104850 ≠ iter k 4950943649 ∧
    iter k 4401950482 ≠ iter k 39617554337 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell8_never_meet k, cell9_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ932
