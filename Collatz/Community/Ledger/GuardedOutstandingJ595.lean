set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 595.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 595, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 595 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 595.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ595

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










/-- Cell 0 at j = 595: u = 0 + 595*2 = 1190, B = 685522, arrivals 64/129. -/
theorem cell0_arrivals :
    iter 64 685522 = 1 ∧ iter 129 6169697 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 685522 ↔ P 6169697 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 685522 ≠ iter k 6169697 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 595: u = 1 + 595*4 = 2381, B = 1371538, arrivals 73/57. -/
theorem cell1_arrivals :
    iter 73 1371538 = 1 ∧ iter 57 12343841 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1371538 ↔ P 12343841 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 72, value 2. -/
theorem cell1_meet : iter 72 1371538 = iter 72 12343841 := by
  decide +kernel
/-- Cell 2 at j = 595: u = 7 + 595*8 = 4767, B = 2745874, arrivals 131/150. -/
theorem cell2_arrivals :
    iter 131 2745874 = 1 ∧ iter 150 24712865 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2745874 ↔ P 24712865 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2745874 ≠ iter k 24712865 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 595: u = 11 + 595*16 = 9531, B = 5489938, arrivals 151/151. -/
theorem cell3_arrivals :
    iter 151 5489938 = 1 ∧ iter 151 49409441 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5489938 ↔ P 49409441 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 145, value 20. -/
theorem cell3_meet : iter 145 5489938 = iter 145 49409441 := by
  decide +kernel
/-- Cell 4 at j = 595: u = 19 + 595*32 = 19059, B = 10978066, arrivals 114/60. -/
theorem cell4_arrivals :
    iter 114 10978066 = 1 ∧ iter 60 98802593 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10978066 ↔ P 98802593 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 113, value 2. -/
theorem cell4_meet : iter 113 10978066 = iter 113 98802593 := by
  decide +kernel
/-- Cell 5 at j = 595: u = 3 + 595*64 = 38083, B = 21935890, arrivals 99/153. -/
theorem cell5_arrivals :
    iter 99 21935890 = 1 ∧ iter 153 197423009 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21935890 ↔ P 197423009 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 152, value 2. -/
theorem cell5_meet : iter 152 21935890 = iter 152 197423009 := by
  decide +kernel
/-- Cell 6 at j = 595: u = 99 + 595*128 = 76259, B = 43925266, arrivals 162/173. -/
theorem cell6_arrivals :
    iter 162 43925266 = 1 ∧ iter 173 395327393 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43925266 ↔ P 395327393 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 43925266 ≠ iter k 395327393 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 595: u = 35 + 595*256 = 152355, B = 87756562, arrivals 71/71. -/
theorem cell7_arrivals :
    iter 71 87756562 = 1 ∧ iter 71 789809057 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87756562 ↔ P 789809057 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 29651285. -/
theorem cell7_meet : iter 19 87756562 = iter 19 789809057 := by
  decide +kernel
/-- Cell 8 at j = 595: u = 419 + 595*512 = 305059, B = 175714066, arrivals 110/137. -/
theorem cell8_arrivals :
    iter 110 175714066 = 1 ∧ iter 137 1581426593 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 175714066 ↔ P 1581426593 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 175714066 ≠ iter k 1581426593 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 595: u = 675 + 595*1024 = 609955, B = 351334162, arrivals 157/138. -/
theorem cell9_arrivals :
    iter 157 351334162 = 1 ∧ iter 138 3162007457 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 351334162 ↔ P 3162007457 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 351334162 ≠ iter k 3162007457 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 595: u = 163 + 595*2048 = 1218723, B = 701984530, arrivals 166/166. -/
theorem cell10_arrivals :
    iter 166 701984530 = 1 ∧ iter 166 6317860769 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 701984530 ↔ P 6317860769 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 44, value 46379. -/
theorem cell10_meet : iter 44 701984530 = iter 44 6317860769 := by
  decide +kernel
/-- Cell 11 at j = 595: u = 1187 + 595*4096 = 2438307, B = 1404464914, arrivals 178/205. -/
theorem cell11_arrivals :
    iter 178 1404464914 = 1 ∧ iter 205 12640184225 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1404464914 ↔ P 12640184225 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1404464914 ≠ iter k 12640184225 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 595: u = 7331 + 595*8192 = 4881571, B = 2811784978, arrivals 141/179. -/
theorem cell12_arrivals :
    iter 141 2811784978 = 1 ∧ iter 179 25306064801 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2811784978 ↔ P 25306064801 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 178, value 2. -/
theorem cell12_meet : iter 178 2811784978 = iter 178 25306064801 := by
  decide +kernel
/-- Cell 13 at j = 595: u = 3235 + 595*16384 = 9751715, B = 5616987922, arrivals 142/169. -/
theorem cell13_arrivals :
    iter 142 5616987922 = 1 ∧ iter 169 50552891297 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5616987922 ↔ P 50552891297 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 5616987922 ≠ iter k 50552891297 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 595: u = 11427 + 595*32768 = 19508387, B = 11236830994, arrivals 181/162. -/
theorem cell14_arrivals :
    iter 181 11236830994 = 1 ∧ iter 162 101131478945 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11236830994 ↔ P 101131478945 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 11236830994 ≠ iter k 101131478945 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 595: u = 27811 + 595*131072 = 78015651, B = 44937015058, arrivals 110/110. -/
theorem cell16_arrivals :
    iter 110 44937015058 = 1 ∧ iter 110 404433135521 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44937015058 ↔ P 404433135521 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 200171351. -/
theorem cell16_meet : iter 30 44937015058 = iter 30 404433135521 := by
  decide +kernel
/-- Cell 17 at j = 595: u = 224419 + 595*262144 = 156200099, B = 89971257106, arrivals 165/230. -/
theorem cell17_arrivals :
    iter 165 89971257106 = 1 ∧ iter 230 809741313953 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89971257106 ↔ P 809741313953 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 89971257106 ≠ iter k 809741313953 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 595: u = 93347 + 595*524288 = 312044707, B = 179737751314, arrivals 109/166. -/
theorem cell18_arrivals :
    iter 109 179737751314 = 1 ∧ iter 166 1617639761825 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 179737751314 ↔ P 1617639761825 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 179737751314 ≠ iter k 1617639761825 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 595: u = 409824419 + 595*452984832 = 269935799459, B = 155483020488466, arrivals 217/236. -/
theorem cell28_arrivals :
    iter 217 155483020488466 = 1 ∧ iter 236 1399347184396193 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 155483020488466 ↔ P 1399347184396193 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 155483020488466 ≠ iter k 1399347184396193 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 595: [0, 2, 6, 8, 9, 11, 13, 14, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 685522 ≠ iter k 6169697 ∧
    iter k 2745874 ≠ iter k 24712865 ∧
    iter k 43925266 ≠ iter k 395327393 ∧
    iter k 175714066 ≠ iter k 1581426593 ∧
    iter k 351334162 ≠ iter k 3162007457 ∧
    iter k 1404464914 ≠ iter k 12640184225 ∧
    iter k 5616987922 ≠ iter k 50552891297 ∧
    iter k 11236830994 ≠ iter k 101131478945 ∧
    iter k 89971257106 ≠ iter k 809741313953 ∧
    iter k 179737751314 ≠ iter k 1617639761825 ∧
    iter k 155483020488466 ≠ iter k 1399347184396193 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ595
