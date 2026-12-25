set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1579.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1579, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1579 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1579.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1579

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










/-- Cell 0 at j = 1579: u = 0 + 1579*2 = 3158, B = 1819090, arrivals 151/113. -/
theorem cell0_arrivals :
    iter 151 1819090 = 1 ∧ iter 113 16371809 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1819090 ↔ P 16371809 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 150, value 2. -/
theorem cell0_meet : iter 150 1819090 = iter 150 16371809 := by
  decide +kernel
/-- Cell 1 at j = 1579: u = 1 + 1579*4 = 6317, B = 3638674, arrivals 76/133. -/
theorem cell1_arrivals :
    iter 76 3638674 = 1 ∧ iter 133 32748065 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3638674 ↔ P 32748065 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3638674 ≠ iter k 32748065 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1579: u = 7 + 1579*8 = 12639, B = 7280146, arrivals 153/153. -/
theorem cell2_arrivals :
    iter 153 7280146 = 1 ∧ iter 153 65521313 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7280146 ↔ P 65521313 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 61, value 17552. -/
theorem cell2_meet : iter 61 7280146 = iter 61 65521313 := by
  decide +kernel
/-- Cell 3 at j = 1579: u = 11 + 1579*16 = 25275, B = 14558482, arrivals 211/116. -/
theorem cell3_arrivals :
    iter 211 14558482 = 1 ∧ iter 116 131026337 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14558482 ↔ P 131026337 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 14558482 ≠ iter k 131026337 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1579: u = 19 + 1579*32 = 50547, B = 29115154, arrivals 79/155. -/
theorem cell4_arrivals :
    iter 79 29115154 = 1 ∧ iter 155 262036385 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29115154 ↔ P 262036385 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 154, value 2. -/
theorem cell4_meet : iter 154 29115154 = iter 154 262036385 := by
  decide +kernel
/-- Cell 5 at j = 1579: u = 3 + 1579*64 = 101059, B = 58210066, arrivals 118/175. -/
theorem cell5_arrivals :
    iter 118 58210066 = 1 ∧ iter 175 523890593 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58210066 ↔ P 523890593 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 58210066 ≠ iter k 523890593 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1579: u = 99 + 1579*128 = 202211, B = 116473618, arrivals 157/157. -/
theorem cell6_arrivals :
    iter 157 116473618 = 1 ∧ iter 157 1048262561 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116473618 ↔ P 1048262561 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 28, value 18677891. -/
theorem cell6_meet : iter 28 116473618 = iter 28 1048262561 := by
  decide +kernel
/-- Cell 7 at j = 1579: u = 35 + 1579*256 = 404259, B = 232853266, arrivals 158/158. -/
theorem cell7_arrivals :
    iter 158 232853266 = 1 ∧ iter 158 2095679393 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 232853266 ↔ P 2095679393 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 20, value 118015076. -/
theorem cell7_meet : iter 20 232853266 = iter 20 2095679393 := by
  decide +kernel
/-- Cell 8 at j = 1579: u = 419 + 1579*512 = 808867, B = 465907474, arrivals 140/159. -/
theorem cell8_arrivals :
    iter 140 465907474 = 1 ∧ iter 159 4193167265 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 465907474 ↔ P 4193167265 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 465907474 ≠ iter k 4193167265 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1579: u = 675 + 1579*1024 = 1617571, B = 931720978, arrivals 122/141. -/
theorem cell9_arrivals :
    iter 122 931720978 = 1 ∧ iter 141 8385488801 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 931720978 ↔ P 8385488801 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 931720978 ≠ iter k 8385488801 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1579: u = 163 + 1579*2048 = 3233955, B = 1862758162, arrivals 161/237. -/
theorem cell10_arrivals :
    iter 161 1862758162 = 1 ∧ iter 237 16764823457 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1862758162 ↔ P 16764823457 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 236, value 2. -/
theorem cell10_meet : iter 236 1862758162 = iter 236 16764823457 := by
  decide +kernel
/-- Cell 11 at j = 1579: u = 1187 + 1579*4096 = 6468771, B = 3726012178, arrivals 89/154. -/
theorem cell11_arrivals :
    iter 89 3726012178 = 1 ∧ iter 154 33534109601 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3726012178 ↔ P 33534109601 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3726012178 ≠ iter k 33534109601 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1579: u = 7331 + 1579*8192 = 12942499, B = 7454879506, arrivals 163/171. -/
theorem cell12_arrivals :
    iter 163 7454879506 = 1 ∧ iter 171 67093915553 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7454879506 ↔ P 67093915553 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 170, value 2. -/
theorem cell12_meet : iter 170 7454879506 = iter 170 67093915553 := by
  decide +kernel
/-- Cell 13 at j = 1579: u = 3235 + 1579*16384 = 25873571, B = 14903176978, arrivals 164/164. -/
theorem cell13_arrivals :
    iter 164 14903176978 = 1 ∧ iter 164 134128592801 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14903176978 ↔ P 134128592801 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 41, value 7876856. -/
theorem cell13_meet : iter 41 14903176978 = iter 41 134128592801 := by
  decide +kernel
/-- Cell 14 at j = 1579: u = 11427 + 1579*32768 = 51752099, B = 29809209106, arrivals 230/165. -/
theorem cell14_arrivals :
    iter 230 29809209106 = 1 ∧ iter 165 268282881953 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29809209106 ↔ P 268282881953 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 29809209106 ≠ iter k 268282881953 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1579: u = 27811 + 1579*131072 = 206990499, B = 119226527506, arrivals 159/167. -/
theorem cell16_arrivals :
    iter 159 119226527506 = 1 ∧ iter 167 1073038747553 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119226527506 ↔ P 1073038747553 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 166, value 2. -/
theorem cell16_meet : iter 166 119226527506 = iter 166 1073038747553 := by
  decide +kernel
/-- Cell 17 at j = 1579: u = 224419 + 1579*262144 = 414149795, B = 238550282002, arrivals 168/176. -/
theorem cell17_arrivals :
    iter 168 238550282002 = 1 ∧ iter 176 2146952538017 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 238550282002 ↔ P 2146952538017 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 175, value 2. -/
theorem cell17_meet : iter 175 238550282002 = iter 175 2146952538017 := by
  decide +kernel
/-- Cell 18 at j = 1579: u = 93347 + 1579*524288 = 827944099, B = 476895801106, arrivals 169/215. -/
theorem cell18_arrivals :
    iter 169 476895801106 = 1 ∧ iter 215 4292062209953 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 476895801106 ↔ P 4292062209953 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 214, value 2. -/
theorem cell18_meet : iter 214 476895801106 = iter 214 4292062209953 := by
  decide +kernel
/-- Cell 28 at j = 1579: u = 409824419 + 1579*452984832 = 715672874147, B = 412227575508754, arrivals 250/250. -/
theorem cell28_arrivals :
    iter 250 412227575508754 = 1 ∧ iter 250 3710048179578785 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 412227575508754 ↔ P 3710048179578785 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 173, value 33392. -/
theorem cell28_meet : iter 173 412227575508754 = iter 173 3710048179578785 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1579: [1, 3, 5, 8, 9, 11, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3638674 ≠ iter k 32748065 ∧
    iter k 14558482 ≠ iter k 131026337 ∧
    iter k 58210066 ≠ iter k 523890593 ∧
    iter k 465907474 ≠ iter k 4193167265 ∧
    iter k 931720978 ≠ iter k 8385488801 ∧
    iter k 3726012178 ≠ iter k 33534109601 ∧
    iter k 29809209106 ≠ iter k 268282881953 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell8_never_meet k, cell9_never_meet k, cell11_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ1579
