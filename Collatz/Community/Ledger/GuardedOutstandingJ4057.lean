set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4057.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4057, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4057 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4057.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4057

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










/-- Cell 0 at j = 4057: u = 0 + 4057*2 = 8114, B = 4673746, arrivals 165/146. -/
theorem cell0_arrivals :
    iter 165 4673746 = 1 ∧ iter 146 42063713 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4673746 ↔ P 42063713 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4673746 ≠ iter k 42063713 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4057: u = 1 + 4057*4 = 16229, B = 9347986, arrivals 90/147. -/
theorem cell1_arrivals :
    iter 90 9347986 = 1 ∧ iter 147 84131873 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9347986 ↔ P 84131873 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9347986 ≠ iter k 84131873 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4057: u = 7 + 4057*8 = 32463, B = 18698770, arrivals 148/105. -/
theorem cell2_arrivals :
    iter 148 18698770 = 1 ∧ iter 105 168288929 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18698770 ↔ P 168288929 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18698770 ≠ iter k 168288929 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4057: u = 11 + 4057*16 = 64923, B = 37395730, arrivals 122/122. -/
theorem cell3_arrivals :
    iter 122 37395730 = 1 ∧ iter 122 336561569 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37395730 ↔ P 336561569 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 29, value 8995256. -/
theorem cell3_meet : iter 29 37395730 = iter 29 336561569 := by
  decide +kernel
/-- Cell 4 at j = 4057: u = 19 + 4057*32 = 129843, B = 74789650, arrivals 123/123. -/
theorem cell4_arrivals :
    iter 123 74789650 = 1 ∧ iter 123 673106849 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74789650 ↔ P 673106849 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 29, value 5996693. -/
theorem cell4_meet : iter 29 74789650 = iter 29 673106849 := by
  decide +kernel
/-- Cell 5 at j = 4057: u = 3 + 4057*64 = 259651, B = 149559058, arrivals 124/108. -/
theorem cell5_arrivals :
    iter 124 149559058 = 1 ∧ iter 108 1346031521 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149559058 ↔ P 1346031521 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 123, value 2. -/
theorem cell5_meet : iter 123 149559058 = iter 123 1346031521 := by
  decide +kernel
/-- Cell 6 at j = 4057: u = 99 + 4057*128 = 519395, B = 299171602, arrivals 109/125. -/
theorem cell6_arrivals :
    iter 109 299171602 = 1 ∧ iter 125 2692544417 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 299171602 ↔ P 2692544417 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 124, value 2. -/
theorem cell6_meet : iter 124 299171602 = iter 124 2692544417 := by
  decide +kernel
/-- Cell 7 at j = 4057: u = 35 + 4057*256 = 1038627, B = 598249234, arrivals 172/172. -/
theorem cell7_arrivals :
    iter 172 598249234 = 1 ∧ iter 172 5384243105 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 598249234 ↔ P 5384243105 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 89838713. -/
theorem cell7_meet : iter 17 598249234 = iter 17 5384243105 := by
  decide +kernel
/-- Cell 8 at j = 4057: u = 419 + 4057*512 = 2077603, B = 1196699410, arrivals 154/116. -/
theorem cell8_arrivals :
    iter 154 1196699410 = 1 ∧ iter 116 10770294689 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1196699410 ↔ P 10770294689 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 153, value 2. -/
theorem cell8_meet : iter 153 1196699410 = iter 153 10770294689 := by
  decide +kernel
/-- Cell 9 at j = 4057: u = 675 + 4057*1024 = 4155043, B = 2393304850, arrivals 155/136. -/
theorem cell9_arrivals :
    iter 155 2393304850 = 1 ∧ iter 136 21539743649 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2393304850 ↔ P 21539743649 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2393304850 ≠ iter k 21539743649 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 4057: u = 163 + 4057*2048 = 8308899, B = 4785925906, arrivals 156/175. -/
theorem cell10_arrivals :
    iter 156 4785925906 = 1 ∧ iter 175 43073333153 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4785925906 ↔ P 43073333153 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4785925906 ≠ iter k 43073333153 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4057: u = 1187 + 4057*4096 = 16618659, B = 9572347666, arrivals 184/184. -/
theorem cell11_arrivals :
    iter 184 9572347666 = 1 ∧ iter 184 86151128993 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9572347666 ↔ P 86151128993 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 31, value 1726915889. -/
theorem cell11_meet : iter 31 9572347666 = iter 31 86151128993 := by
  decide +kernel
/-- Cell 12 at j = 4057: u = 7331 + 4057*8192 = 33242275, B = 19147550482, arrivals 185/120. -/
theorem cell12_arrivals :
    iter 185 19147550482 = 1 ∧ iter 120 172327954337 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19147550482 ↔ P 172327954337 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19147550482 ≠ iter k 172327954337 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4057: u = 3235 + 4057*16384 = 66473123, B = 38288518930, arrivals 159/186. -/
theorem cell13_arrivals :
    iter 159 38288518930 = 1 ∧ iter 186 344596670369 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38288518930 ↔ P 344596670369 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 38288518930 ≠ iter k 344596670369 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4057: u = 11427 + 4057*32768 = 132951203, B = 76579893010, arrivals 117/225. -/
theorem cell14_arrivals :
    iter 117 76579893010 = 1 ∧ iter 225 689219037089 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76579893010 ↔ P 689219037089 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 224, value 2. -/
theorem cell14_meet : iter 224 76579893010 = iter 224 689219037089 := by
  decide +kernel
/-- Cell 16 at j = 4057: u = 27811 + 4057*131072 = 531786915, B = 306309263122, arrivals 124/235. -/
theorem cell16_arrivals :
    iter 124 306309263122 = 1 ∧ iter 235 2756783368097 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 306309263122 ↔ P 2756783368097 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 306309263122 ≠ iter k 2756783368097 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4057: u = 224419 + 4057*262144 = 1063742627, B = 612715753234, arrivals 190/190. -/
theorem cell17_arrivals :
    iter 190 612715753234 = 1 ∧ iter 190 5514441779105 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 612715753234 ↔ P 5514441779105 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 180, value 11. -/
theorem cell17_meet : iter 180 612715753234 = iter 180 5514441779105 := by
  decide +kernel
/-- Cell 18 at j = 4057: u = 93347 + 4057*524288 = 2127129763, B = 1225226743570, arrivals 183/191. -/
theorem cell18_arrivals :
    iter 183 1225226743570 = 1 ∧ iter 191 11027040692129 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1225226743570 ↔ P 11027040692129 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 190, value 2. -/
theorem cell18_meet : iter 190 1225226743570 = iter 190 11027040692129 := by
  decide +kernel
/-- Cell 28 at j = 4057: u = 409824419 + 4057*452984832 = 1838169287843, B = 1058785509797650, arrivals 242/242. -/
theorem cell28_arrivals :
    iter 242 1058785509797650 = 1 ∧ iter 242 9529069588178849 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1058785509797650 ↔ P 9529069588178849 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 36, value 221078732474. -/
theorem cell28_meet : iter 36 1058785509797650 = iter 36 9529069588178849 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 4057: [0, 1, 2, 9, 10, 12, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4673746 ≠ iter k 42063713 ∧
    iter k 9347986 ≠ iter k 84131873 ∧
    iter k 18698770 ≠ iter k 168288929 ∧
    iter k 2393304850 ≠ iter k 21539743649 ∧
    iter k 4785925906 ≠ iter k 43073333153 ∧
    iter k 19147550482 ≠ iter k 172327954337 ∧
    iter k 38288518930 ≠ iter k 344596670369 ∧
    iter k 306309263122 ≠ iter k 2756783368097 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ4057
