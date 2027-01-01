set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3182.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3182, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3182 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3182.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3182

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










/-- Cell 0 at j = 3182: u = 0 + 3182*2 = 6364, B = 3665746, arrivals 76/114. -/
theorem cell0_arrivals :
    iter 76 3665746 = 1 ∧ iter 114 32991713 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3665746 ↔ P 32991713 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 113, value 2. -/
theorem cell0_meet : iter 113 3665746 = iter 113 32991713 := by
  decide +kernel
/-- Cell 1 at j = 3182: u = 1 + 3182*4 = 12729, B = 7331986, arrivals 77/45. -/
theorem cell1_arrivals :
    iter 77 7331986 = 1 ∧ iter 45 65987873 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7331986 ↔ P 65987873 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 76, value 2. -/
theorem cell1_meet : iter 76 7331986 = iter 76 65987873 := by
  decide +kernel
/-- Cell 2 at j = 3182: u = 7 + 3182*8 = 25463, B = 14666770, arrivals 173/116. -/
theorem cell2_arrivals :
    iter 173 14666770 = 1 ∧ iter 116 132000929 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14666770 ↔ P 132000929 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14666770 ≠ iter k 132000929 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3182: u = 11 + 3182*16 = 50923, B = 29331730, arrivals 163/163. -/
theorem cell3_arrivals :
    iter 163 29331730 = 1 ∧ iter 163 263985569 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29331730 ↔ P 263985569 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 25, value 4181051. -/
theorem cell3_meet : iter 25 29331730 = iter 25 263985569 := by
  decide +kernel
/-- Cell 4 at j = 3182: u = 19 + 3182*32 = 101843, B = 58661650, arrivals 156/129. -/
theorem cell4_arrivals :
    iter 156 58661650 = 1 ∧ iter 129 527954849 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58661650 ↔ P 527954849 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 58661650 ≠ iter k 527954849 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3182: u = 3 + 3182*64 = 203651, B = 117303058, arrivals 119/157. -/
theorem cell5_arrivals :
    iter 119 117303058 = 1 ∧ iter 157 1055727521 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117303058 ↔ P 1055727521 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 156, value 2. -/
theorem cell5_meet : iter 156 117303058 = iter 156 1055727521 := by
  decide +kernel
/-- Cell 6 at j = 3182: u = 99 + 3182*128 = 407395, B = 234659602, arrivals 166/150. -/
theorem cell6_arrivals :
    iter 166 234659602 = 1 ∧ iter 150 2111936417 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 234659602 ↔ P 2111936417 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 165, value 2. -/
theorem cell6_meet : iter 165 234659602 = iter 165 2111936417 := by
  decide +kernel
/-- Cell 7 at j = 3182: u = 35 + 3182*256 = 814627, B = 469225234, arrivals 151/121. -/
theorem cell7_arrivals :
    iter 151 469225234 = 1 ∧ iter 121 4223027105 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 469225234 ↔ P 4223027105 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 150, value 2. -/
theorem cell7_meet : iter 150 469225234 = iter 150 4223027105 := by
  decide +kernel
/-- Cell 8 at j = 3182: u = 419 + 3182*512 = 1629603, B = 938651410, arrivals 160/160. -/
theorem cell8_arrivals :
    iter 160 938651410 = 1 ∧ iter 160 8447862689 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 938651410 ↔ P 8447862689 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 105717521. -/
theorem cell8_meet : iter 19 938651410 = iter 19 8447862689 := by
  decide +kernel
/-- Cell 9 at j = 3182: u = 675 + 3182*1024 = 3259043, B = 1877208850, arrivals 134/134. -/
theorem cell9_arrivals :
    iter 134 1877208850 = 1 ∧ iter 134 16894879649 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1877208850 ↔ P 16894879649 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 34, value 4703627. -/
theorem cell9_meet : iter 34 1877208850 = iter 34 16894879649 := by
  decide +kernel
/-- Cell 10 at j = 3182: u = 163 + 3182*2048 = 6516899, B = 3753733906, arrivals 143/173. -/
theorem cell10_arrivals :
    iter 143 3753733906 = 1 ∧ iter 173 33783605153 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3753733906 ↔ P 33783605153 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 172, value 2. -/
theorem cell10_meet : iter 172 3753733906 = iter 172 33783605153 := by
  decide +kernel
/-- Cell 11 at j = 3182: u = 1187 + 3182*4096 = 13034659, B = 7507963666, arrivals 182/125. -/
theorem cell11_arrivals :
    iter 182 7507963666 = 1 ∧ iter 125 67571672993 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7507963666 ↔ P 67571672993 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7507963666 ≠ iter k 67571672993 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3182: u = 7331 + 3182*8192 = 26074275, B = 15018782482, arrivals 210/126. -/
theorem cell12_arrivals :
    iter 210 15018782482 = 1 ∧ iter 126 135169042337 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15018782482 ↔ P 135169042337 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 209, value 2. -/
theorem cell12_meet : iter 209 15018782482 = iter 209 135169042337 := by
  decide +kernel
/-- Cell 13 at j = 3182: u = 3235 + 3182*16384 = 52137123, B = 30030982930, arrivals 141/173. -/
theorem cell13_arrivals :
    iter 141 30030982930 = 1 ∧ iter 173 270278846369 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30030982930 ↔ P 270278846369 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 172, value 2. -/
theorem cell13_meet : iter 172 30030982930 = iter 172 270278846369 := by
  decide +kernel
/-- Cell 14 at j = 3182: u = 11427 + 3182*32768 = 104279203, B = 60064821010, arrivals 128/166. -/
theorem cell14_arrivals :
    iter 128 60064821010 = 1 ∧ iter 166 540583389089 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60064821010 ↔ P 540583389089 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 165, value 2. -/
theorem cell14_meet : iter 165 60064821010 = iter 165 540583389089 := by
  decide +kernel
/-- Cell 16 at j = 3182: u = 27811 + 3182*131072 = 417098915, B = 240248975122, arrivals 130/233. -/
theorem cell16_arrivals :
    iter 130 240248975122 = 1 ∧ iter 233 2162240776097 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 240248975122 ↔ P 2162240776097 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 240248975122 ≠ iter k 2162240776097 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3182: u = 224419 + 3182*262144 = 834366627, B = 480595177234, arrivals 188/215. -/
theorem cell17_arrivals :
    iter 188 480595177234 = 1 ∧ iter 215 4325356595105 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 480595177234 ↔ P 4325356595105 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 480595177234 ≠ iter k 4325356595105 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3182: u = 93347 + 3182*524288 = 1668377763, B = 960985591570, arrivals 162/189. -/
theorem cell18_arrivals :
    iter 162 960985591570 = 1 ∧ iter 189 8648870324129 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 960985591570 ↔ P 8648870324129 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 960985591570 ≠ iter k 8648870324129 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3182: u = 409824419 + 3182*452984832 = 1441807559843, B = 830481154469650, arrivals 248/186. -/
theorem cell28_arrivals :
    iter 248 830481154469650 = 1 ∧ iter 186 7474330390226849 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 830481154469650 ↔ P 7474330390226849 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 247, value 2. -/
theorem cell28_meet : iter 247 830481154469650 = iter 247 7474330390226849 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3182: [2, 4, 11, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 14666770 ≠ iter k 132000929 ∧
    iter k 58661650 ≠ iter k 527954849 ∧
    iter k 7507963666 ≠ iter k 67571672993 ∧
    iter k 240248975122 ≠ iter k 2162240776097 ∧
    iter k 480595177234 ≠ iter k 4325356595105 ∧
    iter k 960985591570 ≠ iter k 8648870324129 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell11_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3182
