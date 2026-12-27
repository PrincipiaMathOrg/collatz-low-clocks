set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2997.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2997, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2997 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2997.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2997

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










/-- Cell 0 at j = 2997: u = 0 + 2997*2 = 5994, B = 3452626, arrivals 144/120. -/
theorem cell0_arrivals :
    iter 144 3452626 = 1 ∧ iter 120 31073633 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3452626 ↔ P 31073633 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 143, value 2. -/
theorem cell0_meet : iter 143 3452626 = iter 143 31073633 := by
  decide +kernel
/-- Cell 1 at j = 2997: u = 1 + 2997*4 = 11989, B = 6905746, arrivals 121/121. -/
theorem cell1_arrivals :
    iter 121 6905746 = 1 ∧ iter 121 62151713 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6905746 ↔ P 62151713 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 52, value 105239. -/
theorem cell1_meet : iter 52 6905746 = iter 52 62151713 := by
  decide +kernel
/-- Cell 2 at j = 2997: u = 7 + 2997*8 = 23983, B = 13814290, arrivals 108/192. -/
theorem cell2_arrivals :
    iter 108 13814290 = 1 ∧ iter 192 124328609 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13814290 ↔ P 124328609 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 191, value 2. -/
theorem cell2_meet : iter 191 13814290 = iter 191 124328609 := by
  decide +kernel
/-- Cell 3 at j = 2997: u = 11 + 2997*16 = 47963, B = 27626770, arrivals 147/74. -/
theorem cell3_arrivals :
    iter 147 27626770 = 1 ∧ iter 74 248640929 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27626770 ↔ P 248640929 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 27626770 ≠ iter k 248640929 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2997: u = 19 + 2997*32 = 95923, B = 55251730, arrivals 148/148. -/
theorem cell4_arrivals :
    iter 148 55251730 = 1 ∧ iter 148 497265569 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55251730 ↔ P 497265569 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 41, value 87608. -/
theorem cell4_meet : iter 41 55251730 = iter 41 497265569 := by
  decide +kernel
/-- Cell 5 at j = 2997: u = 3 + 2997*64 = 191811, B = 110483218, arrivals 195/149. -/
theorem cell5_arrivals :
    iter 195 110483218 = 1 ∧ iter 149 994348961 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110483218 ↔ P 994348961 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 194, value 2. -/
theorem cell5_meet : iter 194 110483218 = iter 194 994348961 := by
  decide +kernel
/-- Cell 6 at j = 2997: u = 99 + 2997*128 = 383715, B = 221019922, arrivals 112/112. -/
theorem cell6_arrivals :
    iter 112 221019922 = 1 ∧ iter 112 1989179297 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 221019922 ↔ P 1989179297 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 81, value 371. -/
theorem cell6_meet : iter 81 221019922 = iter 81 1989179297 := by
  decide +kernel
/-- Cell 7 at j = 2997: u = 35 + 2997*256 = 767267, B = 441945874, arrivals 105/78. -/
theorem cell7_arrivals :
    iter 105 441945874 = 1 ∧ iter 78 3977512865 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 441945874 ↔ P 3977512865 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 441945874 ≠ iter k 3977512865 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2997: u = 419 + 2997*512 = 1534883, B = 884092690, arrivals 128/144. -/
theorem cell8_arrivals :
    iter 128 884092690 = 1 ∧ iter 144 7956834209 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 884092690 ↔ P 7956834209 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 143, value 2. -/
theorem cell8_meet : iter 143 884092690 = iter 143 7956834209 := by
  decide +kernel
/-- Cell 9 at j = 2997: u = 675 + 2997*1024 = 3069603, B = 1768091410, arrivals 129/129. -/
theorem cell9_arrivals :
    iter 129 1768091410 = 1 ∧ iter 129 15912822689 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1768091410 ↔ P 15912822689 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 56006687. -/
theorem cell9_meet : iter 24 1768091410 = iter 24 15912822689 := by
  decide +kernel
/-- Cell 10 at j = 2997: u = 163 + 2997*2048 = 6138019, B = 3535499026, arrivals 130/214. -/
theorem cell10_arrivals :
    iter 130 3535499026 = 1 ∧ iter 214 31819491233 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3535499026 ↔ P 31819491233 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 213, value 2. -/
theorem cell10_meet : iter 213 3535499026 = iter 213 31819491233 := by
  decide +kernel
/-- Cell 11 at j = 2997: u = 1187 + 2997*4096 = 12276899, B = 7071493906, arrivals 155/147. -/
theorem cell11_arrivals :
    iter 155 7071493906 = 1 ∧ iter 147 63643445153 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7071493906 ↔ P 63643445153 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 154, value 2. -/
theorem cell11_meet : iter 154 7071493906 = iter 154 63643445153 := by
  decide +kernel
/-- Cell 12 at j = 2997: u = 7331 + 2997*8192 = 24558755, B = 14145842962, arrivals 148/164. -/
theorem cell12_arrivals :
    iter 148 14145842962 = 1 ∧ iter 164 127312586657 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14145842962 ↔ P 127312586657 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 163, value 2. -/
theorem cell12_meet : iter 163 14145842962 = iter 163 127312586657 := by
  decide +kernel
/-- Cell 13 at j = 2997: u = 3235 + 2997*16384 = 49106083, B = 28285103890, arrivals 84/157. -/
theorem cell13_arrivals :
    iter 84 28285103890 = 1 ∧ iter 157 254565935009 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28285103890 ↔ P 254565935009 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 28285103890 ≠ iter k 254565935009 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2997: u = 11427 + 2997*32768 = 98217123, B = 56573062930, arrivals 196/166. -/
theorem cell14_arrivals :
    iter 196 56573062930 = 1 ∧ iter 166 509157566369 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56573062930 ↔ P 509157566369 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 195, value 2. -/
theorem cell14_meet : iter 195 56573062930 = iter 195 509157566369 := by
  decide +kernel
/-- Cell 16 at j = 2997: u = 27811 + 2997*131072 = 392850595, B = 226281942802, arrivals 136/309. -/
theorem cell16_arrivals :
    iter 136 226281942802 = 1 ∧ iter 309 2036537485217 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 226281942802 ↔ P 2036537485217 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 226281942802 ≠ iter k 2036537485217 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2997: u = 224419 + 2997*262144 = 785869987, B = 452661112594, arrivals 137/153. -/
theorem cell17_arrivals :
    iter 137 452661112594 = 1 ∧ iter 153 4073950013345 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 452661112594 ↔ P 4073950013345 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 152, value 2. -/
theorem cell17_meet : iter 152 452661112594 = iter 152 4073950013345 := by
  decide +kernel
/-- Cell 18 at j = 2997: u = 93347 + 2997*524288 = 1571384483, B = 905117462290, arrivals 208/170. -/
theorem cell18_arrivals :
    iter 208 905117462290 = 1 ∧ iter 170 8146057160609 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 905117462290 ↔ P 8146057160609 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 207, value 2. -/
theorem cell18_meet : iter 207 905117462290 = iter 207 8146057160609 := by
  decide +kernel
/-- Cell 28 at j = 2997: u = 409824419 + 2997*452984832 = 1358005365923, B = 782211090771730, arrivals 243/167. -/
theorem cell28_arrivals :
    iter 243 782211090771730 = 1 ∧ iter 167 7039899816945569 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 782211090771730 ↔ P 7039899816945569 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 242, value 2. -/
theorem cell28_meet : iter 242 782211090771730 = iter 242 7039899816945569 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2997: [3, 7, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 27626770 ≠ iter k 248640929 ∧
    iter k 441945874 ≠ iter k 3977512865 ∧
    iter k 28285103890 ≠ iter k 254565935009 ∧
    iter k 226281942802 ≠ iter k 2036537485217 :=
  ⟨cell3_never_meet k, cell7_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2997
