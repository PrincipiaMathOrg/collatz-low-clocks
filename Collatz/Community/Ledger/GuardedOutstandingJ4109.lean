set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4109.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4109, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4109 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4109.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4109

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










/-- Cell 0 at j = 4109: u = 0 + 4109*2 = 8218, B = 4733650, arrivals 70/116. -/
theorem cell0_arrivals :
    iter 70 4733650 = 1 ∧ iter 116 42602849 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4733650 ↔ P 42602849 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 115, value 2. -/
theorem cell0_meet : iter 115 4733650 = iter 115 42602849 := by
  decide +kernel
/-- Cell 1 at j = 4109: u = 1 + 4109*4 = 16437, B = 9467794, arrivals 155/85. -/
theorem cell1_arrivals :
    iter 155 9467794 = 1 ∧ iter 85 85210145 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9467794 ↔ P 85210145 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 154, value 2. -/
theorem cell1_meet : iter 154 9467794 = iter 154 85210145 := by
  decide +kernel
/-- Cell 2 at j = 4109: u = 7 + 4109*8 = 32879, B = 18938386, arrivals 110/167. -/
theorem cell2_arrivals :
    iter 110 18938386 = 1 ∧ iter 167 170445473 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18938386 ↔ P 170445473 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18938386 ≠ iter k 170445473 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4109: u = 11 + 4109*16 = 65755, B = 37874962, arrivals 138/171. -/
theorem cell3_arrivals :
    iter 138 37874962 = 1 ∧ iter 171 340874657 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37874962 ↔ P 340874657 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 37874962 ≠ iter k 340874657 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4109: u = 19 + 4109*32 = 131507, B = 75748114, arrivals 150/158. -/
theorem cell4_arrivals :
    iter 150 75748114 = 1 ∧ iter 158 681733025 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75748114 ↔ P 681733025 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 157, value 2. -/
theorem cell4_meet : iter 157 75748114 = iter 157 681733025 := by
  decide +kernel
/-- Cell 5 at j = 4109: u = 3 + 4109*64 = 262979, B = 151475986, arrivals 105/89. -/
theorem cell5_arrivals :
    iter 105 151475986 = 1 ∧ iter 89 1363283873 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151475986 ↔ P 1363283873 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 104, value 2. -/
theorem cell5_meet : iter 104 151475986 = iter 104 1363283873 := by
  decide +kernel
/-- Cell 6 at j = 4109: u = 99 + 4109*128 = 526051, B = 303005458, arrivals 152/122. -/
theorem cell6_arrivals :
    iter 152 303005458 = 1 ∧ iter 122 2727049121 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 303005458 ↔ P 2727049121 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 151, value 2. -/
theorem cell6_meet : iter 151 303005458 = iter 151 2727049121 := by
  decide +kernel
/-- Cell 7 at j = 4109: u = 35 + 4109*256 = 1051939, B = 605916946, arrivals 91/123. -/
theorem cell7_arrivals :
    iter 91 605916946 = 1 ∧ iter 123 5453252513 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 605916946 ↔ P 5453252513 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 122, value 2. -/
theorem cell7_meet : iter 122 605916946 = iter 122 5453252513 := by
  decide +kernel
/-- Cell 8 at j = 4109: u = 419 + 4109*512 = 2104227, B = 1212034834, arrivals 265/192. -/
theorem cell8_arrivals :
    iter 265 1212034834 = 1 ∧ iter 192 10908313505 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1212034834 ↔ P 10908313505 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1212034834 ≠ iter k 10908313505 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 4109: u = 675 + 4109*1024 = 4208291, B = 2423975698, arrivals 163/144. -/
theorem cell9_arrivals :
    iter 163 2423975698 = 1 ∧ iter 144 21815781281 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2423975698 ↔ P 21815781281 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2423975698 ≠ iter k 21815781281 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 4109: u = 163 + 4109*2048 = 8415395, B = 4847267602, arrivals 129/194. -/
theorem cell10_arrivals :
    iter 129 4847267602 = 1 ∧ iter 194 43625408417 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4847267602 ↔ P 43625408417 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4847267602 ≠ iter k 43625408417 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4109: u = 1187 + 4109*4096 = 16831651, B = 9695031058, arrivals 211/130. -/
theorem cell11_arrivals :
    iter 211 9695031058 = 1 ∧ iter 130 87255279521 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9695031058 ↔ P 87255279521 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9695031058 ≠ iter k 87255279521 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 4109: u = 7331 + 4109*8192 = 33668259, B = 19392917266, arrivals 131/169. -/
theorem cell12_arrivals :
    iter 131 19392917266 = 1 ∧ iter 169 174536255393 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19392917266 ↔ P 174536255393 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 168, value 2. -/
theorem cell12_meet : iter 168 19392917266 = iter 168 174536255393 := by
  decide +kernel
/-- Cell 13 at j = 4109: u = 3235 + 4109*16384 = 67325091, B = 38779252498, arrivals 129/178. -/
theorem cell13_arrivals :
    iter 129 38779252498 = 1 ∧ iter 178 349013272481 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38779252498 ↔ P 349013272481 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 38779252498 ≠ iter k 349013272481 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4109: u = 11427 + 4109*32768 = 134655139, B = 77561360146, arrivals 198/206. -/
theorem cell14_arrivals :
    iter 198 77561360146 = 1 ∧ iter 206 698052241313 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77561360146 ↔ P 698052241313 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 205, value 2. -/
theorem cell14_meet : iter 205 77561360146 = iter 205 698052241313 := by
  decide +kernel
/-- Cell 16 at j = 4109: u = 27811 + 4109*131072 = 538602659, B = 310235131666, arrivals 135/135. -/
theorem cell16_arrivals :
    iter 135 310235131666 = 1 ∧ iter 135 2792116184993 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 310235131666 ↔ P 2792116184993 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 45, value 10248140. -/
theorem cell16_meet : iter 45 310235131666 = iter 45 2792116184993 := by
  decide +kernel
/-- Cell 17 at j = 4109: u = 224419 + 4109*262144 = 1077374115, B = 620567490322, arrivals 163/144. -/
theorem cell17_arrivals :
    iter 163 620567490322 = 1 ∧ iter 144 5585107412897 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 620567490322 ↔ P 5585107412897 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 620567490322 ≠ iter k 5585107412897 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4109: u = 93347 + 4109*524288 = 2154392739, B = 1240930217746, arrivals 153/302. -/
theorem cell18_arrivals :
    iter 153 1240930217746 = 1 ∧ iter 302 11168371959713 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1240930217746 ↔ P 11168371959713 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1240930217746 ≠ iter k 11168371959713 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4109: u = 409824419 + 4109*452984832 = 1861724499107, B = 1072353311485714, arrivals 142/207. -/
theorem cell28_arrivals :
    iter 142 1072353311485714 = 1 ∧ iter 207 9651179803371425 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1072353311485714 ↔ P 9651179803371425 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1072353311485714 ≠ iter k 9651179803371425 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 4109: [2, 3, 8, 9, 10, 11, 13, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 18938386 ≠ iter k 170445473 ∧
    iter k 37874962 ≠ iter k 340874657 ∧
    iter k 1212034834 ≠ iter k 10908313505 ∧
    iter k 2423975698 ≠ iter k 21815781281 ∧
    iter k 4847267602 ≠ iter k 43625408417 ∧
    iter k 9695031058 ≠ iter k 87255279521 ∧
    iter k 38779252498 ≠ iter k 349013272481 ∧
    iter k 620567490322 ≠ iter k 5585107412897 ∧
    iter k 1240930217746 ≠ iter k 11168371959713 ∧
    iter k 1072353311485714 ≠ iter k 9651179803371425 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ4109
