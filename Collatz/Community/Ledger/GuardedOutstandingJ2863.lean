set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2863.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2863, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2863 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2863.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2863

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










/-- Cell 0 at j = 2863: u = 0 + 2863*2 = 5726, B = 3298258, arrivals 155/125. -/
theorem cell0_arrivals :
    iter 155 3298258 = 1 ∧ iter 125 29684321 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3298258 ↔ P 29684321 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 154, value 2. -/
theorem cell0_meet : iter 154 3298258 = iter 154 29684321 := by
  decide +kernel
/-- Cell 1 at j = 2863: u = 1 + 2863*4 = 11453, B = 6597010, arrivals 91/145. -/
theorem cell1_arrivals :
    iter 91 6597010 = 1 ∧ iter 145 59373089 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6597010 ↔ P 59373089 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 144, value 2. -/
theorem cell1_meet : iter 144 6597010 = iter 144 59373089 := by
  decide +kernel
/-- Cell 2 at j = 2863: u = 7 + 2863*8 = 22911, B = 13196818, arrivals 146/165. -/
theorem cell2_arrivals :
    iter 146 13196818 = 1 ∧ iter 165 118771361 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13196818 ↔ P 118771361 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13196818 ≠ iter k 118771361 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2863: u = 11 + 2863*16 = 45819, B = 26391826, arrivals 120/158. -/
theorem cell3_arrivals :
    iter 120 26391826 = 1 ∧ iter 158 237526433 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26391826 ↔ P 237526433 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 157, value 2. -/
theorem cell3_meet : iter 157 26391826 = iter 157 237526433 := by
  decide +kernel
/-- Cell 4 at j = 2863: u = 19 + 2863*32 = 91635, B = 52781842, arrivals 129/129. -/
theorem cell4_arrivals :
    iter 129 52781842 = 1 ∧ iter 129 475036577 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52781842 ↔ P 475036577 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 78, value 2126. -/
theorem cell4_meet : iter 78 52781842 = iter 78 475036577 := by
  decide +kernel
/-- Cell 5 at j = 2863: u = 3 + 2863*64 = 183235, B = 105543442, arrivals 149/149. -/
theorem cell5_arrivals :
    iter 149 105543442 = 1 ∧ iter 149 949890977 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105543442 ↔ P 949890977 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 65, value 143129. -/
theorem cell5_meet : iter 65 105543442 = iter 65 949890977 := by
  decide +kernel
/-- Cell 6 at j = 2863: u = 99 + 2863*128 = 366563, B = 211140370, arrivals 161/161. -/
theorem cell6_arrivals :
    iter 161 211140370 = 1 ∧ iter 161 1900263329 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 211140370 ↔ P 1900263329 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 66, value 5303. -/
theorem cell6_meet : iter 66 211140370 = iter 66 1900263329 := by
  decide +kernel
/-- Cell 7 at j = 2863: u = 35 + 2863*256 = 732963, B = 422186770, arrivals 143/143. -/
theorem cell7_arrivals :
    iter 143 422186770 = 1 ∧ iter 143 3799680929 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 422186770 ↔ P 3799680929 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 95099285. -/
theorem cell7_meet : iter 18 422186770 = iter 18 3799680929 := by
  decide +kernel
/-- Cell 8 at j = 2863: u = 419 + 2863*512 = 1466275, B = 844574482, arrivals 152/152. -/
theorem cell8_arrivals :
    iter 152 844574482 = 1 ∧ iter 152 7601170337 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 844574482 ↔ P 7601170337 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 53, value 2145080. -/
theorem cell8_meet : iter 53 844574482 = iter 53 7601170337 := by
  decide +kernel
/-- Cell 9 at j = 2863: u = 675 + 2863*1024 = 2932387, B = 1689054994, arrivals 134/134. -/
theorem cell9_arrivals :
    iter 134 1689054994 = 1 ∧ iter 134 15201494945 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1689054994 ↔ P 15201494945 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 40, value 5356352. -/
theorem cell9_meet : iter 40 1689054994 = iter 40 15201494945 := by
  decide +kernel
/-- Cell 10 at j = 2863: u = 163 + 2863*2048 = 5863587, B = 3377426194, arrivals 146/165. -/
theorem cell10_arrivals :
    iter 146 3377426194 = 1 ∧ iter 165 30396835745 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3377426194 ↔ P 30396835745 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3377426194 ≠ iter k 30396835745 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2863: u = 1187 + 2863*4096 = 11728035, B = 6755348242, arrivals 155/193. -/
theorem cell11_arrivals :
    iter 155 6755348242 = 1 ∧ iter 193 60798134177 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6755348242 ↔ P 60798134177 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 192, value 2. -/
theorem cell11_meet : iter 192 6755348242 = iter 192 60798134177 := by
  decide +kernel
/-- Cell 12 at j = 2863: u = 7331 + 2863*8192 = 23461027, B = 13513551634, arrivals 110/167. -/
theorem cell12_arrivals :
    iter 110 13513551634 = 1 ∧ iter 167 121621964705 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13513551634 ↔ P 121621964705 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13513551634 ≠ iter k 121621964705 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2863: u = 3235 + 2863*16384 = 46910627, B = 27020521234, arrivals 141/195. -/
theorem cell13_arrivals :
    iter 141 27020521234 = 1 ∧ iter 195 243184691105 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27020521234 ↔ P 243184691105 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 194, value 2. -/
theorem cell13_meet : iter 194 27020521234 = iter 194 243184691105 := by
  decide +kernel
/-- Cell 14 at j = 2863: u = 11427 + 2863*32768 = 93826211, B = 54043897618, arrivals 158/158. -/
theorem cell14_arrivals :
    iter 158 54043897618 = 1 ∧ iter 158 486395078561 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54043897618 ↔ P 486395078561 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 59, value 19302545. -/
theorem cell14_meet : iter 59 54043897618 = iter 59 486395078561 := by
  decide +kernel
/-- Cell 16 at j = 2863: u = 27811 + 2863*131072 = 375286947, B = 216165281554, arrivals 160/198. -/
theorem cell16_arrivals :
    iter 160 216165281554 = 1 ∧ iter 198 1945487533985 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 216165281554 ↔ P 1945487533985 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 197, value 2. -/
theorem cell16_meet : iter 197 216165281554 = iter 197 1945487533985 := by
  decide +kernel
/-- Cell 17 at j = 2863: u = 224419 + 2863*262144 = 750742691, B = 432427790098, arrivals 218/142. -/
theorem cell17_arrivals :
    iter 218 432427790098 = 1 ∧ iter 142 3891850110881 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 432427790098 ↔ P 3891850110881 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 217, value 2. -/
theorem cell17_meet : iter 217 432427790098 = iter 217 3891850110881 := by
  decide +kernel
/-- Cell 18 at j = 2863: u = 93347 + 2863*524288 = 1501129891, B = 864650817298, arrivals 200/146. -/
theorem cell18_arrivals :
    iter 200 864650817298 = 1 ∧ iter 146 7781857355681 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 864650817298 ↔ P 7781857355681 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 199, value 2. -/
theorem cell18_meet : iter 199 864650817298 = iter 199 7781857355681 := by
  decide +kernel
/-- Cell 28 at j = 2863: u = 409824419 + 2863*452984832 = 1297305398435, B = 747247909498642, arrivals 251/224. -/
theorem cell28_arrivals :
    iter 251 747247909498642 = 1 ∧ iter 224 6725231185487777 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 747247909498642 ↔ P 6725231185487777 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 747247909498642 ≠ iter k 6725231185487777 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 4 opposite-parity cells at j = 2863: [2, 10, 12, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 13196818 ≠ iter k 118771361 ∧
    iter k 3377426194 ≠ iter k 30396835745 ∧
    iter k 13513551634 ≠ iter k 121621964705 ∧
    iter k 747247909498642 ≠ iter k 6725231185487777 :=
  ⟨cell2_never_meet k, cell10_never_meet k, cell12_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2863
