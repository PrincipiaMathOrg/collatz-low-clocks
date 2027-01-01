set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2957.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2957, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2957 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2957.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2957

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










/-- Cell 0 at j = 2957: u = 0 + 2957*2 = 5914, B = 3406546, arrivals 60/144. -/
theorem cell0_arrivals :
    iter 60 3406546 = 1 ∧ iter 144 30658913 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3406546 ↔ P 30658913 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 143, value 2. -/
theorem cell0_meet : iter 143 3406546 = iter 143 30658913 := by
  decide +kernel
/-- Cell 1 at j = 2957: u = 1 + 2957*4 = 11829, B = 6813586, arrivals 164/126. -/
theorem cell1_arrivals :
    iter 164 6813586 = 1 ∧ iter 126 61322273 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6813586 ↔ P 61322273 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 163, value 2. -/
theorem cell1_meet : iter 163 6813586 = iter 163 61322273 := by
  decide +kernel
/-- Cell 2 at j = 2957: u = 7 + 2957*8 = 23663, B = 13629970, arrivals 89/211. -/
theorem cell2_arrivals :
    iter 89 13629970 = 1 ∧ iter 211 122669729 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13629970 ↔ P 122669729 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 210, value 2. -/
theorem cell2_meet : iter 210 13629970 = iter 210 122669729 := by
  decide +kernel
/-- Cell 3 at j = 2957: u = 11 + 2957*16 = 47323, B = 27258130, arrivals 212/147. -/
theorem cell3_arrivals :
    iter 212 27258130 = 1 ∧ iter 147 245323169 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27258130 ↔ P 245323169 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 27258130 ≠ iter k 245323169 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2957: u = 19 + 2957*32 = 94643, B = 54514450, arrivals 121/121. -/
theorem cell4_arrivals :
    iter 121 54514450 = 1 ∧ iter 121 490630049 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54514450 ↔ P 490630049 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 32, value 182126. -/
theorem cell4_meet : iter 32 54514450 = iter 32 490630049 := by
  decide +kernel
/-- Cell 5 at j = 2957: u = 3 + 2957*64 = 189251, B = 109008658, arrivals 130/149. -/
theorem cell5_arrivals :
    iter 130 109008658 = 1 ∧ iter 149 981077921 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109008658 ↔ P 981077921 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 109008658 ≠ iter k 981077921 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2957: u = 99 + 2957*128 = 378595, B = 218070802, arrivals 150/150. -/
theorem cell6_arrivals :
    iter 150 218070802 = 1 ∧ iter 150 1962637217 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 218070802 ↔ P 1962637217 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 59, value 77888. -/
theorem cell6_meet : iter 59 218070802 = iter 59 1962637217 := by
  decide +kernel
/-- Cell 7 at j = 2957: u = 35 + 2957*256 = 757027, B = 436047634, arrivals 151/151. -/
theorem cell7_arrivals :
    iter 151 436047634 = 1 ∧ iter 151 3924428705 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 436047634 ↔ P 3924428705 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 145, value 20. -/
theorem cell7_meet : iter 145 436047634 = iter 145 3924428705 := by
  decide +kernel
/-- Cell 8 at j = 2957: u = 419 + 2957*512 = 1514403, B = 872296210, arrivals 98/171. -/
theorem cell8_arrivals :
    iter 98 872296210 = 1 ∧ iter 171 7850665889 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 872296210 ↔ P 7850665889 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 872296210 ≠ iter k 7850665889 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2957: u = 675 + 2957*1024 = 3028643, B = 1744498450, arrivals 153/164. -/
theorem cell9_arrivals :
    iter 153 1744498450 = 1 ∧ iter 164 15700486049 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1744498450 ↔ P 15700486049 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1744498450 ≠ iter k 15700486049 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2957: u = 163 + 2957*2048 = 6056099, B = 3488313106, arrivals 181/127. -/
theorem cell10_arrivals :
    iter 181 3488313106 = 1 ∧ iter 127 31394817953 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3488313106 ↔ P 31394817953 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 180, value 2. -/
theorem cell10_meet : iter 180 3488313106 = iter 180 31394817953 := by
  decide +kernel
/-- Cell 11 at j = 2957: u = 1187 + 2957*4096 = 12113059, B = 6977122066, arrivals 182/182. -/
theorem cell11_arrivals :
    iter 182 6977122066 = 1 ∧ iter 182 62794098593 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6977122066 ↔ P 62794098593 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 132, value 28871. -/
theorem cell11_meet : iter 132 6977122066 = iter 132 62794098593 := by
  decide +kernel
/-- Cell 12 at j = 2957: u = 7331 + 2957*8192 = 24231075, B = 13957099282, arrivals 102/167. -/
theorem cell12_arrivals :
    iter 102 13957099282 = 1 ∧ iter 167 125613893537 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13957099282 ↔ P 125613893537 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13957099282 ≠ iter k 125613893537 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2957: u = 3235 + 2957*16384 = 48450723, B = 27907616530, arrivals 138/195. -/
theorem cell13_arrivals :
    iter 138 27907616530 = 1 ∧ iter 195 251168548769 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27907616530 ↔ P 251168548769 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 27907616530 ≠ iter k 251168548769 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2957: u = 11427 + 2957*32768 = 96906403, B = 55818088210, arrivals 153/104. -/
theorem cell14_arrivals :
    iter 153 55818088210 = 1 ∧ iter 104 502362793889 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55818088210 ↔ P 502362793889 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 55818088210 ≠ iter k 502362793889 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2957: u = 27811 + 2957*131072 = 387607715, B = 223262043922, arrivals 160/160. -/
theorem cell16_arrivals :
    iter 160 223262043922 = 1 ∧ iter 160 2009358395297 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 223262043922 ↔ P 2009358395297 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 70, value 28384445. -/
theorem cell16_meet : iter 70 223262043922 = iter 70 2009358395297 := by
  decide +kernel
/-- Cell 17 at j = 2957: u = 224419 + 2957*262144 = 775384227, B = 446621314834, arrivals 180/104. -/
theorem cell17_arrivals :
    iter 180 446621314834 = 1 ∧ iter 104 4019591833505 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 446621314834 ↔ P 4019591833505 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 179, value 2. -/
theorem cell17_meet : iter 179 446621314834 = iter 179 4019591833505 := by
  decide +kernel
/-- Cell 18 at j = 2957: u = 93347 + 2957*524288 = 1550412963, B = 893037866770, arrivals 162/173. -/
theorem cell18_arrivals :
    iter 162 893037866770 = 1 ∧ iter 173 8037340800929 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 893037866770 ↔ P 8037340800929 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 893037866770 ≠ iter k 8037340800929 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2957: u = 409824419 + 2957*452984832 = 1339885972643, B = 771774320242450, arrivals 186/251. -/
theorem cell28_arrivals :
    iter 186 771774320242450 = 1 ∧ iter 251 6945968882182049 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 771774320242450 ↔ P 6945968882182049 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 771774320242450 ≠ iter k 6945968882182049 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 2957: [3, 5, 8, 9, 12, 13, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 27258130 ≠ iter k 245323169 ∧
    iter k 109008658 ≠ iter k 981077921 ∧
    iter k 872296210 ≠ iter k 7850665889 ∧
    iter k 1744498450 ≠ iter k 15700486049 ∧
    iter k 13957099282 ≠ iter k 125613893537 ∧
    iter k 27907616530 ≠ iter k 251168548769 ∧
    iter k 55818088210 ≠ iter k 502362793889 ∧
    iter k 893037866770 ≠ iter k 8037340800929 ∧
    iter k 771774320242450 ≠ iter k 6945968882182049 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell8_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2957
