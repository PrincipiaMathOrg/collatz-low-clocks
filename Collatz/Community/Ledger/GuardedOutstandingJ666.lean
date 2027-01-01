set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 666.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 666, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 666 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 666.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ666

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










/-- Cell 0 at j = 666: u = 0 + 666*2 = 1332, B = 767314, arrivals 107/137. -/
theorem cell0_arrivals :
    iter 107 767314 = 1 ∧ iter 137 6905825 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 767314 ↔ P 6905825 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 136, value 2. -/
theorem cell0_meet : iter 136 767314 = iter 136 6905825 := by
  decide +kernel
/-- Cell 1 at j = 666: u = 1 + 666*4 = 2665, B = 1535122, arrivals 73/70. -/
theorem cell1_arrivals :
    iter 73 1535122 = 1 ∧ iter 70 13816097 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1535122 ↔ P 13816097 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1535122 ≠ iter k 13816097 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 666: u = 7 + 666*8 = 5335, B = 3073042, arrivals 63/147. -/
theorem cell2_arrivals :
    iter 63 3073042 = 1 ∧ iter 147 27657377 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3073042 ↔ P 27657377 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 146, value 2. -/
theorem cell2_meet : iter 146 3073042 = iter 146 27657377 := by
  decide +kernel
/-- Cell 3 at j = 666: u = 11 + 666*16 = 10667, B = 6144274, arrivals 102/167. -/
theorem cell3_arrivals :
    iter 102 6144274 = 1 ∧ iter 167 55298465 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6144274 ↔ P 55298465 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 6144274 ≠ iter k 55298465 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 666: u = 19 + 666*32 = 21331, B = 12286738, arrivals 73/149. -/
theorem cell4_arrivals :
    iter 73 12286738 = 1 ∧ iter 149 110580641 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12286738 ↔ P 110580641 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 148, value 2. -/
theorem cell4_meet : iter 148 12286738 = iter 148 110580641 := by
  decide +kernel
/-- Cell 5 at j = 666: u = 3 + 666*64 = 42627, B = 24553234, arrivals 112/150. -/
theorem cell5_arrivals :
    iter 112 24553234 = 1 ∧ iter 150 220979105 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24553234 ↔ P 220979105 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 149, value 2. -/
theorem cell5_meet : iter 149 24553234 = iter 149 220979105 := by
  decide +kernel
/-- Cell 6 at j = 666: u = 99 + 666*128 = 85347, B = 49159954, arrivals 151/78. -/
theorem cell6_arrivals :
    iter 151 49159954 = 1 ∧ iter 78 442439585 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49159954 ↔ P 442439585 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 49159954 ≠ iter k 442439585 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 666: u = 35 + 666*256 = 170531, B = 98225938, arrivals 160/114. -/
theorem cell7_arrivals :
    iter 160 98225938 = 1 ∧ iter 114 884033441 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98225938 ↔ P 884033441 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 159, value 2. -/
theorem cell7_meet : iter 159 98225938 = iter 159 884033441 := by
  decide +kernel
/-- Cell 8 at j = 666: u = 419 + 666*512 = 341411, B = 196652818, arrivals 107/107. -/
theorem cell8_arrivals :
    iter 107 196652818 = 1 ∧ iter 107 1769875361 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 196652818 ↔ P 1769875361 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 65, value 800048. -/
theorem cell8_meet : iter 65 196652818 = iter 65 1769875361 := by
  decide +kernel
/-- Cell 9 at j = 666: u = 675 + 666*1024 = 682659, B = 393211666, arrivals 173/130. -/
theorem cell9_arrivals :
    iter 173 393211666 = 1 ∧ iter 130 3538904993 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 393211666 ↔ P 3538904993 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 393211666 ≠ iter k 3538904993 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 666: u = 163 + 666*2048 = 1364131, B = 785739538, arrivals 79/193. -/
theorem cell10_arrivals :
    iter 79 785739538 = 1 ∧ iter 193 7071655841 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 785739538 ↔ P 7071655841 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 192, value 2. -/
theorem cell10_meet : iter 192 785739538 = iter 192 7071655841 := by
  decide +kernel
/-- Cell 11 at j = 666: u = 1187 + 666*4096 = 2729123, B = 1571974930, arrivals 156/148. -/
theorem cell11_arrivals :
    iter 156 1571974930 = 1 ∧ iter 148 14147774369 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1571974930 ↔ P 14147774369 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 155, value 2. -/
theorem cell11_meet : iter 155 1571974930 = iter 155 14147774369 := by
  decide +kernel
/-- Cell 12 at j = 666: u = 7331 + 666*8192 = 5463203, B = 3146805010, arrivals 133/119. -/
theorem cell12_arrivals :
    iter 133 3146805010 = 1 ∧ iter 119 28321245089 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3146805010 ↔ P 28321245089 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 132, value 2. -/
theorem cell12_meet : iter 132 3146805010 = iter 132 28321245089 := by
  decide +kernel
/-- Cell 13 at j = 666: u = 3235 + 666*16384 = 10914979, B = 6287027986, arrivals 150/134. -/
theorem cell13_arrivals :
    iter 150 6287027986 = 1 ∧ iter 134 56583251873 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6287027986 ↔ P 56583251873 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 149, value 2. -/
theorem cell13_meet : iter 149 6287027986 = iter 149 56583251873 := by
  decide +kernel
/-- Cell 14 at j = 666: u = 11427 + 666*32768 = 21834915, B = 12576911122, arrivals 235/151. -/
theorem cell14_arrivals :
    iter 235 12576911122 = 1 ∧ iter 151 113192200097 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12576911122 ↔ P 113192200097 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 234, value 2. -/
theorem cell14_meet : iter 234 12576911122 = iter 234 113192200097 := by
  decide +kernel
/-- Cell 16 at j = 666: u = 27811 + 666*131072 = 87321763, B = 50297335570, arrivals 199/123. -/
theorem cell16_arrivals :
    iter 199 50297335570 = 1 ∧ iter 123 452676020129 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50297335570 ↔ P 452676020129 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 198, value 2. -/
theorem cell16_meet : iter 198 50297335570 = iter 198 452676020129 := by
  decide +kernel
/-- Cell 17 at j = 666: u = 224419 + 666*262144 = 174812323, B = 100691898130, arrivals 154/154. -/
theorem cell17_arrivals :
    iter 154 100691898130 = 1 ∧ iter 154 906227083169 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100691898130 ↔ P 906227083169 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 82, value 9377. -/
theorem cell17_meet : iter 82 100691898130 = iter 82 906227083169 := by
  decide +kernel
/-- Cell 18 at j = 666: u = 93347 + 666*524288 = 349269155, B = 201179033362, arrivals 125/223. -/
theorem cell18_arrivals :
    iter 125 201179033362 = 1 ∧ iter 223 1810611300257 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 201179033362 ↔ P 1810611300257 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 222, value 2. -/
theorem cell18_meet : iter 222 201179033362 = iter 222 1810611300257 := by
  decide +kernel
/-- Cell 28 at j = 666: u = 409824419 + 666*452984832 = 302097722531, B = 174008288177938, arrivals 214/195. -/
theorem cell28_arrivals :
    iter 214 174008288177938 = 1 ∧ iter 195 1566074593601441 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 174008288177938 ↔ P 1566074593601441 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 174008288177938 ≠ iter k 1566074593601441 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 666: [1, 3, 6, 9, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1535122 ≠ iter k 13816097 ∧
    iter k 6144274 ≠ iter k 55298465 ∧
    iter k 49159954 ≠ iter k 442439585 ∧
    iter k 393211666 ≠ iter k 3538904993 ∧
    iter k 174008288177938 ≠ iter k 1566074593601441 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell6_never_meet k, cell9_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ666
