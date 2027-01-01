set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3017.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3017, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3017 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3017.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3017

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










/-- Cell 0 at j = 3017: u = 0 + 3017*2 = 6034, B = 3475666, arrivals 133/163. -/
theorem cell0_arrivals :
    iter 133 3475666 = 1 ∧ iter 163 31280993 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3475666 ↔ P 31280993 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 162, value 2. -/
theorem cell0_meet : iter 162 3475666 = iter 162 31280993 := by
  decide +kernel
/-- Cell 1 at j = 3017: u = 1 + 3017*4 = 12069, B = 6951826, arrivals 126/88. -/
theorem cell1_arrivals :
    iter 126 6951826 = 1 ∧ iter 88 62566433 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6951826 ↔ P 62566433 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 125, value 2. -/
theorem cell1_meet : iter 125 6951826 = iter 125 62566433 := by
  decide +kernel
/-- Cell 2 at j = 3017: u = 7 + 3017*8 = 24143, B = 13906450, arrivals 100/146. -/
theorem cell2_arrivals :
    iter 100 13906450 = 1 ∧ iter 146 125158049 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13906450 ↔ P 125158049 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 145, value 2. -/
theorem cell2_meet : iter 145 13906450 = iter 145 125158049 := by
  decide +kernel
/-- Cell 3 at j = 3017: u = 11 + 3017*16 = 48283, B = 27811090, arrivals 155/74. -/
theorem cell3_arrivals :
    iter 155 27811090 = 1 ∧ iter 74 250299809 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27811090 ↔ P 250299809 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 27811090 ≠ iter k 250299809 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3017: u = 19 + 3017*32 = 96563, B = 55620370, arrivals 194/129. -/
theorem cell4_arrivals :
    iter 194 55620370 = 1 ∧ iter 129 500583329 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55620370 ↔ P 500583329 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 55620370 ≠ iter k 500583329 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3017: u = 3 + 3017*64 = 193091, B = 111220498, arrivals 130/168. -/
theorem cell5_arrivals :
    iter 130 111220498 = 1 ∧ iter 168 1000984481 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111220498 ↔ P 1000984481 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 167, value 2. -/
theorem cell5_meet : iter 167 111220498 = iter 167 1000984481 := by
  decide +kernel
/-- Cell 6 at j = 3017: u = 99 + 3017*128 = 386275, B = 222494482, arrivals 77/77. -/
theorem cell6_arrivals :
    iter 77 222494482 = 1 ∧ iter 77 2002450337 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 222494482 ↔ P 2002450337 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 20, value 37588340. -/
theorem cell6_meet : iter 20 222494482 = iter 20 2002450337 := by
  decide +kernel
/-- Cell 7 at j = 3017: u = 35 + 3017*256 = 772387, B = 444894994, arrivals 216/216. -/
theorem cell7_arrivals :
    iter 216 444894994 = 1 ∧ iter 216 4004054945 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 444894994 ↔ P 4004054945 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 66809603. -/
theorem cell7_meet : iter 17 444894994 = iter 17 4004054945 := by
  decide +kernel
/-- Cell 8 at j = 3017: u = 419 + 3017*512 = 1545123, B = 889990930, arrivals 217/217. -/
theorem cell8_arrivals :
    iter 217 889990930 = 1 ∧ iter 217 8009918369 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 889990930 ↔ P 8009918369 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 50118518. -/
theorem cell8_meet : iter 20 889990930 = iter 20 8009918369 := by
  decide +kernel
/-- Cell 9 at j = 3017: u = 675 + 3017*1024 = 3090083, B = 1779887890, arrivals 115/115. -/
theorem cell9_arrivals :
    iter 115 1779887890 = 1 ∧ iter 115 16018991009 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1779887890 ↔ P 16018991009 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 50115872. -/
theorem cell9_meet : iter 21 1779887890 = iter 21 16018991009 := by
  decide +kernel
/-- Cell 10 at j = 3017: u = 163 + 3017*2048 = 6178979, B = 3559091986, arrivals 173/146. -/
theorem cell10_arrivals :
    iter 173 3559091986 = 1 ∧ iter 146 32031827873 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3559091986 ↔ P 32031827873 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3559091986 ≠ iter k 32031827873 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3017: u = 1187 + 3017*4096 = 12358819, B = 7118679826, arrivals 117/220. -/
theorem cell11_arrivals :
    iter 117 7118679826 = 1 ∧ iter 220 64068118433 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7118679826 ↔ P 64068118433 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7118679826 ≠ iter k 64068118433 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3017: u = 7331 + 3017*8192 = 24722595, B = 14240214802, arrivals 102/213. -/
theorem cell12_arrivals :
    iter 102 14240214802 = 1 ∧ iter 213 128161933217 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14240214802 ↔ P 128161933217 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14240214802 ≠ iter k 128161933217 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3017: u = 3235 + 3017*16384 = 49433763, B = 28473847570, arrivals 222/138. -/
theorem cell13_arrivals :
    iter 222 28473847570 = 1 ∧ iter 138 256264628129 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28473847570 ↔ P 256264628129 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 221, value 2. -/
theorem cell13_meet : iter 221 28473847570 = iter 221 256264628129 := by
  decide +kernel
/-- Cell 14 at j = 3017: u = 11427 + 3017*32768 = 98872483, B = 56950550290, arrivals 223/223. -/
theorem cell14_arrivals :
    iter 223 56950550290 = 1 ∧ iter 223 512554952609 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56950550290 ↔ P 512554952609 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 146, value 389. -/
theorem cell14_meet : iter 146 56950550290 = iter 146 512554952609 := by
  decide +kernel
/-- Cell 16 at j = 3017: u = 27811 + 3017*131072 = 395472035, B = 227791892242, arrivals 149/149. -/
theorem cell16_arrivals :
    iter 149 227791892242 = 1 ∧ iter 149 2050127030177 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 227791892242 ↔ P 2050127030177 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 34, value 63418502. -/
theorem cell16_meet : iter 34 227791892242 = iter 34 2050127030177 := by
  decide +kernel
/-- Cell 17 at j = 3017: u = 224419 + 3017*262144 = 791112867, B = 455681011474, arrivals 226/226. -/
theorem cell17_arrivals :
    iter 226 455681011474 = 1 ∧ iter 226 4101129103265 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 455681011474 ↔ P 4101129103265 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 120, value 392375. -/
theorem cell17_meet : iter 120 455681011474 = iter 120 4101129103265 := by
  decide +kernel
/-- Cell 18 at j = 3017: u = 93347 + 3017*524288 = 1581870243, B = 911157260050, arrivals 227/246. -/
theorem cell18_arrivals :
    iter 227 911157260050 = 1 ∧ iter 246 8200415340449 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 911157260050 ↔ P 8200415340449 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 911157260050 ≠ iter k 8200415340449 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3017: u = 409824419 + 3017*452984832 = 1367065062563, B = 787429476036370, arrivals 224/224. -/
theorem cell28_arrivals :
    iter 224 787429476036370 = 1 ∧ iter 224 7086865284327329 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 787429476036370 ↔ P 7086865284327329 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 39, value 554912390108. -/
theorem cell28_meet : iter 39 787429476036370 = iter 39 7086865284327329 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3017: [3, 4, 10, 11, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 27811090 ≠ iter k 250299809 ∧
    iter k 55620370 ≠ iter k 500583329 ∧
    iter k 3559091986 ≠ iter k 32031827873 ∧
    iter k 7118679826 ≠ iter k 64068118433 ∧
    iter k 14240214802 ≠ iter k 128161933217 ∧
    iter k 911157260050 ≠ iter k 8200415340449 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3017
