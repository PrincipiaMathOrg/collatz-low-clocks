set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 557.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 557, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 557 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 557.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ557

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










/-- Cell 0 at j = 557: u = 0 + 557*2 = 1114, B = 641746, arrivals 67/75. -/
theorem cell0_arrivals :
    iter 67 641746 = 1 ∧ iter 75 5775713 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 641746 ↔ P 5775713 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 74, value 2. -/
theorem cell0_meet : iter 74 641746 = iter 74 5775713 := by
  decide +kernel
/-- Cell 1 at j = 557: u = 1 + 557*4 = 2229, B = 1283986, arrivals 68/168. -/
theorem cell1_arrivals :
    iter 68 1283986 = 1 ∧ iter 168 11555873 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1283986 ↔ P 11555873 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 167, value 2. -/
theorem cell1_meet : iter 167 1283986 = iter 167 11555873 := by
  decide +kernel
/-- Cell 2 at j = 557: u = 7 + 557*8 = 4463, B = 2570770, arrivals 53/104. -/
theorem cell2_arrivals :
    iter 53 2570770 = 1 ∧ iter 104 23136929 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2570770 ↔ P 23136929 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2570770 ≠ iter k 23136929 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 557: u = 11 + 557*16 = 8923, B = 5139730, arrivals 70/143. -/
theorem cell3_arrivals :
    iter 70 5139730 = 1 ∧ iter 143 46257569 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5139730 ↔ P 46257569 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 5139730 ≠ iter k 46257569 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 557: u = 19 + 557*32 = 17843, B = 10277650, arrivals 106/106. -/
theorem cell4_arrivals :
    iter 106 10277650 = 1 ∧ iter 106 92498849 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10277650 ↔ P 92498849 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 33, value 154514. -/
theorem cell4_meet : iter 33 10277650 = iter 33 92498849 := by
  decide +kernel
/-- Cell 5 at j = 557: u = 3 + 557*64 = 35651, B = 20535058, arrivals 110/110. -/
theorem cell5_arrivals :
    iter 110 20535058 = 1 ∧ iter 110 184815521 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20535058 ↔ P 184815521 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 87, value 3530. -/
theorem cell5_meet : iter 87 20535058 = iter 87 184815521 := by
  decide +kernel
/-- Cell 6 at j = 557: u = 99 + 557*128 = 71395, B = 41123602, arrivals 165/127. -/
theorem cell6_arrivals :
    iter 165 41123602 = 1 ∧ iter 127 370112417 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41123602 ↔ P 370112417 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 164, value 2. -/
theorem cell6_meet : iter 164 41123602 = iter 164 370112417 := by
  decide +kernel
/-- Cell 7 at j = 557: u = 35 + 557*256 = 142627, B = 82153234, arrivals 174/112. -/
theorem cell7_arrivals :
    iter 174 82153234 = 1 ∧ iter 112 739379105 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82153234 ↔ P 739379105 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 173, value 2. -/
theorem cell7_meet : iter 173 82153234 = iter 173 739379105 := by
  decide +kernel
/-- Cell 8 at j = 557: u = 419 + 557*512 = 285603, B = 164507410, arrivals 167/167. -/
theorem cell8_arrivals :
    iter 167 164507410 = 1 ∧ iter 167 1480566689 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 164507410 ↔ P 1480566689 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 69, value 1550. -/
theorem cell8_meet : iter 69 164507410 = iter 69 1480566689 := by
  decide +kernel
/-- Cell 9 at j = 557: u = 675 + 557*1024 = 571043, B = 328920850, arrivals 195/195. -/
theorem cell9_arrivals :
    iter 195 328920850 = 1 ∧ iter 195 2960287649 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 328920850 ↔ P 2960287649 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 35, value 1236242. -/
theorem cell9_meet : iter 35 328920850 = iter 35 2960287649 := by
  decide +kernel
/-- Cell 10 at j = 557: u = 163 + 557*2048 = 1140899, B = 657157906, arrivals 115/112. -/
theorem cell10_arrivals :
    iter 115 657157906 = 1 ∧ iter 112 5914421153 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 657157906 ↔ P 5914421153 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 657157906 ≠ iter k 5914421153 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 557: u = 1187 + 557*4096 = 2282659, B = 1314811666, arrivals 151/216. -/
theorem cell11_arrivals :
    iter 151 1314811666 = 1 ∧ iter 216 11833304993 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1314811666 ↔ P 11833304993 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1314811666 ≠ iter k 11833304993 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 557: u = 7331 + 557*8192 = 4570275, B = 2632478482, arrivals 171/171. -/
theorem cell12_arrivals :
    iter 171 2632478482 = 1 ∧ iter 171 23692306337 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2632478482 ↔ P 23692306337 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 96, value 884. -/
theorem cell12_meet : iter 96 2632478482 = iter 96 23692306337 := by
  decide +kernel
/-- Cell 13 at j = 557: u = 3235 + 557*16384 = 9129123, B = 5258374930, arrivals 118/118. -/
theorem cell13_arrivals :
    iter 118 5258374930 = 1 ∧ iter 118 47325374369 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5258374930 ↔ P 47325374369 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 86, value 22310. -/
theorem cell13_meet : iter 86 5258374930 = iter 86 47325374369 := by
  decide +kernel
/-- Cell 14 at j = 557: u = 11427 + 557*32768 = 18263203, B = 10519605010, arrivals 276/119. -/
theorem cell14_arrivals :
    iter 276 10519605010 = 1 ∧ iter 119 94676445089 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10519605010 ↔ P 94676445089 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 10519605010 ≠ iter k 94676445089 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 557: u = 27811 + 557*131072 = 73034915, B = 42068111122, arrivals 183/183. -/
theorem cell16_arrivals :
    iter 183 42068111122 = 1 ∧ iter 183 378613000097 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42068111122 ↔ P 378613000097 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 92, value 677666. -/
theorem cell16_meet : iter 92 42068111122 = iter 92 378613000097 := by
  decide +kernel
/-- Cell 17 at j = 557: u = 224419 + 557*262144 = 146238627, B = 84233449234, arrivals 157/203. -/
theorem cell17_arrivals :
    iter 157 84233449234 = 1 ∧ iter 203 758101043105 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84233449234 ↔ P 758101043105 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 202, value 2. -/
theorem cell17_meet : iter 202 84233449234 = iter 202 758101043105 := by
  decide +kernel
/-- Cell 18 at j = 557: u = 93347 + 557*524288 = 292121763, B = 168262135570, arrivals 185/185. -/
theorem cell18_arrivals :
    iter 185 168262135570 = 1 ∧ iter 185 1514359220129 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 168262135570 ↔ P 1514359220129 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 51, value 7034699. -/
theorem cell18_meet : iter 51 168262135570 = iter 51 1514359220129 := by
  decide +kernel
/-- Cell 28 at j = 557: u = 409824419 + 557*452984832 = 252722375843, B = 145568088485650, arrivals 163/209. -/
theorem cell28_arrivals :
    iter 163 145568088485650 = 1 ∧ iter 209 1310112796370849 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145568088485650 ↔ P 1310112796370849 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 208, value 2. -/
theorem cell28_meet : iter 208 145568088485650 = iter 208 1310112796370849 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 557: [2, 3, 10, 11, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2570770 ≠ iter k 23136929 ∧
    iter k 5139730 ≠ iter k 46257569 ∧
    iter k 657157906 ≠ iter k 5914421153 ∧
    iter k 1314811666 ≠ iter k 11833304993 ∧
    iter k 10519605010 ≠ iter k 94676445089 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ557
