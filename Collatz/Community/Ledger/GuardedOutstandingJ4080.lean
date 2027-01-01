set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4080.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4080, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4080 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4080.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4080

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










/-- Cell 0 at j = 4080: u = 0 + 4080*2 = 8160, B = 4700242, arrivals 73/73. -/
theorem cell0_arrivals :
    iter 73 4700242 = 1 ∧ iter 73 42302177 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4700242 ↔ P 42302177 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 53, value 3980. -/
theorem cell0_meet : iter 53 4700242 = iter 53 42302177 := by
  decide +kernel
/-- Cell 1 at j = 4080: u = 1 + 4080*4 = 16321, B = 9400978, arrivals 101/117. -/
theorem cell1_arrivals :
    iter 101 9400978 = 1 ∧ iter 117 84608801 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9400978 ↔ P 84608801 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 116, value 2. -/
theorem cell1_meet : iter 116 9400978 = iter 116 84608801 := by
  decide +kernel
/-- Cell 2 at j = 4080: u = 7 + 4080*8 = 32647, B = 18804754, arrivals 102/175. -/
theorem cell2_arrivals :
    iter 102 18804754 = 1 ∧ iter 175 169242785 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18804754 ↔ P 169242785 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18804754 ≠ iter k 169242785 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4080: u = 11 + 4080*16 = 65291, B = 37607698, arrivals 195/92. -/
theorem cell3_arrivals :
    iter 195 37607698 = 1 ∧ iter 92 338469281 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37607698 ↔ P 338469281 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 37607698 ≠ iter k 338469281 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4080: u = 19 + 4080*32 = 130579, B = 75213586, arrivals 77/142. -/
theorem cell4_arrivals :
    iter 77 75213586 = 1 ∧ iter 142 676922273 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75213586 ↔ P 676922273 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 75213586 ≠ iter k 676922273 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4080: u = 3 + 4080*64 = 261123, B = 150406930, arrivals 151/151. -/
theorem cell5_arrivals :
    iter 151 150406930 = 1 ∧ iter 151 1353662369 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150406930 ↔ P 1353662369 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 21, value 12704915. -/
theorem cell5_meet : iter 21 150406930 = iter 21 1353662369 := by
  decide +kernel
/-- Cell 6 at j = 4080: u = 99 + 4080*128 = 522339, B = 300867346, arrivals 79/198. -/
theorem cell6_arrivals :
    iter 79 300867346 = 1 ∧ iter 198 2707806113 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 300867346 ↔ P 2707806113 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 300867346 ≠ iter k 2707806113 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4080: u = 35 + 4080*256 = 1044515, B = 601640722, arrivals 142/142. -/
theorem cell7_arrivals :
    iter 142 601640722 = 1 ∧ iter 142 5414766497 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 601640722 ↔ P 5414766497 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 60232007. -/
theorem cell7_meet : iter 16 601640722 = iter 16 5414766497 := by
  decide +kernel
/-- Cell 8 at j = 4080: u = 419 + 4080*512 = 2089379, B = 1203482386, arrivals 124/124. -/
theorem cell8_arrivals :
    iter 124 1203482386 = 1 ∧ iter 124 10831341473 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1203482386 ↔ P 10831341473 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 90363098. -/
theorem cell8_meet : iter 18 1203482386 = iter 18 10831341473 := by
  decide +kernel
/-- Cell 9 at j = 4080: u = 675 + 4080*1024 = 4178595, B = 2406870802, arrivals 182/285. -/
theorem cell9_arrivals :
    iter 182 2406870802 = 1 ∧ iter 285 21661837217 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2406870802 ↔ P 21661837217 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2406870802 ≠ iter k 21661837217 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 4080: u = 163 + 4080*2048 = 8356003, B = 4813057810, arrivals 213/137. -/
theorem cell10_arrivals :
    iter 213 4813057810 = 1 ∧ iter 137 43317520289 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4813057810 ↔ P 43317520289 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 212, value 2. -/
theorem cell10_meet : iter 212 4813057810 = iter 212 43317520289 := by
  decide +kernel
/-- Cell 11 at j = 4080: u = 1187 + 4080*4096 = 16712867, B = 9626611474, arrivals 130/138. -/
theorem cell11_arrivals :
    iter 130 9626611474 = 1 ∧ iter 138 86639503265 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9626611474 ↔ P 86639503265 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 137, value 2. -/
theorem cell11_meet : iter 137 9626611474 = iter 137 86639503265 := by
  decide +kernel
/-- Cell 12 at j = 4080: u = 7331 + 4080*8192 = 33430691, B = 19256078098, arrivals 112/147. -/
theorem cell12_arrivals :
    iter 112 19256078098 = 1 ∧ iter 147 173304702881 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19256078098 ↔ P 173304702881 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19256078098 ≠ iter k 173304702881 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4080: u = 3235 + 4080*16384 = 66849955, B = 38505574162, arrivals 186/224. -/
theorem cell13_arrivals :
    iter 186 38505574162 = 1 ∧ iter 224 346550167457 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38505574162 ↔ P 346550167457 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 223, value 2. -/
theorem cell13_meet : iter 223 38505574162 = iter 223 346550167457 := by
  decide +kernel
/-- Cell 14 at j = 4080: u = 11427 + 4080*32768 = 133704867, B = 77014003474, arrivals 187/149. -/
theorem cell14_arrivals :
    iter 187 77014003474 = 1 ∧ iter 149 693126031265 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77014003474 ↔ P 693126031265 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 186, value 2. -/
theorem cell14_meet : iter 186 77014003474 = iter 186 693126031265 := by
  decide +kernel
/-- Cell 16 at j = 4080: u = 27811 + 4080*131072 = 534801571, B = 308045704978, arrivals 227/208. -/
theorem cell16_arrivals :
    iter 227 308045704978 = 1 ∧ iter 208 2772411344801 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 308045704978 ↔ P 2772411344801 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 308045704978 ≠ iter k 2772411344801 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4080: u = 224419 + 4080*262144 = 1069771939, B = 616188636946, arrivals 144/155. -/
theorem cell17_arrivals :
    iter 144 616188636946 = 1 ∧ iter 155 5545697732513 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 616188636946 ↔ P 5545697732513 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 616188636946 ≠ iter k 5545697732513 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4080: u = 93347 + 4080*524288 = 2139188387, B = 1232172510994, arrivals 91/191. -/
theorem cell18_arrivals :
    iter 91 1232172510994 = 1 ∧ iter 191 11089552598945 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1232172510994 ↔ P 11089552598945 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 190, value 2. -/
theorem cell18_meet : iter 190 1232172510994 = iter 190 11089552598945 := by
  decide +kernel
/-- Cell 28 at j = 4080: u = 409824419 + 4080*452984832 = 1848587938979, B = 1064786652851986, arrivals 150/150. -/
theorem cell28_arrivals :
    iter 150 1064786652851986 = 1 ∧ iter 150 9583079875667873 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1064786652851986 ↔ P 9583079875667873 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 48, value 118710848882. -/
theorem cell28_meet : iter 48 1064786652851986 = iter 48 9583079875667873 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 4080: [2, 3, 4, 6, 9, 12, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 18804754 ≠ iter k 169242785 ∧
    iter k 37607698 ≠ iter k 338469281 ∧
    iter k 75213586 ≠ iter k 676922273 ∧
    iter k 300867346 ≠ iter k 2707806113 ∧
    iter k 2406870802 ≠ iter k 21661837217 ∧
    iter k 19256078098 ≠ iter k 173304702881 ∧
    iter k 308045704978 ≠ iter k 2772411344801 ∧
    iter k 616188636946 ≠ iter k 5545697732513 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell9_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ4080
