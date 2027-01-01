set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3539.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3539, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3539 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3539.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3539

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










/-- Cell 0 at j = 3539: u = 0 + 3539*2 = 7078, B = 4077010, arrivals 130/130. -/
theorem cell0_arrivals :
    iter 130 4077010 = 1 ∧ iter 130 36693089 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4077010 ↔ P 36693089 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 52, value 6905. -/
theorem cell0_meet : iter 52 4077010 = iter 52 36693089 := by
  decide +kernel
/-- Cell 1 at j = 3539: u = 1 + 3539*4 = 14157, B = 8154514, arrivals 61/61. -/
theorem cell1_arrivals :
    iter 61 8154514 = 1 ∧ iter 61 73390625 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8154514 ↔ P 73390625 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 36, value 45974. -/
theorem cell1_meet : iter 36 8154514 = iter 36 73390625 := by
  decide +kernel
/-- Cell 2 at j = 3539: u = 7 + 3539*8 = 28319, B = 16311826, arrivals 78/132. -/
theorem cell2_arrivals :
    iter 78 16311826 = 1 ∧ iter 132 146806433 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16311826 ↔ P 146806433 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 131, value 2. -/
theorem cell2_meet : iter 131 16311826 = iter 131 146806433 := by
  decide +kernel
/-- Cell 3 at j = 3539: u = 11 + 3539*16 = 56635, B = 32621842, arrivals 133/236. -/
theorem cell3_arrivals :
    iter 133 32621842 = 1 ∧ iter 236 293596577 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32621842 ↔ P 293596577 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 32621842 ≠ iter k 293596577 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3539: u = 19 + 3539*32 = 113267, B = 65241874, arrivals 153/64. -/
theorem cell4_arrivals :
    iter 153 65241874 = 1 ∧ iter 64 587176865 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65241874 ↔ P 587176865 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 65241874 ≠ iter k 587176865 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3539: u = 3 + 3539*64 = 226499, B = 130463506, arrivals 154/200. -/
theorem cell5_arrivals :
    iter 154 130463506 = 1 ∧ iter 200 1174171553 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130463506 ↔ P 1174171553 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 199, value 2. -/
theorem cell5_meet : iter 199 130463506 = iter 199 1174171553 := by
  decide +kernel
/-- Cell 6 at j = 3539: u = 99 + 3539*128 = 453091, B = 260980498, arrivals 136/174. -/
theorem cell6_arrivals :
    iter 136 260980498 = 1 ∧ iter 174 2348824481 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 260980498 ↔ P 2348824481 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 173, value 2. -/
theorem cell6_meet : iter 173 260980498 = iter 173 2348824481 := by
  decide +kernel
/-- Cell 7 at j = 3539: u = 35 + 3539*256 = 906019, B = 521867026, arrivals 164/164. -/
theorem cell7_arrivals :
    iter 164 521867026 = 1 ∧ iter 164 4696803233 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 521867026 ↔ P 4696803233 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 176329001. -/
theorem cell7_meet : iter 19 521867026 = iter 19 4696803233 := by
  decide +kernel
/-- Cell 8 at j = 3539: u = 419 + 3539*512 = 1812387, B = 1043934994, arrivals 92/279. -/
theorem cell8_arrivals :
    iter 92 1043934994 = 1 ∧ iter 279 9395414945 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1043934994 ↔ P 9395414945 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1043934994 ≠ iter k 9395414945 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3539: u = 675 + 3539*1024 = 3624611, B = 2087776018, arrivals 101/166. -/
theorem cell9_arrivals :
    iter 101 2087776018 = 1 ∧ iter 166 18789984161 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2087776018 ↔ P 18789984161 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2087776018 ≠ iter k 18789984161 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3539: u = 163 + 3539*2048 = 7248035, B = 4174868242, arrivals 102/102. -/
theorem cell10_arrivals :
    iter 102 4174868242 = 1 ∧ iter 102 37573814177 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4174868242 ↔ P 37573814177 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 56, value 441812. -/
theorem cell10_meet : iter 56 4174868242 = iter 56 37573814177 := by
  decide +kernel
/-- Cell 11 at j = 3539: u = 1187 + 3539*4096 = 14496931, B = 8350232338, arrivals 160/144. -/
theorem cell11_arrivals :
    iter 160 8350232338 = 1 ∧ iter 144 75152091041 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8350232338 ↔ P 75152091041 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 159, value 2. -/
theorem cell11_meet : iter 159 8350232338 = iter 159 75152091041 := by
  decide +kernel
/-- Cell 12 at j = 3539: u = 7331 + 3539*8192 = 28998819, B = 16703319826, arrivals 142/142. -/
theorem cell12_arrivals :
    iter 142 16703319826 = 1 ∧ iter 142 150329878433 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16703319826 ↔ P 150329878433 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 83, value 20999. -/
theorem cell12_meet : iter 83 16703319826 = iter 83 150329878433 := by
  decide +kernel
/-- Cell 13 at j = 3539: u = 3235 + 3539*16384 = 57986211, B = 33400057618, arrivals 170/170. -/
theorem cell13_arrivals :
    iter 170 33400057618 = 1 ∧ iter 170 300600518561 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33400057618 ↔ P 300600518561 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 75, value 132698. -/
theorem cell13_meet : iter 75 33400057618 = iter 75 300600518561 := by
  decide +kernel
/-- Cell 14 at j = 3539: u = 11427 + 3539*32768 = 115977379, B = 66802970386, arrivals 144/144. -/
theorem cell14_arrivals :
    iter 144 66802970386 = 1 ∧ iter 144 601226733473 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66802970386 ↔ P 601226733473 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 79, value 1343621. -/
theorem cell14_meet : iter 79 66802970386 = iter 79 601226733473 := by
  decide +kernel
/-- Cell 16 at j = 3539: u = 27811 + 3539*131072 = 463891619, B = 267201572626, arrivals 149/149. -/
theorem cell16_arrivals :
    iter 149 267201572626 = 1 ∧ iter 149 2404814153633 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 267201572626 ↔ P 2404814153633 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 1190245934. -/
theorem cell16_meet : iter 30 267201572626 = iter 30 2404814153633 := by
  decide +kernel
/-- Cell 17 at j = 3539: u = 224419 + 3539*262144 = 927952035, B = 534500372242, arrivals 174/185. -/
theorem cell17_arrivals :
    iter 174 534500372242 = 1 ∧ iter 185 4810503350177 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 534500372242 ↔ P 4810503350177 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 534500372242 ≠ iter k 4810503350177 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3539: u = 93347 + 3539*524288 = 1855548579, B = 1068795981586, arrivals 113/151. -/
theorem cell18_arrivals :
    iter 113 1068795981586 = 1 ∧ iter 151 9619163834273 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1068795981586 ↔ P 9619163834273 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 150, value 2. -/
theorem cell18_meet : iter 150 1068795981586 = iter 150 9619163834273 := by
  decide +kernel
/-- Cell 28 at j = 3539: u = 409824419 + 3539*452984832 = 1603523144867, B = 923629331443474, arrivals 153/191. -/
theorem cell28_arrivals :
    iter 153 923629331443474 = 1 ∧ iter 191 8312663982991265 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 923629331443474 ↔ P 8312663982991265 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 190, value 2. -/
theorem cell28_meet : iter 190 923629331443474 = iter 190 8312663982991265 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3539: [3, 4, 8, 9, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 32621842 ≠ iter k 293596577 ∧
    iter k 65241874 ≠ iter k 587176865 ∧
    iter k 1043934994 ≠ iter k 9395414945 ∧
    iter k 2087776018 ≠ iter k 18789984161 ∧
    iter k 534500372242 ≠ iter k 4810503350177 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell8_never_meet k, cell9_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3539
