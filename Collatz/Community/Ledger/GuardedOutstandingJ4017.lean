set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4017.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4017, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4017 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4017.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4017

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










/-- Cell 0 at j = 4017: u = 0 + 4017*2 = 8034, B = 4627666, arrivals 211/165. -/
theorem cell0_arrivals :
    iter 211 4627666 = 1 ∧ iter 165 41648993 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4627666 ↔ P 41648993 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 210, value 2. -/
theorem cell0_meet : iter 210 4627666 = iter 210 41648993 := by
  decide +kernel
/-- Cell 1 at j = 4017: u = 1 + 4017*4 = 16069, B = 9255826, arrivals 93/123. -/
theorem cell1_arrivals :
    iter 93 9255826 = 1 ∧ iter 123 83302433 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9255826 ↔ P 83302433 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 122, value 2. -/
theorem cell1_meet : iter 122 9255826 = iter 122 83302433 := by
  decide +kernel
/-- Cell 2 at j = 4017: u = 7 + 4017*8 = 32143, B = 18514450, arrivals 121/110. -/
theorem cell2_arrivals :
    iter 121 18514450 = 1 ∧ iter 110 166630049 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18514450 ↔ P 166630049 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18514450 ≠ iter k 166630049 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4017: u = 11 + 4017*16 = 64283, B = 37027090, arrivals 95/111. -/
theorem cell3_arrivals :
    iter 95 37027090 = 1 ∧ iter 111 333243809 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37027090 ↔ P 333243809 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 110, value 2. -/
theorem cell3_meet : iter 110 37027090 = iter 110 333243809 := by
  decide +kernel
/-- Cell 4 at j = 4017: u = 19 + 4017*32 = 128563, B = 74052370, arrivals 96/142. -/
theorem cell4_arrivals :
    iter 96 74052370 = 1 ∧ iter 142 666471329 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74052370 ↔ P 666471329 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 141, value 2. -/
theorem cell4_meet : iter 141 74052370 = iter 141 666471329 := by
  decide +kernel
/-- Cell 5 at j = 4017: u = 3 + 4017*64 = 257091, B = 148084498, arrivals 159/132. -/
theorem cell5_arrivals :
    iter 159 148084498 = 1 ∧ iter 132 1332760481 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148084498 ↔ P 1332760481 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 148084498 ≠ iter k 1332760481 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 4017: u = 99 + 4017*128 = 514275, B = 296222482, arrivals 60/60. -/
theorem cell6_arrivals :
    iter 60 296222482 = 1 ∧ iter 60 2666002337 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 296222482 ↔ P 2666002337 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 23, value 18766496. -/
theorem cell6_meet : iter 23 296222482 = iter 23 2666002337 := by
  decide +kernel
/-- Cell 7 at j = 4017: u = 35 + 4017*256 = 1028387, B = 592350994, arrivals 153/153. -/
theorem cell7_arrivals :
    iter 153 592350994 = 1 ∧ iter 153 5331158945 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 592350994 ↔ P 5331158945 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 88952978. -/
theorem cell7_meet : iter 17 592350994 = iter 17 5331158945 := by
  decide +kernel
/-- Cell 8 at j = 4017: u = 419 + 4017*512 = 2057123, B = 1184902930, arrivals 116/116. -/
theorem cell8_arrivals :
    iter 116 1184902930 = 1 ∧ iter 116 10664126369 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1184902930 ↔ P 10664126369 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 100089074. -/
theorem cell8_meet : iter 21 1184902930 = iter 21 10664126369 := by
  decide +kernel
/-- Cell 9 at j = 4017: u = 675 + 4017*1024 = 4114083, B = 2369711890, arrivals 101/101. -/
theorem cell9_arrivals :
    iter 101 2369711890 = 1 ∧ iter 101 21327407009 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2369711890 ↔ P 21327407009 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 22, value 100085105. -/
theorem cell9_meet : iter 22 2369711890 = iter 22 21327407009 := by
  decide +kernel
/-- Cell 10 at j = 4017: u = 163 + 4017*2048 = 8226979, B = 4738739986, arrivals 137/240. -/
theorem cell10_arrivals :
    iter 137 4738739986 = 1 ∧ iter 240 42648659873 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4738739986 ↔ P 42648659873 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4738739986 ≠ iter k 42648659873 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4017: u = 1187 + 4017*4096 = 16454819, B = 9477975826, arrivals 165/133. -/
theorem cell11_arrivals :
    iter 165 9477975826 = 1 ∧ iter 133 85301782433 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9477975826 ↔ P 85301782433 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 164, value 2. -/
theorem cell11_meet : iter 164 9477975826 = iter 164 85301782433 := by
  decide +kernel
/-- Cell 12 at j = 4017: u = 7331 + 4017*8192 = 32914595, B = 18958806802, arrivals 131/234. -/
theorem cell12_arrivals :
    iter 131 18958806802 = 1 ∧ iter 234 170629261217 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18958806802 ↔ P 170629261217 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18958806802 ≠ iter k 170629261217 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4017: u = 3235 + 4017*16384 = 65817763, B = 37911031570, arrivals 243/159. -/
theorem cell13_arrivals :
    iter 243 37911031570 = 1 ∧ iter 159 341199284129 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37911031570 ↔ P 341199284129 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 242, value 2. -/
theorem cell13_meet : iter 242 37911031570 = iter 242 341199284129 := by
  decide +kernel
/-- Cell 14 at j = 4017: u = 11427 + 4017*32768 = 131640483, B = 75824918290, arrivals 179/160. -/
theorem cell14_arrivals :
    iter 179 75824918290 = 1 ∧ iter 160 682424264609 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75824918290 ↔ P 682424264609 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 75824918290 ≠ iter k 682424264609 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4017: u = 27811 + 4017*131072 = 526544035, B = 303289364242, arrivals 227/227. -/
theorem cell16_arrivals :
    iter 227 303289364242 = 1 ∧ iter 227 2729604278177 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 303289364242 ↔ P 2729604278177 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 53, value 28529804. -/
theorem cell16_meet : iter 53 303289364242 = iter 53 2729604278177 := by
  decide +kernel
/-- Cell 17 at j = 4017: u = 224419 + 4017*262144 = 1053256867, B = 606675955474, arrivals 182/109. -/
theorem cell17_arrivals :
    iter 182 606675955474 = 1 ∧ iter 109 5460083599265 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 606675955474 ↔ P 5460083599265 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 606675955474 ≠ iter k 5460083599265 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4017: u = 93347 + 4017*524288 = 2106158243, B = 1213147148050, arrivals 248/164. -/
theorem cell18_arrivals :
    iter 248 1213147148050 = 1 ∧ iter 164 10918324332449 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1213147148050 ↔ P 10918324332449 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 247, value 2. -/
theorem cell18_meet : iter 247 1213147148050 = iter 247 10918324332449 := by
  decide +kernel
/-- Cell 28 at j = 4017: u = 409824419 + 4017*452984832 = 1820049894563, B = 1048348739268370, arrivals 169/169. -/
theorem cell28_arrivals :
    iter 169 1048348739268370 = 1 ∧ iter 169 9435138653415329 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1048348739268370 ↔ P 9435138653415329 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 66, value 8775764489. -/
theorem cell28_meet : iter 66 1048348739268370 = iter 66 9435138653415329 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 4017: [2, 5, 10, 12, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 18514450 ≠ iter k 166630049 ∧
    iter k 148084498 ≠ iter k 1332760481 ∧
    iter k 4738739986 ≠ iter k 42648659873 ∧
    iter k 18958806802 ≠ iter k 170629261217 ∧
    iter k 75824918290 ≠ iter k 682424264609 ∧
    iter k 606675955474 ≠ iter k 5460083599265 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ4017
