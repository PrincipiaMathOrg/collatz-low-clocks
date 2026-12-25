set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1307.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1307, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1307 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1307.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1307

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










/-- Cell 0 at j = 1307: u = 0 + 1307*2 = 2614, B = 1505746, arrivals 127/100. -/
theorem cell0_arrivals :
    iter 127 1505746 = 1 ∧ iter 100 13551713 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1505746 ↔ P 13551713 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1505746 ≠ iter k 13551713 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1307: u = 1 + 1307*4 = 5229, B = 3011986, arrivals 63/109. -/
theorem cell1_arrivals :
    iter 63 3011986 = 1 ∧ iter 109 27107873 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3011986 ↔ P 27107873 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 108, value 2. -/
theorem cell1_meet : iter 108 3011986 = iter 108 27107873 := by
  decide +kernel
/-- Cell 2 at j = 1307: u = 7 + 1307*8 = 10463, B = 6026770, arrivals 167/167. -/
theorem cell2_arrivals :
    iter 167 6026770 = 1 ∧ iter 167 54240929 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6026770 ↔ P 54240929 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 90, value 389. -/
theorem cell2_meet : iter 90 6026770 = iter 90 54240929 := by
  decide +kernel
/-- Cell 3 at j = 1307: u = 11 + 1307*16 = 20923, B = 12051730, arrivals 111/149. -/
theorem cell3_arrivals :
    iter 111 12051730 = 1 ∧ iter 149 108465569 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12051730 ↔ P 108465569 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 148, value 2. -/
theorem cell3_meet : iter 148 12051730 = iter 148 108465569 := by
  decide +kernel
/-- Cell 4 at j = 1307: u = 19 + 1307*32 = 41843, B = 24101650, arrivals 112/253. -/
theorem cell4_arrivals :
    iter 112 24101650 = 1 ∧ iter 253 216914849 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24101650 ↔ P 216914849 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 24101650 ≠ iter k 216914849 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1307: u = 3 + 1307*64 = 83651, B = 48183058, arrivals 113/113. -/
theorem cell5_arrivals :
    iter 113 48183058 = 1 ∧ iter 113 433647521 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48183058 ↔ P 433647521 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 42, value 1031393. -/
theorem cell5_meet : iter 42 48183058 = iter 42 433647521 := by
  decide +kernel
/-- Cell 6 at j = 1307: u = 99 + 1307*128 = 167395, B = 96419602, arrivals 133/114. -/
theorem cell6_arrivals :
    iter 133 96419602 = 1 ∧ iter 114 867776417 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96419602 ↔ P 867776417 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 96419602 ≠ iter k 867776417 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1307: u = 35 + 1307*256 = 334627, B = 192745234, arrivals 164/191. -/
theorem cell7_arrivals :
    iter 164 192745234 = 1 ∧ iter 191 1734707105 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 192745234 ↔ P 1734707105 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 192745234 ≠ iter k 1734707105 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1307: u = 419 + 1307*512 = 669603, B = 385691410, arrivals 116/116. -/
theorem cell8_arrivals :
    iter 116 385691410 = 1 ∧ iter 116 3471222689 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 385691410 ↔ P 3471222689 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 61, value 34445. -/
theorem cell8_meet : iter 61 385691410 = iter 61 3471222689 := by
  decide +kernel
/-- Cell 9 at j = 1307: u = 675 + 1307*1024 = 1339043, B = 771288850, arrivals 174/85. -/
theorem cell9_arrivals :
    iter 174 771288850 = 1 ∧ iter 85 6941599649 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 771288850 ↔ P 6941599649 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 771288850 ≠ iter k 6941599649 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1307: u = 163 + 1307*2048 = 2676899, B = 1541893906, arrivals 110/118. -/
theorem cell10_arrivals :
    iter 110 1541893906 = 1 ∧ iter 118 13877045153 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1541893906 ↔ P 13877045153 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 117, value 2. -/
theorem cell10_meet : iter 117 1541893906 = iter 117 13877045153 := by
  decide +kernel
/-- Cell 11 at j = 1307: u = 1187 + 1307*4096 = 5354659, B = 3084283666, arrivals 279/195. -/
theorem cell11_arrivals :
    iter 279 3084283666 = 1 ∧ iter 195 27758552993 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3084283666 ↔ P 27758552993 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 278, value 2. -/
theorem cell11_meet : iter 278 3084283666 = iter 278 27758552993 := by
  decide +kernel
/-- Cell 12 at j = 1307: u = 7331 + 1307*8192 = 10714275, B = 6171422482, arrivals 215/234. -/
theorem cell12_arrivals :
    iter 215 6171422482 = 1 ∧ iter 234 55542802337 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6171422482 ↔ P 55542802337 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6171422482 ≠ iter k 55542802337 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1307: u = 3235 + 1307*16384 = 21417123, B = 12336262930, arrivals 197/189. -/
theorem cell13_arrivals :
    iter 197 12336262930 = 1 ∧ iter 189 111026366369 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12336262930 ↔ P 111026366369 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 196, value 2. -/
theorem cell13_meet : iter 196 12336262930 = iter 196 111026366369 := by
  decide +kernel
/-- Cell 14 at j = 1307: u = 11427 + 1307*32768 = 42839203, B = 24675381010, arrivals 95/198. -/
theorem cell14_arrivals :
    iter 95 24675381010 = 1 ∧ iter 198 222078429089 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24675381010 ↔ P 222078429089 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 24675381010 ≠ iter k 222078429089 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1307: u = 27811 + 1307*131072 = 171338915, B = 98691215122, arrivals 200/200. -/
theorem cell16_arrivals :
    iter 200 98691215122 = 1 ∧ iter 200 888220936097 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98691215122 ↔ P 888220936097 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 195386105. -/
theorem cell16_meet : iter 28 98691215122 = iter 28 888220936097 := by
  decide +kernel
/-- Cell 17 at j = 1307: u = 224419 + 1307*262144 = 342846627, B = 197479657234, arrivals 182/163. -/
theorem cell17_arrivals :
    iter 182 197479657234 = 1 ∧ iter 163 1777316915105 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 197479657234 ↔ P 1777316915105 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 197479657234 ≠ iter k 1777316915105 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1307: u = 93347 + 1307*524288 = 685337763, B = 394754551570, arrivals 164/164. -/
theorem cell18_arrivals :
    iter 164 394754551570 = 1 ∧ iter 164 3552790964129 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 394754551570 ↔ P 3552790964129 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 115, value 402860. -/
theorem cell18_meet : iter 115 394754551570 = iter 115 3552790964129 := by
  decide +kernel
/-- Cell 28 at j = 1307: u = 409824419 + 1307*452984832 = 592460999843, B = 341257535909650, arrivals 272/245. -/
theorem cell28_arrivals :
    iter 272 341257535909650 = 1 ∧ iter 245 3071317823186849 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 341257535909650 ↔ P 3071317823186849 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 341257535909650 ≠ iter k 3071317823186849 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 1307: [0, 4, 6, 7, 9, 12, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1505746 ≠ iter k 13551713 ∧
    iter k 24101650 ≠ iter k 216914849 ∧
    iter k 96419602 ≠ iter k 867776417 ∧
    iter k 192745234 ≠ iter k 1734707105 ∧
    iter k 771288850 ≠ iter k 6941599649 ∧
    iter k 6171422482 ≠ iter k 55542802337 ∧
    iter k 24675381010 ≠ iter k 222078429089 ∧
    iter k 197479657234 ≠ iter k 1777316915105 ∧
    iter k 341257535909650 ≠ iter k 3071317823186849 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell9_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1307
