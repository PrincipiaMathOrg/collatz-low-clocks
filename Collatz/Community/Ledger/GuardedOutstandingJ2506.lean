set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2506.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2506, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2506 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2506.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2506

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










/-- Cell 0 at j = 2506: u = 0 + 2506*2 = 5012, B = 2886994, arrivals 101/139. -/
theorem cell0_arrivals :
    iter 101 2886994 = 1 ∧ iter 139 25982945 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2886994 ↔ P 25982945 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 138, value 2. -/
theorem cell0_meet : iter 138 2886994 = iter 138 25982945 := by
  decide +kernel
/-- Cell 1 at j = 2506: u = 1 + 2506*4 = 10025, B = 5774482, arrivals 56/86. -/
theorem cell1_arrivals :
    iter 56 5774482 = 1 ∧ iter 86 51970337 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5774482 ↔ P 51970337 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 85, value 2. -/
theorem cell1_meet : iter 85 5774482 = iter 85 51970337 := by
  decide +kernel
/-- Cell 2 at j = 2506: u = 7 + 2506*8 = 20055, B = 11551762, arrivals 76/106. -/
theorem cell2_arrivals :
    iter 76 11551762 = 1 ∧ iter 106 103965857 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11551762 ↔ P 103965857 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 105, value 2. -/
theorem cell2_meet : iter 105 11551762 = iter 105 103965857 := by
  decide +kernel
/-- Cell 3 at j = 2506: u = 11 + 2506*16 = 40107, B = 23101714, arrivals 115/104. -/
theorem cell3_arrivals :
    iter 115 23101714 = 1 ∧ iter 104 207915425 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23101714 ↔ P 207915425 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 23101714 ≠ iter k 207915425 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2506: u = 19 + 2506*32 = 80211, B = 46201618, arrivals 108/154. -/
theorem cell4_arrivals :
    iter 108 46201618 = 1 ∧ iter 154 415814561 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46201618 ↔ P 415814561 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 153, value 2. -/
theorem cell4_meet : iter 153 46201618 = iter 153 415814561 := by
  decide +kernel
/-- Cell 5 at j = 2506: u = 3 + 2506*64 = 160387, B = 92382994, arrivals 106/106. -/
theorem cell5_arrivals :
    iter 106 92382994 = 1 ∧ iter 106 831446945 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92382994 ↔ P 831446945 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 44, value 494381. -/
theorem cell5_meet : iter 44 92382994 = iter 44 831446945 := by
  decide +kernel
/-- Cell 6 at j = 2506: u = 99 + 2506*128 = 320867, B = 184819474, arrivals 110/140. -/
theorem cell6_arrivals :
    iter 110 184819474 = 1 ∧ iter 140 1663375265 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 184819474 ↔ P 1663375265 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 139, value 2. -/
theorem cell6_meet : iter 139 184819474 = iter 139 1663375265 := by
  decide +kernel
/-- Cell 7 at j = 2506: u = 35 + 2506*256 = 641571, B = 369544978, arrivals 146/211. -/
theorem cell7_arrivals :
    iter 146 369544978 = 1 ∧ iter 211 3325904801 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 369544978 ↔ P 3325904801 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 369544978 ≠ iter k 3325904801 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2506: u = 419 + 2506*512 = 1283491, B = 739290898, arrivals 128/128. -/
theorem cell8_arrivals :
    iter 128 739290898 = 1 ∧ iter 128 6653618081 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 739290898 ↔ P 6653618081 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 82, value 50186. -/
theorem cell8_meet : iter 82 739290898 = iter 82 6653618081 := by
  decide +kernel
/-- Cell 9 at j = 2506: u = 675 + 2506*1024 = 2566819, B = 1478487826, arrivals 129/129. -/
theorem cell9_arrivals :
    iter 129 1478487826 = 1 ∧ iter 129 13306390433 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1478487826 ↔ P 13306390433 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 105, value 236. -/
theorem cell9_meet : iter 105 1478487826 = iter 105 13306390433 := by
  decide +kernel
/-- Cell 10 at j = 2506: u = 163 + 2506*2048 = 5132451, B = 2956291858, arrivals 149/141. -/
theorem cell10_arrivals :
    iter 149 2956291858 = 1 ∧ iter 141 26606626721 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2956291858 ↔ P 26606626721 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 148, value 2. -/
theorem cell10_meet : iter 148 2956291858 = iter 148 26606626721 := by
  decide +kernel
/-- Cell 11 at j = 2506: u = 1187 + 2506*4096 = 10265763, B = 5913079570, arrivals 145/145. -/
theorem cell11_arrivals :
    iter 145 5913079570 = 1 ∧ iter 145 53217716129 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5913079570 ↔ P 53217716129 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 37, value 50004344. -/
theorem cell11_meet : iter 37 5913079570 = iter 37 53217716129 := by
  decide +kernel
/-- Cell 12 at j = 2506: u = 7331 + 2506*8192 = 20536483, B = 11829014290, arrivals 116/254. -/
theorem cell12_arrivals :
    iter 116 11829014290 = 1 ∧ iter 254 106461128609 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11829014290 ↔ P 106461128609 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 253, value 2. -/
theorem cell12_meet : iter 253 11829014290 = iter 253 106461128609 := by
  decide +kernel
/-- Cell 13 at j = 2506: u = 3235 + 2506*16384 = 41061539, B = 23651446546, arrivals 152/236. -/
theorem cell13_arrivals :
    iter 152 23651446546 = 1 ∧ iter 236 212863018913 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23651446546 ↔ P 212863018913 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 235, value 2. -/
theorem cell13_meet : iter 235 23651446546 = iter 235 212863018913 := by
  decide +kernel
/-- Cell 14 at j = 2506: u = 11427 + 2506*32768 = 82128035, B = 47305748242, arrivals 145/237. -/
theorem cell14_arrivals :
    iter 145 47305748242 = 1 ∧ iter 237 425751734177 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47305748242 ↔ P 425751734177 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 236, value 2. -/
theorem cell14_meet : iter 236 47305748242 = iter 236 425751734177 := by
  decide +kernel
/-- Cell 16 at j = 2506: u = 27811 + 2506*131072 = 328494243, B = 189212684050, arrivals 147/147. -/
theorem cell16_arrivals :
    iter 147 189212684050 = 1 ∧ iter 147 1702914156449 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 189212684050 ↔ P 1702914156449 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 85, value 6608. -/
theorem cell16_meet : iter 85 189212684050 = iter 85 1702914156449 := by
  decide +kernel
/-- Cell 17 at j = 2506: u = 224419 + 2506*262144 = 657157283, B = 378522595090, arrivals 121/121. -/
theorem cell17_arrivals :
    iter 121 378522595090 = 1 ∧ iter 121 3406703355809 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 378522595090 ↔ P 3406703355809 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 104, value 497. -/
theorem cell17_meet : iter 104 378522595090 = iter 104 3406703355809 := by
  decide +kernel
/-- Cell 18 at j = 2506: u = 93347 + 2506*524288 = 1313959075, B = 756840427282, arrivals 241/268. -/
theorem cell18_arrivals :
    iter 241 756840427282 = 1 ∧ iter 268 6811563845537 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 756840427282 ↔ P 6811563845537 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 756840427282 ≠ iter k 6811563845537 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2506: u = 409824419 + 2506*452984832 = 1135589813411, B = 654099732524818, arrivals 173/284. -/
theorem cell28_arrivals :
    iter 173 654099732524818 = 1 ∧ iter 284 5886897592723361 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 654099732524818 ↔ P 5886897592723361 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 654099732524818 ≠ iter k 5886897592723361 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 4 opposite-parity cells at j = 2506: [3, 7, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 23101714 ≠ iter k 207915425 ∧
    iter k 369544978 ≠ iter k 3325904801 ∧
    iter k 756840427282 ≠ iter k 6811563845537 ∧
    iter k 654099732524818 ≠ iter k 5886897592723361 :=
  ⟨cell3_never_meet k, cell7_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2506
