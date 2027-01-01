set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3953.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3953, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3953 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3953.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3953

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










/-- Cell 0 at j = 3953: u = 0 + 3953*2 = 7906, B = 4553938, arrivals 157/138. -/
theorem cell0_arrivals :
    iter 157 4553938 = 1 ∧ iter 138 40985441 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4553938 ↔ P 40985441 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4553938 ≠ iter k 40985441 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3953: u = 1 + 3953*4 = 15813, B = 9108370, arrivals 74/101. -/
theorem cell1_arrivals :
    iter 74 9108370 = 1 ∧ iter 101 81975329 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9108370 ↔ P 81975329 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9108370 ≠ iter k 81975329 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3953: u = 7 + 3953*8 = 31631, B = 18219538, arrivals 110/167. -/
theorem cell2_arrivals :
    iter 110 18219538 = 1 ∧ iter 167 163975841 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18219538 ↔ P 163975841 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18219538 ≠ iter k 163975841 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3953: u = 11 + 3953*16 = 63259, B = 36437266, arrivals 95/95. -/
theorem cell3_arrivals :
    iter 95 36437266 = 1 ∧ iter 95 327935393 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36437266 ↔ P 327935393 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 69, value 3089. -/
theorem cell3_meet : iter 69 36437266 = iter 69 327935393 := by
  decide +kernel
/-- Cell 4 at j = 3953: u = 19 + 3953*32 = 126515, B = 72872722, arrivals 112/112. -/
theorem cell4_arrivals :
    iter 112 72872722 = 1 ∧ iter 112 655854497 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72872722 ↔ P 655854497 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 28, value 3895328. -/
theorem cell4_meet : iter 28 72872722 = iter 28 655854497 := by
  decide +kernel
/-- Cell 5 at j = 3953: u = 3 + 3953*64 = 252995, B = 145725202, arrivals 170/162. -/
theorem cell5_arrivals :
    iter 170 145725202 = 1 ∧ iter 162 1311526817 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145725202 ↔ P 1311526817 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 169, value 2. -/
theorem cell5_meet : iter 169 145725202 = iter 169 1311526817 := by
  decide +kernel
/-- Cell 6 at j = 3953: u = 99 + 3953*128 = 506083, B = 291503890, arrivals 98/95. -/
theorem cell6_arrivals :
    iter 98 291503890 = 1 ∧ iter 95 2623535009 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 291503890 ↔ P 2623535009 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 291503890 ≠ iter k 2623535009 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3953: u = 35 + 3953*256 = 1012003, B = 582913810, arrivals 164/164. -/
theorem cell7_arrivals :
    iter 164 582913810 = 1 ∧ iter 164 5246224289 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 582913810 ↔ P 5246224289 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 87535802. -/
theorem cell7_meet : iter 17 582913810 = iter 17 5246224289 := by
  decide +kernel
/-- Cell 8 at j = 3953: u = 419 + 3953*512 = 2024355, B = 1166028562, arrivals 181/181. -/
theorem cell8_arrivals :
    iter 181 1166028562 = 1 ∧ iter 181 10494257057 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1166028562 ↔ P 10494257057 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 98494751. -/
theorem cell8_meet : iter 21 1166028562 = iter 21 10494257057 := by
  decide +kernel
/-- Cell 9 at j = 3953: u = 675 + 3953*1024 = 4048547, B = 2331963154, arrivals 136/136. -/
theorem cell9_arrivals :
    iter 136 2331963154 = 1 ∧ iter 136 20987668385 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2331963154 ↔ P 20987668385 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 22, value 98490782. -/
theorem cell9_meet : iter 22 2331963154 = iter 22 20987668385 := by
  decide +kernel
/-- Cell 10 at j = 3953: u = 163 + 3953*2048 = 8095907, B = 4663242514, arrivals 156/151. -/
theorem cell10_arrivals :
    iter 156 4663242514 = 1 ∧ iter 151 41969182625 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4663242514 ↔ P 41969182625 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4663242514 ≠ iter k 41969182625 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3953: u = 1187 + 3953*4096 = 16192675, B = 9326980882, arrivals 176/138. -/
theorem cell11_arrivals :
    iter 176 9326980882 = 1 ∧ iter 138 83942827937 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9326980882 ↔ P 83942827937 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 175, value 2. -/
theorem cell11_meet : iter 175 9326980882 = iter 175 83942827937 := by
  decide +kernel
/-- Cell 12 at j = 3953: u = 7331 + 3953*8192 = 32390307, B = 18656816914, arrivals 177/139. -/
theorem cell12_arrivals :
    iter 177 18656816914 = 1 ∧ iter 139 167911352225 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18656816914 ↔ P 167911352225 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 176, value 2. -/
theorem cell12_meet : iter 176 18656816914 = iter 176 167911352225 := by
  decide +kernel
/-- Cell 13 at j = 3953: u = 3235 + 3953*16384 = 64769187, B = 37307051794, arrivals 154/154. -/
theorem cell13_arrivals :
    iter 154 37307051794 = 1 ∧ iter 154 335763466145 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37307051794 ↔ P 335763466145 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 119, value 192746. -/
theorem cell13_meet : iter 119 37307051794 = iter 119 335763466145 := by
  decide +kernel
/-- Cell 14 at j = 3953: u = 11427 + 3953*32768 = 129543331, B = 74616958738, arrivals 263/171. -/
theorem cell14_arrivals :
    iter 263 74616958738 = 1 ∧ iter 171 671552628641 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74616958738 ↔ P 671552628641 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 262, value 2. -/
theorem cell14_meet : iter 262 74616958738 = iter 262 671552628641 := by
  decide +kernel
/-- Cell 16 at j = 3953: u = 27811 + 3953*131072 = 518155427, B = 298457526034, arrivals 162/162. -/
theorem cell16_arrivals :
    iter 162 298457526034 = 1 ∧ iter 162 2686117734305 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 298457526034 ↔ P 2686117734305 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 38, value 140218085. -/
theorem cell16_meet : iter 38 298457526034 = iter 38 2686117734305 := by
  decide +kernel
/-- Cell 17 at j = 3953: u = 224419 + 3953*262144 = 1036479651, B = 597012279058, arrivals 174/109. -/
theorem cell17_arrivals :
    iter 174 597012279058 = 1 ∧ iter 109 5373110511521 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 597012279058 ↔ P 5373110511521 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 597012279058 ≠ iter k 5373110511521 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3953: u = 93347 + 3953*524288 = 2072603811, B = 1193819795218, arrivals 213/159. -/
theorem cell18_arrivals :
    iter 213 1193819795218 = 1 ∧ iter 159 10744378156961 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1193819795218 ↔ P 10744378156961 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 212, value 2. -/
theorem cell18_meet : iter 212 1193819795218 = iter 212 10744378156961 := by
  decide +kernel
/-- Cell 28 at j = 3953: u = 409824419 + 3953*452984832 = 1791058865315, B = 1031649906421522, arrivals 218/218. -/
theorem cell28_arrivals :
    iter 218 1031649906421522 = 1 ∧ iter 218 9284849157793697 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1031649906421522 ↔ P 9284849157793697 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 38, value 161559530867. -/
theorem cell28_meet : iter 38 1031649906421522 = iter 38 9284849157793697 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3953: [0, 1, 2, 6, 10, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4553938 ≠ iter k 40985441 ∧
    iter k 9108370 ≠ iter k 81975329 ∧
    iter k 18219538 ≠ iter k 163975841 ∧
    iter k 291503890 ≠ iter k 2623535009 ∧
    iter k 4663242514 ≠ iter k 41969182625 ∧
    iter k 597012279058 ≠ iter k 5373110511521 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell6_never_meet k, cell10_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3953
