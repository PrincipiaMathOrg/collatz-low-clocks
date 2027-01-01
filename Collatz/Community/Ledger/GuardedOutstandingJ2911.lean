set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2911.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2911, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2911 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2911.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2911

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










/-- Cell 0 at j = 2911: u = 0 + 2911*2 = 5822, B = 3353554, arrivals 82/82. -/
theorem cell0_arrivals :
    iter 82 3353554 = 1 ∧ iter 82 30181985 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3353554 ↔ P 30181985 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 53, value 25553. -/
theorem cell0_meet : iter 53 3353554 = iter 53 30181985 := by
  decide +kernel
/-- Cell 1 at j = 2911: u = 1 + 2911*4 = 11645, B = 6707602, arrivals 91/80. -/
theorem cell1_arrivals :
    iter 91 6707602 = 1 ∧ iter 80 60368417 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6707602 ↔ P 60368417 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6707602 ≠ iter k 60368417 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2911: u = 7 + 2911*8 = 23295, B = 13418002, arrivals 157/81. -/
theorem cell2_arrivals :
    iter 157 13418002 = 1 ∧ iter 81 120762017 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13418002 ↔ P 120762017 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 156, value 2. -/
theorem cell2_meet : iter 156 13418002 = iter 156 120762017 := by
  decide +kernel
/-- Cell 3 at j = 2911: u = 11 + 2911*16 = 46587, B = 26834194, arrivals 139/82. -/
theorem cell3_arrivals :
    iter 139 26834194 = 1 ∧ iter 82 241507745 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26834194 ↔ P 241507745 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 26834194 ≠ iter k 241507745 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2911: u = 19 + 2911*32 = 93171, B = 53666578, arrivals 94/186. -/
theorem cell4_arrivals :
    iter 94 53666578 = 1 ∧ iter 186 482999201 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53666578 ↔ P 482999201 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 185, value 2. -/
theorem cell4_meet : iter 185 53666578 = iter 185 482999201 := by
  decide +kernel
/-- Cell 5 at j = 2911: u = 3 + 2911*64 = 186307, B = 107312914, arrivals 114/114. -/
theorem cell5_arrivals :
    iter 114 107312914 = 1 ∧ iter 114 965816225 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107312914 ↔ P 965816225 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 63, value 582113. -/
theorem cell5_meet : iter 63 107312914 = iter 63 965816225 := by
  decide +kernel
/-- Cell 6 at j = 2911: u = 99 + 2911*128 = 372707, B = 214679314, arrivals 207/207. -/
theorem cell6_arrivals :
    iter 207 214679314 = 1 ∧ iter 207 1932113825 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 214679314 ↔ P 1932113825 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 39, value 4084769. -/
theorem cell6_meet : iter 39 214679314 = iter 39 1932113825 := by
  decide +kernel
/-- Cell 7 at j = 2911: u = 35 + 2911*256 = 745251, B = 429264658, arrivals 151/151. -/
theorem cell7_arrivals :
    iter 151 429264658 = 1 ∧ iter 151 3863381921 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 429264658 ↔ P 3863381921 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 96693608. -/
theorem cell7_meet : iter 18 429264658 = iter 18 3863381921 := by
  decide +kernel
/-- Cell 8 at j = 2911: u = 419 + 2911*512 = 1490851, B = 858730258, arrivals 90/152. -/
theorem cell8_arrivals :
    iter 90 858730258 = 1 ∧ iter 152 7728572321 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 858730258 ↔ P 7728572321 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 151, value 2. -/
theorem cell8_meet : iter 151 858730258 = iter 151 7728572321 := by
  decide +kernel
/-- Cell 9 at j = 2911: u = 675 + 2911*1024 = 2981539, B = 1717366546, arrivals 88/88. -/
theorem cell9_arrivals :
    iter 88 1717366546 = 1 ∧ iter 88 15456298913 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1717366546 ↔ P 15456298913 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 29, value 15299975. -/
theorem cell9_meet : iter 29 1717366546 = iter 29 15456298913 := by
  decide +kernel
/-- Cell 10 at j = 2911: u = 163 + 2911*2048 = 5961891, B = 3434049298, arrivals 92/173. -/
theorem cell10_arrivals :
    iter 92 3434049298 = 1 ∧ iter 173 30906443681 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3434049298 ↔ P 30906443681 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3434049298 ≠ iter k 30906443681 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2911: u = 1187 + 2911*4096 = 11924643, B = 6868594450, arrivals 193/166. -/
theorem cell11_arrivals :
    iter 193 6868594450 = 1 ∧ iter 166 61817350049 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6868594450 ↔ P 61817350049 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6868594450 ≠ iter k 61817350049 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2911: u = 7331 + 2911*8192 = 23854243, B = 13740044050, arrivals 156/167. -/
theorem cell12_arrivals :
    iter 156 13740044050 = 1 ∧ iter 167 123660396449 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13740044050 ↔ P 123660396449 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13740044050 ≠ iter k 123660396449 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2911: u = 3235 + 2911*16384 = 47697059, B = 27473506066, arrivals 195/130. -/
theorem cell13_arrivals :
    iter 195 27473506066 = 1 ∧ iter 130 247261554593 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27473506066 ↔ P 247261554593 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 27473506066 ≠ iter k 247261554593 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2911: u = 11427 + 2911*32768 = 95399075, B = 54949867282, arrivals 131/142. -/
theorem cell14_arrivals :
    iter 131 54949867282 = 1 ∧ iter 142 494548805537 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54949867282 ↔ P 494548805537 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 54949867282 ≠ iter k 494548805537 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2911: u = 27811 + 2911*131072 = 381578403, B = 219789160210, arrivals 160/133. -/
theorem cell16_arrivals :
    iter 160 219789160210 = 1 ∧ iter 133 1978102441889 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 219789160210 ↔ P 1978102441889 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 219789160210 ≠ iter k 1978102441889 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2911: u = 224419 + 2911*262144 = 763325603, B = 439675547410, arrivals 172/180. -/
theorem cell17_arrivals :
    iter 172 439675547410 = 1 ∧ iter 180 3957079926689 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 439675547410 ↔ P 3957079926689 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 179, value 2. -/
theorem cell17_meet : iter 179 439675547410 = iter 179 3957079926689 := by
  decide +kernel
/-- Cell 18 at j = 2911: u = 93347 + 2911*524288 = 1526295715, B = 879146331922, arrivals 173/181. -/
theorem cell18_arrivals :
    iter 173 879146331922 = 1 ∧ iter 181 7912316987297 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 879146331922 ↔ P 7912316987297 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 180, value 2. -/
theorem cell18_meet : iter 180 879146331922 = iter 180 7912316987297 := by
  decide +kernel
/-- Cell 28 at j = 2911: u = 409824419 + 2911*452984832 = 1319048670371, B = 759772034133778, arrivals 167/270. -/
theorem cell28_arrivals :
    iter 167 759772034133778 = 1 ∧ iter 270 6837948307204001 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 759772034133778 ↔ P 6837948307204001 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 759772034133778 ≠ iter k 6837948307204001 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 2911: [1, 3, 10, 11, 12, 13, 14, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6707602 ≠ iter k 60368417 ∧
    iter k 26834194 ≠ iter k 241507745 ∧
    iter k 3434049298 ≠ iter k 30906443681 ∧
    iter k 6868594450 ≠ iter k 61817350049 ∧
    iter k 13740044050 ≠ iter k 123660396449 ∧
    iter k 27473506066 ≠ iter k 247261554593 ∧
    iter k 54949867282 ≠ iter k 494548805537 ∧
    iter k 219789160210 ≠ iter k 1978102441889 ∧
    iter k 759772034133778 ≠ iter k 6837948307204001 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2911
