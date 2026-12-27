set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1291.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1291, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1291 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1291.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1291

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










/-- Cell 0 at j = 1291: u = 0 + 1291*2 = 2582, B = 1487314, arrivals 92/138. -/
theorem cell0_arrivals :
    iter 92 1487314 = 1 ∧ iter 138 13385825 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1487314 ↔ P 13385825 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 137, value 2. -/
theorem cell0_meet : iter 137 1487314 = iter 137 13385825 := by
  decide +kernel
/-- Cell 1 at j = 1291: u = 1 + 1291*4 = 5165, B = 2975122, arrivals 93/139. -/
theorem cell1_arrivals :
    iter 93 2975122 = 1 ∧ iter 139 26776097 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2975122 ↔ P 26776097 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 138, value 2. -/
theorem cell1_meet : iter 138 2975122 = iter 138 26776097 := by
  decide +kernel
/-- Cell 2 at j = 1291: u = 7 + 1291*8 = 10335, B = 5953042, arrivals 67/110. -/
theorem cell2_arrivals :
    iter 67 5953042 = 1 ∧ iter 110 53577377 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5953042 ↔ P 53577377 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5953042 ≠ iter k 53577377 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1291: u = 11 + 1291*16 = 20667, B = 11904274, arrivals 141/98. -/
theorem cell3_arrivals :
    iter 141 11904274 = 1 ∧ iter 98 107138465 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11904274 ↔ P 107138465 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 11904274 ≠ iter k 107138465 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1291: u = 19 + 1291*32 = 41331, B = 23806738, arrivals 85/131. -/
theorem cell4_arrivals :
    iter 85 23806738 = 1 ∧ iter 131 214260641 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23806738 ↔ P 214260641 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 130, value 2. -/
theorem cell4_meet : iter 130 23806738 = iter 130 214260641 := by
  decide +kernel
/-- Cell 5 at j = 1291: u = 3 + 1291*64 = 82627, B = 47593234, arrivals 113/135. -/
theorem cell5_arrivals :
    iter 113 47593234 = 1 ∧ iter 135 428339105 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47593234 ↔ P 428339105 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 134, value 2. -/
theorem cell5_meet : iter 134 47593234 = iter 134 428339105 := by
  decide +kernel
/-- Cell 6 at j = 1291: u = 99 + 1291*128 = 165347, B = 95239954, arrivals 198/87. -/
theorem cell6_arrivals :
    iter 198 95239954 = 1 ∧ iter 87 857159585 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95239954 ↔ P 857159585 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 95239954 ≠ iter k 857159585 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1291: u = 35 + 1291*256 = 330531, B = 190385938, arrivals 137/137. -/
theorem cell7_arrivals :
    iter 137 190385938 = 1 ∧ iter 137 1713473441 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 190385938 ↔ P 1713473441 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 41, value 2716895. -/
theorem cell7_meet : iter 41 190385938 = iter 41 1713473441 := by
  decide +kernel
/-- Cell 8 at j = 1291: u = 419 + 1291*512 = 661411, B = 380972818, arrivals 89/173. -/
theorem cell8_arrivals :
    iter 89 380972818 = 1 ∧ iter 173 3428755361 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 380972818 ↔ P 3428755361 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 172, value 2. -/
theorem cell8_meet : iter 172 380972818 = iter 172 3428755361 := by
  decide +kernel
/-- Cell 9 at j = 1291: u = 675 + 1291*1024 = 1322659, B = 761851666, arrivals 90/174. -/
theorem cell9_arrivals :
    iter 90 761851666 = 1 ∧ iter 174 6856664993 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 761851666 ↔ P 6856664993 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 173, value 2. -/
theorem cell9_meet : iter 173 761851666 = iter 173 6856664993 := by
  decide +kernel
/-- Cell 10 at j = 1291: u = 163 + 1291*2048 = 2644131, B = 1523019538, arrivals 140/140. -/
theorem cell10_arrivals :
    iter 140 1523019538 = 1 ∧ iter 140 13707175841 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1523019538 ↔ P 13707175841 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 41, value 21734183. -/
theorem cell10_meet : iter 41 1523019538 = iter 41 13707175841 := by
  decide +kernel
/-- Cell 11 at j = 1291: u = 1187 + 1291*4096 = 5289123, B = 3046534930, arrivals 122/122. -/
theorem cell11_arrivals :
    iter 122 3046534930 = 1 ∧ iter 122 27418814369 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3046534930 ↔ P 27418814369 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 52, value 1719488. -/
theorem cell11_meet : iter 52 3046534930 = iter 52 27418814369 := by
  decide +kernel
/-- Cell 12 at j = 1291: u = 7331 + 1291*8192 = 10583203, B = 6095925010, arrivals 77/77. -/
theorem cell12_arrivals :
    iter 77 6095925010 = 1 ∧ iter 77 54863325089 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6095925010 ↔ P 54863325089 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 31, value 40731329. -/
theorem cell12_meet : iter 31 6095925010 = iter 31 54863325089 := by
  decide +kernel
/-- Cell 13 at j = 1291: u = 3235 + 1291*16384 = 21154979, B = 12185267986, arrivals 197/140. -/
theorem cell13_arrivals :
    iter 197 12185267986 = 1 ∧ iter 140 109667411873 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12185267986 ↔ P 109667411873 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 12185267986 ≠ iter k 109667411873 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1291: u = 11427 + 1291*32768 = 42314915, B = 24373391122, arrivals 198/320. -/
theorem cell14_arrivals :
    iter 198 24373391122 = 1 ∧ iter 320 219360520097 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24373391122 ↔ P 219360520097 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 319, value 2. -/
theorem cell14_meet : iter 319 24373391122 = iter 319 219360520097 := by
  decide +kernel
/-- Cell 16 at j = 1291: u = 27811 + 1291*131072 = 169241763, B = 97483255570, arrivals 200/127. -/
theorem cell16_arrivals :
    iter 200 97483255570 = 1 ∧ iter 127 877349300129 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97483255570 ↔ P 877349300129 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 97483255570 ≠ iter k 877349300129 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1291: u = 224419 + 1291*262144 = 338652323, B = 195063738130, arrivals 182/201. -/
theorem cell17_arrivals :
    iter 182 195063738130 = 1 ∧ iter 201 1755573643169 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 195063738130 ↔ P 1755573643169 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 195063738130 ≠ iter k 1755573643169 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1291: u = 93347 + 1291*524288 = 676949155, B = 389922713362, arrivals 183/248. -/
theorem cell18_arrivals :
    iter 183 389922713362 = 1 ∧ iter 248 3509304420257 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 389922713362 ↔ P 3509304420257 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 389922713362 ≠ iter k 3509304420257 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1291: u = 409824419 + 1291*452984832 = 585213242531, B = 337082827697938, arrivals 207/264. -/
theorem cell28_arrivals :
    iter 207 337082827697938 = 1 ∧ iter 264 3033745449281441 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 337082827697938 ↔ P 3033745449281441 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 337082827697938 ≠ iter k 3033745449281441 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 1291: [2, 3, 6, 13, 16, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5953042 ≠ iter k 53577377 ∧
    iter k 11904274 ≠ iter k 107138465 ∧
    iter k 95239954 ≠ iter k 857159585 ∧
    iter k 12185267986 ≠ iter k 109667411873 ∧
    iter k 97483255570 ≠ iter k 877349300129 ∧
    iter k 195063738130 ≠ iter k 1755573643169 ∧
    iter k 389922713362 ≠ iter k 3509304420257 ∧
    iter k 337082827697938 ≠ iter k 3033745449281441 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1291
