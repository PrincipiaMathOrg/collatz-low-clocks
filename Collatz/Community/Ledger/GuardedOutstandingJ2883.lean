set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2883.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2883, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2883 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2883.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2883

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










/-- Cell 0 at j = 2883: u = 0 + 2883*2 = 5766, B = 3321298, arrivals 79/125. -/
theorem cell0_arrivals :
    iter 79 3321298 = 1 ∧ iter 125 29891681 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3321298 ↔ P 29891681 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 124, value 2. -/
theorem cell0_meet : iter 124 3321298 = iter 124 29891681 := by
  decide +kernel
/-- Cell 1 at j = 2883: u = 1 + 2883*4 = 11533, B = 6643090, arrivals 94/91. -/
theorem cell1_arrivals :
    iter 94 6643090 = 1 ∧ iter 91 59787809 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6643090 ↔ P 59787809 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6643090 ≠ iter k 59787809 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2883: u = 7 + 2883*8 = 23071, B = 13288978, arrivals 81/157. -/
theorem cell2_arrivals :
    iter 81 13288978 = 1 ∧ iter 157 119600801 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13288978 ↔ P 119600801 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 156, value 2. -/
theorem cell2_meet : iter 156 13288978 = iter 156 119600801 := by
  decide +kernel
/-- Cell 3 at j = 2883: u = 11 + 2883*16 = 46139, B = 26576146, arrivals 215/112. -/
theorem cell3_arrivals :
    iter 215 26576146 = 1 ∧ iter 112 239185313 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26576146 ↔ P 239185313 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 26576146 ≠ iter k 239185313 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2883: u = 19 + 2883*32 = 92275, B = 53150482, arrivals 83/113. -/
theorem cell4_arrivals :
    iter 83 53150482 = 1 ∧ iter 113 478354337 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53150482 ↔ P 478354337 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 112, value 2. -/
theorem cell4_meet : iter 112 53150482 = iter 112 478354337 := by
  decide +kernel
/-- Cell 5 at j = 2883: u = 3 + 2883*64 = 184515, B = 106280722, arrivals 98/114. -/
theorem cell5_arrivals :
    iter 98 106280722 = 1 ∧ iter 114 956526497 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106280722 ↔ P 956526497 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 113, value 2. -/
theorem cell5_meet : iter 113 106280722 = iter 113 956526497 := by
  decide +kernel
/-- Cell 6 at j = 2883: u = 99 + 2883*128 = 369123, B = 212614930, arrivals 77/161. -/
theorem cell6_arrivals :
    iter 77 212614930 = 1 ∧ iter 161 1913534369 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 212614930 ↔ P 1913534369 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 160, value 2. -/
theorem cell6_meet : iter 160 212614930 = iter 160 1913534369 := by
  decide +kernel
/-- Cell 7 at j = 2883: u = 35 + 2883*256 = 738083, B = 425135890, arrivals 100/78. -/
theorem cell7_arrivals :
    iter 100 425135890 = 1 ∧ iter 78 3826223009 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 425135890 ↔ P 3826223009 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 99, value 2. -/
theorem cell7_meet : iter 99 425135890 = iter 99 3826223009 := by
  decide +kernel
/-- Cell 8 at j = 2883: u = 419 + 2883*512 = 1476515, B = 850472722, arrivals 163/101. -/
theorem cell8_arrivals :
    iter 163 850472722 = 1 ∧ iter 101 7654254497 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 850472722 ↔ P 7654254497 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 162, value 2. -/
theorem cell8_meet : iter 162 850472722 = iter 162 7654254497 := by
  decide +kernel
/-- Cell 9 at j = 2883: u = 675 + 2883*1024 = 2952867, B = 1700851474, arrivals 172/275. -/
theorem cell9_arrivals :
    iter 172 1700851474 = 1 ∧ iter 275 15307663265 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1700851474 ↔ P 15307663265 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1700851474 ≠ iter k 15307663265 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2883: u = 163 + 2883*2048 = 5904547, B = 3401019154, arrivals 192/192. -/
theorem cell10_arrivals :
    iter 192 3401019154 = 1 ∧ iter 192 30609172385 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3401019154 ↔ P 30609172385 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 43, value 12133523. -/
theorem cell10_meet : iter 43 3401019154 = iter 43 30609172385 := by
  decide +kernel
/-- Cell 11 at j = 2883: u = 1187 + 2883*4096 = 11809955, B = 6802534162, arrivals 185/185. -/
theorem cell11_arrivals :
    iter 185 6802534162 = 1 ∧ iter 185 61222807457 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6802534162 ↔ P 61222807457 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 62, value 73799768. -/
theorem cell11_meet : iter 62 6802534162 = iter 62 61222807457 := by
  decide +kernel
/-- Cell 12 at j = 2883: u = 7331 + 2883*8192 = 23624867, B = 13607923474, arrivals 137/224. -/
theorem cell12_arrivals :
    iter 137 13607923474 = 1 ∧ iter 224 122471311265 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13607923474 ↔ P 122471311265 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13607923474 ≠ iter k 122471311265 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2883: u = 3235 + 2883*16384 = 47238307, B = 27209264914, arrivals 190/214. -/
theorem cell13_arrivals :
    iter 190 27209264914 = 1 ∧ iter 214 244883384225 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27209264914 ↔ P 244883384225 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 213, value 2. -/
theorem cell13_meet : iter 213 27209264914 = iter 213 244883384225 := by
  decide +kernel
/-- Cell 14 at j = 2883: u = 11427 + 2883*32768 = 94481571, B = 54421384978, arrivals 123/169. -/
theorem cell14_arrivals :
    iter 123 54421384978 = 1 ∧ iter 169 489792464801 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54421384978 ↔ P 489792464801 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 168, value 2. -/
theorem cell14_meet : iter 168 54421384978 = iter 168 489792464801 := by
  decide +kernel
/-- Cell 16 at j = 2883: u = 27811 + 2883*131072 = 377908387, B = 217675230994, arrivals 141/141. -/
theorem cell16_arrivals :
    iter 141 217675230994 = 1 ∧ iter 141 1959077078945 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 217675230994 ↔ P 1959077078945 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 59, value 319943. -/
theorem cell16_meet : iter 59 217675230994 = iter 59 1959077078945 := by
  decide +kernel
/-- Cell 17 at j = 2883: u = 224419 + 2883*262144 = 755985571, B = 435447688978, arrivals 110/142. -/
theorem cell17_arrivals :
    iter 110 435447688978 = 1 ∧ iter 142 3919029200801 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 435447688978 ↔ P 3919029200801 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 141, value 2. -/
theorem cell17_meet : iter 141 435447688978 = iter 141 3919029200801 := by
  decide +kernel
/-- Cell 18 at j = 2883: u = 93347 + 2883*524288 = 1511615651, B = 870690615058, arrivals 181/211. -/
theorem cell18_arrivals :
    iter 181 870690615058 = 1 ∧ iter 211 7836215535521 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 870690615058 ↔ P 7836215535521 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 210, value 2. -/
theorem cell18_meet : iter 210 870690615058 = iter 210 7836215535521 := by
  decide +kernel
/-- Cell 28 at j = 2883: u = 409824419 + 2883*452984832 = 1306365095075, B = 752466294763282, arrivals 224/224. -/
theorem cell28_arrivals :
    iter 224 752466294763282 = 1 ∧ iter 224 6772196652869537 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 752466294763282 ↔ P 6772196652869537 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 85, value 709428881. -/
theorem cell28_meet : iter 85 752466294763282 = iter 85 6772196652869537 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2883: [1, 3, 9, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6643090 ≠ iter k 59787809 ∧
    iter k 26576146 ≠ iter k 239185313 ∧
    iter k 1700851474 ≠ iter k 15307663265 ∧
    iter k 13607923474 ≠ iter k 122471311265 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell9_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ2883
