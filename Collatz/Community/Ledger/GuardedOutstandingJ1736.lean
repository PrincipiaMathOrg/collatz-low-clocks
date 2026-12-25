set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1736.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1736, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1736 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1736.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1736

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










/-- Cell 0 at j = 1736: u = 0 + 1736*2 = 3472, B = 1999954, arrivals 78/94. -/
theorem cell0_arrivals :
    iter 78 1999954 = 1 ∧ iter 94 17999585 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1999954 ↔ P 17999585 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 93, value 2. -/
theorem cell0_meet : iter 93 1999954 = iter 93 17999585 := by
  decide +kernel
/-- Cell 1 at j = 1736: u = 1 + 1736*4 = 6945, B = 4000402, arrivals 168/168. -/
theorem cell1_arrivals :
    iter 168 4000402 = 1 ∧ iter 168 36003617 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4000402 ↔ P 36003617 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 19, value 150185. -/
theorem cell1_meet : iter 19 4000402 = iter 19 36003617 := by
  decide +kernel
/-- Cell 2 at j = 1736: u = 7 + 1736*8 = 13895, B = 8003602, arrivals 66/80. -/
theorem cell2_arrivals :
    iter 66 8003602 = 1 ∧ iter 80 72032417 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8003602 ↔ P 72032417 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 79, value 2. -/
theorem cell2_meet : iter 79 8003602 = iter 79 72032417 := by
  decide +kernel
/-- Cell 3 at j = 1736: u = 11 + 1736*16 = 27787, B = 16005394, arrivals 143/132. -/
theorem cell3_arrivals :
    iter 143 16005394 = 1 ∧ iter 132 144048545 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16005394 ↔ P 144048545 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 16005394 ≠ iter k 144048545 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1736: u = 19 + 1736*32 = 55571, B = 32008978, arrivals 144/144. -/
theorem cell4_arrivals :
    iter 144 32008978 = 1 ∧ iter 144 288080801 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32008978 ↔ P 288080801 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 77, value 2576. -/
theorem cell4_meet : iter 77 32008978 = iter 77 288080801 := by
  decide +kernel
/-- Cell 5 at j = 1736: u = 3 + 1736*64 = 111107, B = 63997714, arrivals 153/172. -/
theorem cell5_arrivals :
    iter 153 63997714 = 1 ∧ iter 172 575979425 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63997714 ↔ P 575979425 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 63997714 ≠ iter k 575979425 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1736: u = 99 + 1736*128 = 222307, B = 128048914, arrivals 138/119. -/
theorem cell6_arrivals :
    iter 138 128048914 = 1 ∧ iter 119 1152440225 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128048914 ↔ P 1152440225 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 128048914 ≠ iter k 1152440225 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1736: u = 35 + 1736*256 = 444451, B = 256003858, arrivals 174/174. -/
theorem cell7_arrivals :
    iter 174 256003858 = 1 ∧ iter 174 2304034721 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 256003858 ↔ P 2304034721 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 25629293. -/
theorem cell7_meet : iter 16 256003858 = iter 16 2304034721 := by
  decide +kernel
/-- Cell 8 at j = 1736: u = 419 + 1736*512 = 889251, B = 512208658, arrivals 140/140. -/
theorem cell8_arrivals :
    iter 140 512208658 = 1 ∧ iter 140 4609877921 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 512208658 ↔ P 4609877921 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 38459027. -/
theorem cell8_meet : iter 18 512208658 = iter 18 4609877921 := by
  decide +kernel
/-- Cell 9 at j = 1736: u = 675 + 1736*1024 = 1778339, B = 1024323346, arrivals 260/92. -/
theorem cell9_arrivals :
    iter 260 1024323346 = 1 ∧ iter 92 9218910113 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1024323346 ↔ P 9218910113 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 259, value 2. -/
theorem cell9_meet : iter 259 1024323346 = iter 259 9218910113 := by
  decide +kernel
/-- Cell 10 at j = 1736: u = 163 + 1736*2048 = 3555491, B = 2047962898, arrivals 242/177. -/
theorem cell10_arrivals :
    iter 242 2047962898 = 1 ∧ iter 177 18431666081 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2047962898 ↔ P 18431666081 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2047962898 ≠ iter k 18431666081 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1736: u = 1187 + 1736*4096 = 7111843, B = 4096421650, arrivals 178/124. -/
theorem cell11_arrivals :
    iter 178 4096421650 = 1 ∧ iter 124 36867794849 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4096421650 ↔ P 36867794849 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 177, value 2. -/
theorem cell11_meet : iter 177 4096421650 = iter 177 36867794849 := by
  decide +kernel
/-- Cell 12 at j = 1736: u = 7331 + 1736*8192 = 14228643, B = 8195698450, arrivals 76/144. -/
theorem cell12_arrivals :
    iter 76 8195698450 = 1 ∧ iter 144 73761286049 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8195698450 ↔ P 73761286049 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 143, value 2. -/
theorem cell12_meet : iter 143 8195698450 = iter 143 73761286049 := by
  decide +kernel
/-- Cell 13 at j = 1736: u = 3235 + 1736*16384 = 28445859, B = 16384814866, arrivals 191/161. -/
theorem cell13_arrivals :
    iter 191 16384814866 = 1 ∧ iter 161 147463333793 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16384814866 ↔ P 147463333793 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 190, value 2. -/
theorem cell13_meet : iter 190 16384814866 = iter 190 147463333793 := by
  decide +kernel
/-- Cell 14 at j = 1736: u = 11427 + 1736*32768 = 56896675, B = 32772484882, arrivals 181/135. -/
theorem cell14_arrivals :
    iter 181 32772484882 = 1 ∧ iter 135 294952363937 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32772484882 ↔ P 294952363937 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 180, value 2. -/
theorem cell14_meet : iter 180 32772484882 = iter 180 294952363937 := by
  decide +kernel
/-- Cell 16 at j = 1736: u = 27811 + 1736*131072 = 227568803, B = 131079630610, arrivals 183/178. -/
theorem cell16_arrivals :
    iter 183 131079630610 = 1 ∧ iter 178 1179716675489 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131079630610 ↔ P 1179716675489 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 131079630610 ≠ iter k 1179716675489 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1736: u = 224419 + 1736*262144 = 455306403, B = 262256488210, arrivals 222/149. -/
theorem cell17_arrivals :
    iter 222 262256488210 = 1 ∧ iter 149 2360308393889 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 262256488210 ↔ P 2360308393889 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 262256488210 ≠ iter k 2360308393889 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1736: u = 93347 + 1736*524288 = 910257315, B = 524308213522, arrivals 185/196. -/
theorem cell18_arrivals :
    iter 185 524308213522 = 1 ∧ iter 196 4718773921697 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 524308213522 ↔ P 4718773921697 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 524308213522 ≠ iter k 4718773921697 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1736: u = 409824419 + 1736*452984832 = 786791492771, B = 453191899836178, arrivals 285/285. -/
theorem cell28_arrivals :
    iter 285 453191899836178 = 1 ∧ iter 285 4078727098525601 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 453191899836178 ↔ P 4078727098525601 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 37, value 141942475397. -/
theorem cell28_meet : iter 37 453191899836178 = iter 37 4078727098525601 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1736: [3, 5, 6, 10, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 16005394 ≠ iter k 144048545 ∧
    iter k 63997714 ≠ iter k 575979425 ∧
    iter k 128048914 ≠ iter k 1152440225 ∧
    iter k 2047962898 ≠ iter k 18431666081 ∧
    iter k 131079630610 ≠ iter k 1179716675489 ∧
    iter k 262256488210 ≠ iter k 2360308393889 ∧
    iter k 524308213522 ≠ iter k 4718773921697 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1736
