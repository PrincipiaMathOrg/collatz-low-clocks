set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 736.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 736, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 736 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 736.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ736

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










/-- Cell 0 at j = 736: u = 0 + 736*2 = 1472, B = 847954, arrivals 115/142. -/
theorem cell0_arrivals :
    iter 115 847954 = 1 ∧ iter 142 7631585 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 847954 ↔ P 7631585 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 847954 ≠ iter k 7631585 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 736: u = 1 + 736*4 = 2945, B = 1696402, arrivals 116/162. -/
theorem cell1_arrivals :
    iter 116 1696402 = 1 ∧ iter 162 15267617 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1696402 ↔ P 15267617 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 161, value 2. -/
theorem cell1_meet : iter 161 1696402 = iter 161 15267617 := by
  decide +kernel
/-- Cell 2 at j = 736: u = 7 + 736*8 = 5895, B = 3395602, arrivals 144/144. -/
theorem cell2_arrivals :
    iter 144 3395602 = 1 ∧ iter 144 30560417 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3395602 ↔ P 30560417 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 81, value 4151. -/
theorem cell2_meet : iter 81 3395602 = iter 81 30560417 := by
  decide +kernel
/-- Cell 3 at j = 736: u = 11 + 736*16 = 11787, B = 6789394, arrivals 118/145. -/
theorem cell3_arrivals :
    iter 118 6789394 = 1 ∧ iter 145 61104545 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6789394 ↔ P 61104545 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 6789394 ≠ iter k 61104545 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 736: u = 19 + 736*32 = 23571, B = 13576978, arrivals 146/108. -/
theorem cell4_arrivals :
    iter 146 13576978 = 1 ∧ iter 108 122192801 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13576978 ↔ P 122192801 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 145, value 2. -/
theorem cell4_meet : iter 145 13576978 = iter 145 122192801 := by
  decide +kernel
/-- Cell 5 at j = 736: u = 3 + 736*64 = 47107, B = 27133714, arrivals 109/109. -/
theorem cell5_arrivals :
    iter 109 27133714 = 1 ∧ iter 109 244203425 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27133714 ↔ P 244203425 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 27, value 966935. -/
theorem cell5_meet : iter 27 27133714 = iter 27 244203425 := by
  decide +kernel
/-- Cell 6 at j = 736: u = 99 + 736*128 = 94307, B = 54320914, arrivals 167/148. -/
theorem cell6_arrivals :
    iter 167 54320914 = 1 ∧ iter 148 488888225 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54320914 ↔ P 488888225 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 54320914 ≠ iter k 488888225 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 736: u = 35 + 736*256 = 188451, B = 108547858, arrivals 95/95. -/
theorem cell7_arrivals :
    iter 95 108547858 = 1 ∧ iter 95 976930721 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108547858 ↔ P 976930721 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 10867043. -/
theorem cell7_meet : iter 16 108547858 = iter 16 976930721 := by
  decide +kernel
/-- Cell 8 at j = 736: u = 419 + 736*512 = 377251, B = 217296658, arrivals 96/96. -/
theorem cell8_arrivals :
    iter 96 217296658 = 1 ∧ iter 96 1955669921 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 217296658 ↔ P 1955669921 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 16315652. -/
theorem cell8_meet : iter 18 217296658 = iter 18 1955669921 := by
  decide +kernel
/-- Cell 9 at j = 736: u = 675 + 736*1024 = 754339, B = 434499346, arrivals 81/124. -/
theorem cell9_arrivals :
    iter 81 434499346 = 1 ∧ iter 124 3910494113 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 434499346 ↔ P 3910494113 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 434499346 ≠ iter k 3910494113 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 736: u = 163 + 736*2048 = 1507491, B = 868314898, arrivals 95/228. -/
theorem cell10_arrivals :
    iter 95 868314898 = 1 ∧ iter 228 7814834081 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 868314898 ↔ P 7814834081 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 868314898 ≠ iter k 7814834081 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 736: u = 1187 + 736*4096 = 3015843, B = 1737125650, arrivals 99/172. -/
theorem cell11_arrivals :
    iter 99 1737125650 = 1 ∧ iter 172 15634130849 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1737125650 ↔ P 15634130849 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1737125650 ≠ iter k 15634130849 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 736: u = 7331 + 736*8192 = 6036643, B = 3477106450, arrivals 154/116. -/
theorem cell12_arrivals :
    iter 154 3477106450 = 1 ∧ iter 116 31293958049 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3477106450 ↔ P 31293958049 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 153, value 2. -/
theorem cell12_meet : iter 153 3477106450 = iter 153 31293958049 := by
  decide +kernel
/-- Cell 13 at j = 736: u = 3235 + 736*16384 = 12061859, B = 6947630866, arrivals 117/155. -/
theorem cell13_arrivals :
    iter 117 6947630866 = 1 ∧ iter 155 62528677793 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6947630866 ↔ P 62528677793 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 154, value 2. -/
theorem cell13_meet : iter 154 6947630866 = iter 154 62528677793 := by
  decide +kernel
/-- Cell 14 at j = 736: u = 11427 + 736*32768 = 24128675, B = 13898116882, arrivals 175/175. -/
theorem cell14_arrivals :
    iter 175 13898116882 = 1 ∧ iter 175 125083051937 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13898116882 ↔ P 125083051937 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 51, value 15688406. -/
theorem cell14_meet : iter 51 13898116882 = iter 51 125083051937 := by
  decide +kernel
/-- Cell 16 at j = 736: u = 27811 + 736*131072 = 96496803, B = 55582158610, arrivals 158/158. -/
theorem cell16_arrivals :
    iter 158 55582158610 = 1 ∧ iter 158 500239427489 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55582158610 ↔ P 500239427489 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 37, value 156678050. -/
theorem cell16_meet : iter 37 55582158610 = iter 37 500239427489 := by
  decide +kernel
/-- Cell 17 at j = 736: u = 224419 + 736*262144 = 193162403, B = 111261544210, arrivals 170/159. -/
theorem cell17_arrivals :
    iter 170 111261544210 = 1 ∧ iter 159 1001353897889 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111261544210 ↔ P 1001353897889 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 111261544210 ≠ iter k 1001353897889 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 736: u = 93347 + 736*524288 = 385969315, B = 222318325522, arrivals 171/225. -/
theorem cell18_arrivals :
    iter 171 222318325522 = 1 ∧ iter 225 2000864929697 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 222318325522 ↔ P 2000864929697 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 224, value 2. -/
theorem cell18_meet : iter 224 222318325522 = iter 224 2000864929697 := by
  decide +kernel
/-- Cell 28 at j = 736: u = 409824419 + 736*452984832 = 333806660771, B = 192272636604178, arrivals 333/333. -/
theorem cell28_arrivals :
    iter 333 192272636604178 = 1 ∧ iter 333 1730453729437601 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 192272636604178 ↔ P 1730453729437601 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 43, value 25405720031. -/
theorem cell28_meet : iter 43 192272636604178 = iter 43 1730453729437601 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 736: [0, 3, 6, 9, 10, 11, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 847954 ≠ iter k 7631585 ∧
    iter k 6789394 ≠ iter k 61104545 ∧
    iter k 54320914 ≠ iter k 488888225 ∧
    iter k 434499346 ≠ iter k 3910494113 ∧
    iter k 868314898 ≠ iter k 7814834081 ∧
    iter k 1737125650 ≠ iter k 15634130849 ∧
    iter k 111261544210 ≠ iter k 1001353897889 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ736
