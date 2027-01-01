set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3353.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3353, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3353 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3353.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3353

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










/-- Cell 0 at j = 3353: u = 0 + 3353*2 = 6706, B = 3862738, arrivals 84/122. -/
theorem cell0_arrivals :
    iter 84 3862738 = 1 ∧ iter 122 34764641 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3862738 ↔ P 34764641 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 121, value 2. -/
theorem cell0_meet : iter 121 3862738 = iter 121 34764641 := by
  decide +kernel
/-- Cell 1 at j = 3353: u = 1 + 3353*4 = 13413, B = 7725970, arrivals 85/123. -/
theorem cell1_arrivals :
    iter 85 7725970 = 1 ∧ iter 123 69533729 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7725970 ↔ P 69533729 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 122, value 2. -/
theorem cell1_meet : iter 122 7725970 = iter 122 69533729 := by
  decide +kernel
/-- Cell 2 at j = 3353: u = 7 + 3353*8 = 26831, B = 15454738, arrivals 86/86. -/
theorem cell2_arrivals :
    iter 86 15454738 = 1 ∧ iter 86 139092641 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15454738 ↔ P 139092641 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 64, value 173. -/
theorem cell2_meet : iter 64 15454738 = iter 64 139092641 := by
  decide +kernel
/-- Cell 3 at j = 3353: u = 11 + 3353*16 = 53659, B = 30907666, arrivals 163/144. -/
theorem cell3_arrivals :
    iter 163 30907666 = 1 ∧ iter 144 278168993 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30907666 ↔ P 278168993 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 30907666 ≠ iter k 278168993 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3353: u = 19 + 3353*32 = 107315, B = 61813522, arrivals 153/153. -/
theorem cell4_arrivals :
    iter 153 61813522 = 1 ∧ iter 153 556321697 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61813522 ↔ P 556321697 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 67, value 62876. -/
theorem cell4_meet : iter 67 61813522 = iter 67 556321697 := by
  decide +kernel
/-- Cell 5 at j = 3353: u = 3 + 3353*64 = 214595, B = 123606802, arrivals 138/157. -/
theorem cell5_arrivals :
    iter 138 123606802 = 1 ∧ iter 157 1112461217 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123606802 ↔ P 1112461217 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 123606802 ≠ iter k 1112461217 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3353: u = 99 + 3353*128 = 429283, B = 247267090, arrivals 155/109. -/
theorem cell6_arrivals :
    iter 155 247267090 = 1 ∧ iter 109 2225403809 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 247267090 ↔ P 2225403809 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 154, value 2. -/
theorem cell6_meet : iter 154 247267090 = iter 154 2225403809 := by
  decide +kernel
/-- Cell 7 at j = 3353: u = 35 + 3353*256 = 858403, B = 494440210, arrivals 186/186. -/
theorem cell7_arrivals :
    iter 186 494440210 = 1 ∧ iter 186 4449961889 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 494440210 ↔ P 4449961889 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 74249777. -/
theorem cell7_meet : iter 17 494440210 = iter 17 4449961889 := by
  decide +kernel
/-- Cell 8 at j = 3353: u = 419 + 3353*512 = 1717155, B = 989081362, arrivals 92/92. -/
theorem cell8_arrivals :
    iter 92 989081362 = 1 ∧ iter 92 8901732257 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 989081362 ↔ P 8901732257 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 37, value 929360. -/
theorem cell8_meet : iter 37 989081362 = iter 37 8901732257 := by
  decide +kernel
/-- Cell 9 at j = 3353: u = 675 + 3353*1024 = 3434147, B = 1978068754, arrivals 85/158. -/
theorem cell9_arrivals :
    iter 85 1978068754 = 1 ∧ iter 158 17802618785 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1978068754 ↔ P 17802618785 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1978068754 ≠ iter k 17802618785 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3353: u = 163 + 3353*2048 = 6867107, B = 3955453714, arrivals 124/170. -/
theorem cell10_arrivals :
    iter 124 3955453714 = 1 ∧ iter 170 35599083425 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3955453714 ↔ P 35599083425 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 169, value 2. -/
theorem cell10_meet : iter 169 3955453714 = iter 169 35599083425 := by
  decide +kernel
/-- Cell 11 at j = 3353: u = 1187 + 3353*4096 = 13735075, B = 7911403282, arrivals 160/160. -/
theorem cell11_arrivals :
    iter 160 7911403282 = 1 ∧ iter 160 71202629537 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7911403282 ↔ P 71202629537 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 34, value 59469599. -/
theorem cell11_meet : iter 34 7911403282 = iter 34 71202629537 := by
  decide +kernel
/-- Cell 12 at j = 3353: u = 7331 + 3353*8192 = 27475107, B = 15825661714, arrivals 153/161. -/
theorem cell12_arrivals :
    iter 153 15825661714 = 1 ∧ iter 161 142430955425 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15825661714 ↔ P 142430955425 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 160, value 2. -/
theorem cell12_meet : iter 160 15825661714 = iter 160 142430955425 := by
  decide +kernel
/-- Cell 13 at j = 3353: u = 3235 + 3353*16384 = 54938787, B = 31644741394, arrivals 192/219. -/
theorem cell13_arrivals :
    iter 192 31644741394 = 1 ∧ iter 219 284802672545 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31644741394 ↔ P 284802672545 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 31644741394 ≠ iter k 284802672545 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3353: u = 11427 + 3353*32768 = 109882531, B = 63292337938, arrivals 136/163. -/
theorem cell14_arrivals :
    iter 136 63292337938 = 1 ∧ iter 163 569631041441 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63292337938 ↔ P 569631041441 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 63292337938 ≠ iter k 569631041441 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3353: u = 27811 + 3353*131072 = 439512227, B = 253159042834, arrivals 138/138. -/
theorem cell16_arrivals :
    iter 138 253159042834 = 1 ∧ iter 138 2278431385505 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 253159042834 ↔ P 2278431385505 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 47, value 56448353. -/
theorem cell16_meet : iter 47 253159042834 = iter 47 2278431385505 := by
  decide +kernel
/-- Cell 17 at j = 3353: u = 224419 + 3353*262144 = 879193251, B = 506415312658, arrivals 150/166. -/
theorem cell17_arrivals :
    iter 150 506415312658 = 1 ∧ iter 166 4557737813921 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 506415312658 ↔ P 4557737813921 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 165, value 2. -/
theorem cell17_meet : iter 165 506415312658 = iter 165 4557737813921 := by
  decide +kernel
/-- Cell 18 at j = 3353: u = 93347 + 3353*524288 = 1758031011, B = 1012625862418, arrivals 197/224. -/
theorem cell18_arrivals :
    iter 197 1012625862418 = 1 ∧ iter 224 9113632761761 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1012625862418 ↔ P 9113632761761 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1012625862418 ≠ iter k 9113632761761 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3353: u = 409824419 + 3353*452984832 = 1519267966115, B = 875098348482322, arrivals 229/229. -/
theorem cell28_arrivals :
    iter 229 875098348482322 = 1 ∧ iter 229 7875885136340897 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 875098348482322 ↔ P 7875885136340897 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 36, value 182724104063. -/
theorem cell28_meet : iter 36 875098348482322 = iter 36 7875885136340897 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3353: [3, 5, 9, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 30907666 ≠ iter k 278168993 ∧
    iter k 123606802 ≠ iter k 1112461217 ∧
    iter k 1978068754 ≠ iter k 17802618785 ∧
    iter k 31644741394 ≠ iter k 284802672545 ∧
    iter k 63292337938 ≠ iter k 569631041441 ∧
    iter k 1012625862418 ≠ iter k 9113632761761 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell9_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3353
