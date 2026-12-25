set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2728.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2728, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2728 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2728.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2728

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










/-- Cell 0 at j = 2728: u = 0 + 2728*2 = 5456, B = 3142738, arrivals 109/90. -/
theorem cell0_arrivals :
    iter 109 3142738 = 1 ∧ iter 90 28284641 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3142738 ↔ P 28284641 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3142738 ≠ iter k 28284641 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2728: u = 1 + 2728*4 = 10913, B = 6285970, arrivals 129/194. -/
theorem cell1_arrivals :
    iter 129 6285970 = 1 ∧ iter 194 56573729 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6285970 ↔ P 56573729 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6285970 ≠ iter k 56573729 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2728: u = 7 + 2728*8 = 21831, B = 12574738, arrivals 176/103. -/
theorem cell2_arrivals :
    iter 176 12574738 = 1 ∧ iter 103 113172641 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12574738 ↔ P 113172641 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12574738 ≠ iter k 113172641 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2728: u = 11 + 2728*16 = 43659, B = 25147666, arrivals 196/177. -/
theorem cell3_arrivals :
    iter 196 25147666 = 1 ∧ iter 177 226328993 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25147666 ↔ P 226328993 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 25147666 ≠ iter k 226328993 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2728: u = 19 + 2728*32 = 87315, B = 50293522, arrivals 159/159. -/
theorem cell4_arrivals :
    iter 159 50293522 = 1 ∧ iter 159 452641697 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50293522 ↔ P 452641697 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 128, value 371. -/
theorem cell4_meet : iter 128 50293522 = iter 128 452641697 := by
  decide +kernel
/-- Cell 5 at j = 2728: u = 3 + 2728*64 = 174595, B = 100566802, arrivals 244/244. -/
theorem cell5_arrivals :
    iter 244 100566802 = 1 ∧ iter 244 905101217 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100566802 ↔ P 905101217 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 24, value 9556769. -/
theorem cell5_meet : iter 24 100566802 = iter 24 905101217 := by
  decide +kernel
/-- Cell 6 at j = 2728: u = 99 + 2728*128 = 349283, B = 201187090, arrivals 107/191. -/
theorem cell6_arrivals :
    iter 107 201187090 = 1 ∧ iter 191 1810683809 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 201187090 ↔ P 1810683809 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 190, value 2. -/
theorem cell6_meet : iter 190 201187090 = iter 190 1810683809 := by
  decide +kernel
/-- Cell 7 at j = 2728: u = 35 + 2728*256 = 698403, B = 402280210, arrivals 116/116. -/
theorem cell7_arrivals :
    iter 116 402280210 = 1 ∧ iter 116 3620521889 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 402280210 ↔ P 3620521889 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 40273445. -/
theorem cell7_meet : iter 16 402280210 = iter 16 3620521889 := by
  decide +kernel
/-- Cell 8 at j = 2728: u = 419 + 2728*512 = 1397155, B = 804761362, arrivals 155/155. -/
theorem cell8_arrivals :
    iter 155 804761362 = 1 ∧ iter 155 7242852257 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 804761362 ↔ P 7242852257 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 60425255. -/
theorem cell8_meet : iter 18 804761362 = iter 18 7242852257 := by
  decide +kernel
/-- Cell 9 at j = 2728: u = 675 + 2728*1024 = 2794147, B = 1609428754, arrivals 164/164. -/
theorem cell9_arrivals :
    iter 164 1609428754 = 1 ∧ iter 164 14484858785 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1609428754 ↔ P 14484858785 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 26, value 114706874. -/
theorem cell9_meet : iter 26 1609428754 = iter 26 14484858785 := by
  decide +kernel
/-- Cell 10 at j = 2728: u = 163 + 2728*2048 = 5587107, B = 3218173714, arrivals 119/100. -/
theorem cell10_arrivals :
    iter 119 3218173714 = 1 ∧ iter 100 28963563425 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3218173714 ↔ P 28963563425 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3218173714 ≠ iter k 28963563425 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2728: u = 1187 + 2728*4096 = 11175075, B = 6436843282, arrivals 185/185. -/
theorem cell11_arrivals :
    iter 185 6436843282 = 1 ∧ iter 185 57931589537 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6436843282 ↔ P 57931589537 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 29, value 57345671. -/
theorem cell11_meet : iter 29 6436843282 = iter 29 57931589537 := by
  decide +kernel
/-- Cell 12 at j = 2728: u = 7331 + 2728*8192 = 22355107, B = 12876541714, arrivals 186/243. -/
theorem cell12_arrivals :
    iter 186 12876541714 = 1 ∧ iter 243 115888875425 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12876541714 ↔ P 115888875425 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12876541714 ≠ iter k 115888875425 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2728: u = 3235 + 2728*16384 = 44698787, B = 25746501394, arrivals 103/217. -/
theorem cell13_arrivals :
    iter 103 25746501394 = 1 ∧ iter 217 231718512545 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25746501394 ↔ P 231718512545 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 216, value 2. -/
theorem cell13_meet : iter 216 25746501394 = iter 216 231718512545 := by
  decide +kernel
/-- Cell 14 at j = 2728: u = 11427 + 2728*32768 = 89402531, B = 51495857938, arrivals 245/245. -/
theorem cell14_arrivals :
    iter 245 51495857938 = 1 ∧ iter 245 463462721441 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51495857938 ↔ P 463462721441 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 152, value 1334. -/
theorem cell14_meet : iter 152 51495857938 = iter 152 463462721441 := by
  decide +kernel
/-- Cell 16 at j = 2728: u = 27811 + 2728*131072 = 357592227, B = 205973122834, arrivals 106/190. -/
theorem cell16_arrivals :
    iter 106 205973122834 = 1 ∧ iter 190 1853758105505 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 205973122834 ↔ P 1853758105505 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 189, value 2. -/
theorem cell16_meet : iter 189 205973122834 = iter 189 1853758105505 := by
  decide +kernel
/-- Cell 17 at j = 2728: u = 224419 + 2728*262144 = 715353251, B = 412043472658, arrivals 107/210. -/
theorem cell17_arrivals :
    iter 107 412043472658 = 1 ∧ iter 210 3708391253921 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 412043472658 ↔ P 3708391253921 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 412043472658 ≠ iter k 3708391253921 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2728: u = 93347 + 2728*524288 = 1430351011, B = 823882182418, arrivals 135/138. -/
theorem cell18_arrivals :
    iter 135 823882182418 = 1 ∧ iter 138 7414939641761 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 823882182418 ↔ P 7414939641761 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 823882182418 ≠ iter k 7414939641761 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2728: u = 409824419 + 2728*452984832 = 1236152446115, B = 712023808962322, arrivals 273/273. -/
theorem cell28_arrivals :
    iter 273 712023808962322 = 1 ∧ iter 273 6408214280660897 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 712023808962322 ↔ P 6408214280660897 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 191, value 4331. -/
theorem cell28_meet : iter 191 712023808962322 = iter 191 6408214280660897 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2728: [0, 1, 2, 3, 10, 12, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3142738 ≠ iter k 28284641 ∧
    iter k 6285970 ≠ iter k 56573729 ∧
    iter k 12574738 ≠ iter k 113172641 ∧
    iter k 25147666 ≠ iter k 226328993 ∧
    iter k 3218173714 ≠ iter k 28963563425 ∧
    iter k 12876541714 ≠ iter k 115888875425 ∧
    iter k 412043472658 ≠ iter k 3708391253921 ∧
    iter k 823882182418 ≠ iter k 7414939641761 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell10_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2728
