set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2216.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2216, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2216 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2216.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2216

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










/-- Cell 0 at j = 2216: u = 0 + 2216*2 = 4432, B = 2552914, arrivals 142/115. -/
theorem cell0_arrivals :
    iter 142 2552914 = 1 ∧ iter 115 22976225 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2552914 ↔ P 22976225 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2552914 ≠ iter k 22976225 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2216: u = 1 + 2216*4 = 8865, B = 5106322, arrivals 154/138. -/
theorem cell1_arrivals :
    iter 154 5106322 = 1 ∧ iter 138 45956897 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5106322 ↔ P 45956897 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 153, value 2. -/
theorem cell1_meet : iter 153 5106322 = iter 153 45956897 := by
  decide +kernel
/-- Cell 2 at j = 2216: u = 7 + 2216*8 = 17735, B = 10215442, arrivals 144/125. -/
theorem cell2_arrivals :
    iter 144 10215442 = 1 ∧ iter 125 91938977 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10215442 ↔ P 91938977 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10215442 ≠ iter k 91938977 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2216: u = 11 + 2216*16 = 35467, B = 20429074, arrivals 240/145. -/
theorem cell3_arrivals :
    iter 240 20429074 = 1 ∧ iter 145 183861665 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20429074 ↔ P 183861665 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 20429074 ≠ iter k 183861665 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2216: u = 19 + 2216*32 = 70931, B = 40856338, arrivals 146/146. -/
theorem cell4_arrivals :
    iter 146 40856338 = 1 ∧ iter 146 367707041 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40856338 ↔ P 367707041 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 30, value 4913840. -/
theorem cell4_meet : iter 30 40856338 = iter 30 367707041 := by
  decide +kernel
/-- Cell 5 at j = 2216: u = 3 + 2216*64 = 141827, B = 81692434, arrivals 120/120. -/
theorem cell5_arrivals :
    iter 120 81692434 = 1 ∧ iter 120 735231905 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81692434 ↔ P 735231905 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 114, value 20. -/
theorem cell5_meet : iter 114 81692434 = iter 114 735231905 := by
  decide +kernel
/-- Cell 6 at j = 2216: u = 99 + 2216*128 = 283747, B = 163438354, arrivals 91/167. -/
theorem cell6_arrivals :
    iter 91 163438354 = 1 ∧ iter 167 1470945185 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 163438354 ↔ P 1470945185 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 166, value 2. -/
theorem cell6_meet : iter 166 163438354 = iter 166 1470945185 := by
  decide +kernel
/-- Cell 7 at j = 2216: u = 35 + 2216*256 = 567331, B = 326782738, arrivals 111/111. -/
theorem cell7_arrivals :
    iter 111 326782738 = 1 ∧ iter 111 2941044641 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 326782738 ↔ P 2941044641 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 32715173. -/
theorem cell7_meet : iter 16 326782738 = iter 16 2941044641 := by
  decide +kernel
/-- Cell 8 at j = 2216: u = 419 + 2216*512 = 1135011, B = 653766418, arrivals 145/145. -/
theorem cell8_arrivals :
    iter 145 653766418 = 1 ∧ iter 145 5883897761 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 653766418 ↔ P 5883897761 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 49087847. -/
theorem cell8_meet : iter 18 653766418 = iter 18 5883897761 := by
  decide +kernel
/-- Cell 9 at j = 2216: u = 675 + 2216*1024 = 2269859, B = 1307438866, arrivals 151/151. -/
theorem cell9_arrivals :
    iter 151 1307438866 = 1 ∧ iter 151 11766949793 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1307438866 ↔ P 11766949793 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 45, value 3498329. -/
theorem cell9_meet : iter 45 1307438866 = iter 45 11766949793 := by
  decide +kernel
/-- Cell 10 at j = 2216: u = 163 + 2216*2048 = 4538531, B = 2614193938, arrivals 125/114. -/
theorem cell10_arrivals :
    iter 125 2614193938 = 1 ∧ iter 114 23527745441 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2614193938 ↔ P 23527745441 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2614193938 ≠ iter k 23527745441 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2216: u = 1187 + 2216*4096 = 9077923, B = 5228883730, arrivals 218/148. -/
theorem cell11_arrivals :
    iter 218 5228883730 = 1 ∧ iter 148 47059953569 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5228883730 ↔ P 47059953569 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 217, value 2. -/
theorem cell11_meet : iter 217 5228883730 = iter 217 47059953569 := by
  decide +kernel
/-- Cell 12 at j = 2216: u = 7331 + 2216*8192 = 18160803, B = 10460622610, arrivals 70/165. -/
theorem cell12_arrivals :
    iter 70 10460622610 = 1 ∧ iter 165 94145603489 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10460622610 ↔ P 94145603489 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10460622610 ≠ iter k 94145603489 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2216: u = 3235 + 2216*16384 = 36310179, B = 20914663186, arrivals 117/117. -/
theorem cell13_arrivals :
    iter 117 20914663186 = 1 ∧ iter 117 188231968673 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20914663186 ↔ P 188231968673 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 54, value 79679666. -/
theorem cell13_meet : iter 54 20914663186 = iter 54 188231968673 := by
  decide +kernel
/-- Cell 14 at j = 2216: u = 11427 + 2216*32768 = 72625315, B = 41832181522, arrivals 167/137. -/
theorem cell14_arrivals :
    iter 167 41832181522 = 1 ∧ iter 137 376489633697 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41832181522 ↔ P 376489633697 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 166, value 2. -/
theorem cell14_meet : iter 166 41832181522 = iter 166 376489633697 := by
  decide +kernel
/-- Cell 16 at j = 2216: u = 27811 + 2216*131072 = 290483363, B = 167318417170, arrivals 139/158. -/
theorem cell16_arrivals :
    iter 139 167318417170 = 1 ∧ iter 158 1505865754529 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 167318417170 ↔ P 1505865754529 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 167318417170 ≠ iter k 1505865754529 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2216: u = 224419 + 2216*262144 = 581135523, B = 334734061330, arrivals 262/262. -/
theorem cell17_arrivals :
    iter 262 334734061330 = 1 ∧ iter 262 3012606551969 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 334734061330 ↔ P 3012606551969 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 65, value 16812425. -/
theorem cell17_meet : iter 65 334734061330 = iter 65 3012606551969 := by
  decide +kernel
/-- Cell 18 at j = 2216: u = 93347 + 2216*524288 = 1161915555, B = 669263359762, arrivals 141/179. -/
theorem cell18_arrivals :
    iter 141 669263359762 = 1 ∧ iter 179 6023370237857 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 669263359762 ↔ P 6023370237857 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 178, value 2. -/
theorem cell18_meet : iter 178 669263359762 = iter 178 6023370237857 := by
  decide +kernel
/-- Cell 28 at j = 2216: u = 409824419 + 2216*452984832 = 1004224212131, B = 578433146187538, arrivals 314/314. -/
theorem cell28_arrivals :
    iter 314 578433146187538 = 1 ∧ iter 314 5205898315687841 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 578433146187538 ↔ P 5205898315687841 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 56, value 20404503758. -/
theorem cell28_meet : iter 56 578433146187538 = iter 56 5205898315687841 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2216: [0, 2, 3, 10, 12, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2552914 ≠ iter k 22976225 ∧
    iter k 10215442 ≠ iter k 91938977 ∧
    iter k 20429074 ≠ iter k 183861665 ∧
    iter k 2614193938 ≠ iter k 23527745441 ∧
    iter k 10460622610 ≠ iter k 94145603489 ∧
    iter k 167318417170 ≠ iter k 1505865754529 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell10_never_meet k, cell12_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2216
