set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 728.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 728, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 728 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 728.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ728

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










/-- Cell 0 at j = 728: u = 0 + 728*2 = 1456, B = 838738, arrivals 80/104. -/
theorem cell0_arrivals :
    iter 80 838738 = 1 ∧ iter 104 7548641 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 838738 ↔ P 7548641 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 103, value 2. -/
theorem cell0_meet : iter 103 838738 = iter 103 7548641 := by
  decide +kernel
/-- Cell 1 at j = 728: u = 1 + 728*4 = 2913, B = 1677970, arrivals 78/78. -/
theorem cell1_arrivals :
    iter 78 1677970 = 1 ∧ iter 78 15101729 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1677970 ↔ P 15101729 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 55, value 119. -/
theorem cell1_meet : iter 55 1677970 = iter 55 15101729 := by
  decide +kernel
/-- Cell 2 at j = 728: u = 7 + 728*8 = 5831, B = 3358738, arrivals 44/174. -/
theorem cell2_arrivals :
    iter 44 3358738 = 1 ∧ iter 174 30228641 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3358738 ↔ P 30228641 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 173, value 2. -/
theorem cell2_meet : iter 173 3358738 = iter 173 30228641 := by
  decide +kernel
/-- Cell 3 at j = 728: u = 11 + 728*16 = 11659, B = 6715666, arrivals 137/164. -/
theorem cell3_arrivals :
    iter 137 6715666 = 1 ∧ iter 164 60440993 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6715666 ↔ P 60440993 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 6715666 ≠ iter k 60440993 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 728: u = 19 + 728*32 = 23315, B = 13429522, arrivals 108/165. -/
theorem cell4_arrivals :
    iter 108 13429522 = 1 ∧ iter 165 120865697 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13429522 ↔ P 120865697 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 13429522 ≠ iter k 120865697 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 728: u = 3 + 728*64 = 46595, B = 26838802, arrivals 158/131. -/
theorem cell5_arrivals :
    iter 158 26838802 = 1 ∧ iter 131 241549217 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26838802 ↔ P 241549217 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 26838802 ≠ iter k 241549217 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 728: u = 99 + 728*128 = 93283, B = 53731090, arrivals 167/167. -/
theorem cell6_arrivals :
    iter 167 53731090 = 1 ∧ iter 167 483579809 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53731090 ↔ P 483579809 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 161, value 20. -/
theorem cell6_meet : iter 161 53731090 = iter 161 483579809 := by
  decide +kernel
/-- Cell 7 at j = 728: u = 35 + 728*256 = 186403, B = 107368210, arrivals 187/187. -/
theorem cell7_arrivals :
    iter 187 107368210 = 1 ∧ iter 187 966313889 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107368210 ↔ P 966313889 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 10748945. -/
theorem cell7_meet : iter 16 107368210 = iter 16 966313889 := by
  decide +kernel
/-- Cell 8 at j = 728: u = 419 + 728*512 = 373155, B = 214937362, arrivals 104/104. -/
theorem cell8_arrivals :
    iter 104 214937362 = 1 ∧ iter 104 1934436257 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 214937362 ↔ P 1934436257 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 16138505. -/
theorem cell8_meet : iter 18 214937362 = iter 18 1934436257 := by
  decide +kernel
/-- Cell 9 at j = 728: u = 675 + 728*1024 = 746147, B = 429780754, arrivals 105/189. -/
theorem cell9_arrivals :
    iter 105 429780754 = 1 ∧ iter 189 3868026785 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 429780754 ↔ P 3868026785 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 188, value 2. -/
theorem cell9_meet : iter 188 429780754 = iter 188 3868026785 := by
  decide +kernel
/-- Cell 10 at j = 728: u = 163 + 728*2048 = 1491107, B = 858877714, arrivals 87/125. -/
theorem cell10_arrivals :
    iter 87 858877714 = 1 ∧ iter 125 7729899425 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 858877714 ↔ P 7729899425 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 124, value 2. -/
theorem cell10_meet : iter 124 858877714 = iter 124 7729899425 := by
  decide +kernel
/-- Cell 11 at j = 728: u = 1187 + 728*4096 = 2983075, B = 1718251282, arrivals 256/191. -/
theorem cell11_arrivals :
    iter 256 1718251282 = 1 ∧ iter 191 15464261537 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1718251282 ↔ P 15464261537 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1718251282 ≠ iter k 15464261537 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 728: u = 7331 + 728*8192 = 5971107, B = 3439357714, arrivals 116/341. -/
theorem cell12_arrivals :
    iter 116 3439357714 = 1 ∧ iter 341 30954219425 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3439357714 ↔ P 30954219425 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3439357714 ≠ iter k 30954219425 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 728: u = 3235 + 728*16384 = 11930787, B = 6872133394, arrivals 117/117. -/
theorem cell13_arrivals :
    iter 117 6872133394 = 1 ∧ iter 117 61849200545 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6872133394 ↔ P 61849200545 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 82, value 641. -/
theorem cell13_meet : iter 82 6872133394 = iter 82 61849200545 := by
  decide +kernel
/-- Cell 14 at j = 728: u = 11427 + 728*32768 = 23866531, B = 13747121938, arrivals 91/194. -/
theorem cell14_arrivals :
    iter 91 13747121938 = 1 ∧ iter 194 123724097441 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13747121938 ↔ P 123724097441 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 13747121938 ≠ iter k 123724097441 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 728: u = 27811 + 728*131072 = 95448227, B = 54978178834, arrivals 242/261. -/
theorem cell16_arrivals :
    iter 242 54978178834 = 1 ∧ iter 261 494803609505 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54978178834 ↔ P 494803609505 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 54978178834 ≠ iter k 494803609505 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 728: u = 224419 + 728*262144 = 191065251, B = 110053584658, arrivals 189/121. -/
theorem cell17_arrivals :
    iter 189 110053584658 = 1 ∧ iter 121 990482261921 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110053584658 ↔ P 990482261921 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 188, value 2. -/
theorem cell17_meet : iter 188 110053584658 = iter 188 990482261921 := by
  decide +kernel
/-- Cell 18 at j = 728: u = 93347 + 728*524288 = 381775011, B = 219902406418, arrivals 244/160. -/
theorem cell18_arrivals :
    iter 244 219902406418 = 1 ∧ iter 160 1979121657761 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 219902406418 ↔ P 1979121657761 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 243, value 2. -/
theorem cell18_meet : iter 243 219902406418 = iter 243 1979121657761 := by
  decide +kernel
/-- Cell 28 at j = 728: u = 409824419 + 728*452984832 = 330182782115, B = 190185282498322, arrivals 195/249. -/
theorem cell28_arrivals :
    iter 195 190185282498322 = 1 ∧ iter 249 1711667542484897 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 190185282498322 ↔ P 1711667542484897 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 248, value 2. -/
theorem cell28_meet : iter 248 190185282498322 = iter 248 1711667542484897 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 728: [3, 4, 5, 11, 12, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6715666 ≠ iter k 60440993 ∧
    iter k 13429522 ≠ iter k 120865697 ∧
    iter k 26838802 ≠ iter k 241549217 ∧
    iter k 1718251282 ≠ iter k 15464261537 ∧
    iter k 3439357714 ≠ iter k 30954219425 ∧
    iter k 13747121938 ≠ iter k 123724097441 ∧
    iter k 54978178834 ≠ iter k 494803609505 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ728
