set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3072.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3072, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3072 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3072.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3072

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










/-- Cell 0 at j = 3072: u = 0 + 3072*2 = 6144, B = 3539026, arrivals 87/171. -/
theorem cell0_arrivals :
    iter 87 3539026 = 1 ∧ iter 171 31851233 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3539026 ↔ P 31851233 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 170, value 2. -/
theorem cell0_meet : iter 170 3539026 = iter 170 31851233 := by
  decide +kernel
/-- Cell 1 at j = 3072: u = 1 + 3072*4 = 12289, B = 7078546, arrivals 126/107. -/
theorem cell1_arrivals :
    iter 126 7078546 = 1 ∧ iter 107 63706913 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7078546 ↔ P 63706913 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7078546 ≠ iter k 63706913 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3072: u = 7 + 3072*8 = 24583, B = 14159890, arrivals 54/249. -/
theorem cell2_arrivals :
    iter 54 14159890 = 1 ∧ iter 249 127439009 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14159890 ↔ P 127439009 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14159890 ≠ iter k 127439009 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3072: u = 11 + 3072*16 = 49163, B = 28317970, arrivals 193/147. -/
theorem cell3_arrivals :
    iter 193 28317970 = 1 ∧ iter 147 254861729 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28317970 ↔ P 254861729 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 192, value 2. -/
theorem cell3_meet : iter 192 28317970 = iter 192 254861729 := by
  decide +kernel
/-- Cell 4 at j = 3072: u = 19 + 3072*32 = 98323, B = 56634130, arrivals 148/118. -/
theorem cell4_arrivals :
    iter 148 56634130 = 1 ∧ iter 118 509707169 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56634130 ↔ P 509707169 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 147, value 2. -/
theorem cell4_meet : iter 147 56634130 = iter 147 509707169 := by
  decide +kernel
/-- Cell 5 at j = 3072: u = 3 + 3072*64 = 196611, B = 113248018, arrivals 176/187. -/
theorem cell5_arrivals :
    iter 176 113248018 = 1 ∧ iter 187 1019232161 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113248018 ↔ P 1019232161 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 113248018 ≠ iter k 1019232161 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3072: u = 99 + 3072*128 = 393315, B = 226549522, arrivals 177/172. -/
theorem cell6_arrivals :
    iter 177 226549522 = 1 ∧ iter 172 2038945697 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 226549522 ↔ P 2038945697 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 226549522 ≠ iter k 2038945697 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3072: u = 35 + 3072*256 = 786467, B = 453005074, arrivals 113/113. -/
theorem cell7_arrivals :
    iter 113 453005074 = 1 ∧ iter 113 4077045665 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 453005074 ↔ P 4077045665 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 45351659. -/
theorem cell7_meet : iter 16 453005074 = iter 16 4077045665 := by
  decide +kernel
/-- Cell 8 at j = 3072: u = 419 + 3072*512 = 1573283, B = 906211090, arrivals 133/133. -/
theorem cell8_arrivals :
    iter 133 906211090 = 1 ∧ iter 133 8155899809 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 906211090 ↔ P 8155899809 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 68042576. -/
theorem cell8_meet : iter 18 906211090 = iter 18 8155899809 := by
  decide +kernel
/-- Cell 9 at j = 3072: u = 675 + 3072*1024 = 3146403, B = 1812328210, arrivals 153/153. -/
theorem cell9_arrivals :
    iter 153 1812328210 = 1 ∧ iter 153 16310953889 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1812328210 ↔ P 16310953889 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 53, value 56828. -/
theorem cell9_meet : iter 53 1812328210 = iter 53 16310953889 := by
  decide +kernel
/-- Cell 10 at j = 3072: u = 163 + 3072*2048 = 6291619, B = 3623972626, arrivals 246/162. -/
theorem cell10_arrivals :
    iter 246 3623972626 = 1 ∧ iter 162 32615753633 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3623972626 ↔ P 32615753633 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 245, value 2. -/
theorem cell10_meet : iter 245 3623972626 = iter 245 32615753633 := by
  decide +kernel
/-- Cell 11 at j = 3072: u = 1187 + 3072*4096 = 12584099, B = 7248441106, arrivals 117/163. -/
theorem cell11_arrivals :
    iter 117 7248441106 = 1 ∧ iter 163 65235969953 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7248441106 ↔ P 65235969953 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 162, value 2. -/
theorem cell11_meet : iter 162 7248441106 = iter 162 65235969953 := by
  decide +kernel
/-- Cell 12 at j = 3072: u = 7331 + 3072*8192 = 25173155, B = 14499737362, arrivals 202/183. -/
theorem cell12_arrivals :
    iter 202 14499737362 = 1 ∧ iter 183 130497636257 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14499737362 ↔ P 130497636257 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14499737362 ≠ iter k 130497636257 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3072: u = 3235 + 3072*16384 = 50334883, B = 28992892690, arrivals 211/203. -/
theorem cell13_arrivals :
    iter 211 28992892690 = 1 ∧ iter 203 260936034209 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28992892690 ↔ P 260936034209 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 210, value 2. -/
theorem cell13_meet : iter 210 28992892690 = iter 210 260936034209 := by
  decide +kernel
/-- Cell 14 at j = 3072: u = 11427 + 3072*32768 = 100674723, B = 57988640530, arrivals 185/196. -/
theorem cell14_arrivals :
    iter 185 57988640530 = 1 ∧ iter 196 521897764769 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57988640530 ↔ P 521897764769 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 57988640530 ≠ iter k 521897764769 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3072: u = 27811 + 3072*131072 = 402680995, B = 231944253202, arrivals 179/168. -/
theorem cell16_arrivals :
    iter 179 231944253202 = 1 ∧ iter 168 2087498278817 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 231944253202 ↔ P 2087498278817 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 231944253202 ≠ iter k 2087498278817 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3072: u = 224419 + 3072*262144 = 805530787, B = 463985733394, arrivals 188/188. -/
theorem cell17_arrivals :
    iter 188 463985733394 = 1 ∧ iter 188 4175871600545 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 463985733394 ↔ P 4175871600545 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 91, value 2279. -/
theorem cell17_meet : iter 91 463985733394 = iter 91 4175871600545 := by
  decide +kernel
/-- Cell 18 at j = 3072: u = 93347 + 3072*524288 = 1610706083, B = 927766703890, arrivals 135/170. -/
theorem cell18_arrivals :
    iter 135 927766703890 = 1 ∧ iter 170 8349900335009 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 927766703890 ↔ P 8349900335009 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 927766703890 ≠ iter k 8349900335009 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3072: u = 409824419 + 3072*452984832 = 1391979228323, B = 801780035514130, arrivals 221/221. -/
theorem cell28_arrivals :
    iter 221 801780035514130 = 1 ∧ iter 221 7216020319627169 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 801780035514130 ↔ P 7216020319627169 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 55, value 6285149174. -/
theorem cell28_meet : iter 55 801780035514130 = iter 55 7216020319627169 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3072: [1, 2, 5, 6, 12, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7078546 ≠ iter k 63706913 ∧
    iter k 14159890 ≠ iter k 127439009 ∧
    iter k 113248018 ≠ iter k 1019232161 ∧
    iter k 226549522 ≠ iter k 2038945697 ∧
    iter k 14499737362 ≠ iter k 130497636257 ∧
    iter k 57988640530 ≠ iter k 521897764769 ∧
    iter k 231944253202 ≠ iter k 2087498278817 ∧
    iter k 927766703890 ≠ iter k 8349900335009 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3072
