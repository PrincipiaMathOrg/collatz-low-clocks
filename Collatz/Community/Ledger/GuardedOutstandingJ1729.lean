set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1729.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1729, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1729 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1729.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1729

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










/-- Cell 0 at j = 1729: u = 0 + 1729*2 = 3458, B = 1991890, arrivals 64/110. -/
theorem cell0_arrivals :
    iter 64 1991890 = 1 ∧ iter 110 17927009 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1991890 ↔ P 17927009 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 109, value 2. -/
theorem cell0_meet : iter 109 1991890 = iter 109 17927009 := by
  decide +kernel
/-- Cell 1 at j = 1729: u = 1 + 1729*4 = 6917, B = 3984274, arrivals 65/65. -/
theorem cell1_arrivals :
    iter 65 3984274 = 1 ∧ iter 65 35858465 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3984274 ↔ P 35858465 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 38, value 209. -/
theorem cell1_meet : iter 38 3984274 = iter 38 35858465 := by
  decide +kernel
/-- Cell 2 at j = 1729: u = 7 + 1729*8 = 13839, B = 7971346, arrivals 112/169. -/
theorem cell2_arrivals :
    iter 112 7971346 = 1 ∧ iter 169 71742113 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7971346 ↔ P 71742113 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7971346 ≠ iter k 71742113 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1729: u = 11 + 1729*16 = 27675, B = 15940882, arrivals 181/170. -/
theorem cell3_arrivals :
    iter 181 15940882 = 1 ∧ iter 170 143467937 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15940882 ↔ P 143467937 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 15940882 ≠ iter k 143467937 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1729: u = 19 + 1729*32 = 55347, B = 31879954, arrivals 171/152. -/
theorem cell4_arrivals :
    iter 171 31879954 = 1 ∧ iter 152 286919585 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31879954 ↔ P 286919585 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 31879954 ≠ iter k 286919585 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1729: u = 3 + 1729*64 = 110659, B = 63739666, arrivals 172/88. -/
theorem cell5_arrivals :
    iter 172 63739666 = 1 ∧ iter 88 573656993 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63739666 ↔ P 573656993 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 171, value 2. -/
theorem cell5_meet : iter 171 63739666 = iter 171 573656993 := by
  decide +kernel
/-- Cell 6 at j = 1729: u = 99 + 1729*128 = 221411, B = 127532818, arrivals 173/200. -/
theorem cell6_arrivals :
    iter 173 127532818 = 1 ∧ iter 200 1147795361 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127532818 ↔ P 1147795361 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 127532818 ≠ iter k 1147795361 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1729: u = 35 + 1729*256 = 442659, B = 254971666, arrivals 147/147. -/
theorem cell7_arrivals :
    iter 147 254971666 = 1 ∧ iter 147 2294744993 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 254971666 ↔ P 2294744993 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 38288936. -/
theorem cell7_meet : iter 17 254971666 = iter 17 2294744993 := by
  decide +kernel
/-- Cell 8 at j = 1729: u = 419 + 1729*512 = 885667, B = 510144274, arrivals 194/194. -/
theorem cell8_arrivals :
    iter 194 510144274 = 1 ∧ iter 194 4591298465 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 510144274 ↔ P 4591298465 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 128, value 47. -/
theorem cell8_meet : iter 128 510144274 = iter 128 4591298465 := by
  decide +kernel
/-- Cell 9 at j = 1729: u = 675 + 1729*1024 = 1771171, B = 1020194578, arrivals 122/92. -/
theorem cell9_arrivals :
    iter 122 1020194578 = 1 ∧ iter 92 9181751201 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1020194578 ↔ P 9181751201 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 121, value 2. -/
theorem cell9_meet : iter 121 1020194578 = iter 121 9181751201 := by
  decide +kernel
/-- Cell 10 at j = 1729: u = 163 + 1729*2048 = 3541155, B = 2039705362, arrivals 112/196. -/
theorem cell10_arrivals :
    iter 112 2039705362 = 1 ∧ iter 196 18357348257 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2039705362 ↔ P 18357348257 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 195, value 2. -/
theorem cell10_meet : iter 195 2039705362 = iter 195 18357348257 := by
  decide +kernel
/-- Cell 11 at j = 1729: u = 1187 + 1729*4096 = 7083171, B = 4079906578, arrivals 178/113. -/
theorem cell11_arrivals :
    iter 178 4079906578 = 1 ∧ iter 113 36719159201 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4079906578 ↔ P 36719159201 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4079906578 ≠ iter k 36719159201 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1729: u = 7331 + 1729*8192 = 14171299, B = 8162668306, arrivals 122/174. -/
theorem cell12_arrivals :
    iter 122 8162668306 = 1 ∧ iter 174 73464014753 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8162668306 ↔ P 73464014753 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 173, value 2. -/
theorem cell12_meet : iter 173 8162668306 = iter 173 73464014753 := by
  decide +kernel
/-- Cell 13 at j = 1729: u = 3235 + 1729*16384 = 28331171, B = 16318754578, arrivals 96/175. -/
theorem cell13_arrivals :
    iter 96 16318754578 = 1 ∧ iter 175 146868791201 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16318754578 ↔ P 146868791201 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 16318754578 ≠ iter k 146868791201 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1729: u = 11427 + 1729*32768 = 56667299, B = 32640364306, arrivals 116/162. -/
theorem cell14_arrivals :
    iter 116 32640364306 = 1 ∧ iter 162 293763278753 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32640364306 ↔ P 293763278753 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 161, value 2. -/
theorem cell14_meet : iter 161 32640364306 = iter 161 293763278753 := by
  decide +kernel
/-- Cell 16 at j = 1729: u = 27811 + 1729*131072 = 226651299, B = 130551148306, arrivals 99/99. -/
theorem cell16_arrivals :
    iter 99 130551148306 = 1 ∧ iter 99 1174960334753 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130551148306 ↔ P 1174960334753 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 43, value 5750075. -/
theorem cell16_meet : iter 43 130551148306 = iter 43 1174960334753 := by
  decide +kernel
/-- Cell 17 at j = 1729: u = 224419 + 1729*262144 = 453471395, B = 261199523602, arrivals 203/211. -/
theorem cell17_arrivals :
    iter 203 261199523602 = 1 ∧ iter 211 2350795712417 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 261199523602 ↔ P 2350795712417 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 210, value 2. -/
theorem cell17_meet : iter 210 261199523602 = iter 210 2350795712417 := by
  decide +kernel
/-- Cell 18 at j = 1729: u = 93347 + 1729*524288 = 906587299, B = 522194284306, arrivals 128/158. -/
theorem cell18_arrivals :
    iter 128 522194284306 = 1 ∧ iter 158 4699748558753 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 522194284306 ↔ P 4699748558753 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 157, value 2. -/
theorem cell18_meet : iter 157 522194284306 = iter 157 4699748558753 := by
  decide +kernel
/-- Cell 28 at j = 1729: u = 409824419 + 1729*452984832 = 783620598947, B = 451365464993554, arrivals 133/236. -/
theorem cell28_arrivals :
    iter 133 451365464993554 = 1 ∧ iter 236 4062289184941985 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 451365464993554 ↔ P 4062289184941985 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 451365464993554 ≠ iter k 4062289184941985 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 1729: [2, 3, 4, 6, 11, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7971346 ≠ iter k 71742113 ∧
    iter k 15940882 ≠ iter k 143467937 ∧
    iter k 31879954 ≠ iter k 286919585 ∧
    iter k 127532818 ≠ iter k 1147795361 ∧
    iter k 4079906578 ≠ iter k 36719159201 ∧
    iter k 16318754578 ≠ iter k 146868791201 ∧
    iter k 451365464993554 ≠ iter k 4062289184941985 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell11_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1729
