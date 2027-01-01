set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 630.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 630, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 630 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 630.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ630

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










/-- Cell 0 at j = 630: u = 0 + 630*2 = 1260, B = 725842, arrivals 80/118. -/
theorem cell0_arrivals :
    iter 80 725842 = 1 ∧ iter 118 6532577 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 725842 ↔ P 6532577 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 117, value 2. -/
theorem cell0_meet : iter 117 725842 = iter 117 6532577 := by
  decide +kernel
/-- Cell 1 at j = 630: u = 1 + 630*4 = 2521, B = 1452178, arrivals 65/65. -/
theorem cell1_arrivals :
    iter 65 1452178 = 1 ∧ iter 65 13069601 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1452178 ↔ P 13069601 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 18, value 109037. -/
theorem cell1_meet : iter 18 1452178 = iter 18 13069601 := by
  decide +kernel
/-- Cell 2 at j = 630: u = 7 + 630*8 = 5047, B = 2907154, arrivals 66/85. -/
theorem cell2_arrivals :
    iter 66 2907154 = 1 ∧ iter 85 26164385 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2907154 ↔ P 26164385 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2907154 ≠ iter k 26164385 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 630: u = 11 + 630*16 = 10091, B = 5812498, arrivals 102/197. -/
theorem cell3_arrivals :
    iter 102 5812498 = 1 ∧ iter 197 52312481 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5812498 ↔ P 52312481 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 5812498 ≠ iter k 52312481 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 630: u = 19 + 630*32 = 20179, B = 11623186, arrivals 114/160. -/
theorem cell4_arrivals :
    iter 114 11623186 = 1 ∧ iter 160 104608673 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11623186 ↔ P 104608673 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 159, value 2. -/
theorem cell4_meet : iter 159 11623186 = iter 159 104608673 := by
  decide +kernel
/-- Cell 5 at j = 630: u = 3 + 630*64 = 40323, B = 23226130, arrivals 88/161. -/
theorem cell5_arrivals :
    iter 88 23226130 = 1 ∧ iter 161 209035169 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23226130 ↔ P 209035169 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 23226130 ≠ iter k 209035169 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 630: u = 99 + 630*128 = 80739, B = 46505746, arrivals 124/78. -/
theorem cell6_arrivals :
    iter 124 46505746 = 1 ∧ iter 78 418551713 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46505746 ↔ P 418551713 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 123, value 2. -/
theorem cell6_meet : iter 123 46505746 = iter 123 418551713 := by
  decide +kernel
/-- Cell 7 at j = 630: u = 35 + 630*256 = 161315, B = 92917522, arrivals 125/87. -/
theorem cell7_arrivals :
    iter 125 92917522 = 1 ∧ iter 87 836257697 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92917522 ↔ P 836257697 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 124, value 2. -/
theorem cell7_meet : iter 124 92917522 = iter 124 836257697 := by
  decide +kernel
/-- Cell 8 at j = 630: u = 419 + 630*512 = 322979, B = 186035986, arrivals 126/80. -/
theorem cell8_arrivals :
    iter 126 186035986 = 1 ∧ iter 80 1674323873 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 186035986 ↔ P 1674323873 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 125, value 2. -/
theorem cell8_meet : iter 125 186035986 = iter 125 1674323873 := by
  decide +kernel
/-- Cell 9 at j = 630: u = 675 + 630*1024 = 645795, B = 371978002, arrivals 146/127. -/
theorem cell9_arrivals :
    iter 146 371978002 = 1 ∧ iter 127 3347802017 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 371978002 ↔ P 3347802017 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 371978002 ≠ iter k 3347802017 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 630: u = 163 + 630*2048 = 1290403, B = 743272210, arrivals 128/147. -/
theorem cell10_arrivals :
    iter 128 743272210 = 1 ∧ iter 147 6689449889 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 743272210 ↔ P 6689449889 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 743272210 ≠ iter k 6689449889 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 630: u = 1187 + 630*4096 = 2581667, B = 1487040274, arrivals 94/94. -/
theorem cell11_arrivals :
    iter 94 1487040274 = 1 ∧ iter 94 13383362465 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1487040274 ↔ P 13383362465 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 41, value 785954. -/
theorem cell11_meet : iter 41 1487040274 = iter 41 13383362465 := by
  decide +kernel
/-- Cell 12 at j = 630: u = 7331 + 630*8192 = 5168291, B = 2976935698, arrivals 122/149. -/
theorem cell12_arrivals :
    iter 122 2976935698 = 1 ∧ iter 149 26792421281 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2976935698 ↔ P 26792421281 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2976935698 ≠ iter k 26792421281 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 630: u = 3235 + 630*16384 = 10325155, B = 5947289362, arrivals 93/196. -/
theorem cell13_arrivals :
    iter 93 5947289362 = 1 ∧ iter 196 53525604257 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5947289362 ↔ P 53525604257 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 5947289362 ≠ iter k 53525604257 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 630: u = 11427 + 630*32768 = 20655267, B = 11897433874, arrivals 151/151. -/
theorem cell14_arrivals :
    iter 151 11897433874 = 1 ∧ iter 151 107076904865 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11897433874 ↔ P 107076904865 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 68, value 2016776. -/
theorem cell14_meet : iter 68 11897433874 = iter 68 107076904865 := by
  decide +kernel
/-- Cell 16 at j = 630: u = 27811 + 630*131072 = 82603171, B = 47579426578, arrivals 96/161. -/
theorem cell16_arrivals :
    iter 96 47579426578 = 1 ∧ iter 161 428214839201 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47579426578 ↔ P 428214839201 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 47579426578 ≠ iter k 428214839201 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 630: u = 224419 + 630*262144 = 165375139, B = 95256080146, arrivals 192/238. -/
theorem cell17_arrivals :
    iter 192 95256080146 = 1 ∧ iter 238 857304721313 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95256080146 ↔ P 857304721313 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 237, value 2. -/
theorem cell17_meet : iter 237 95256080146 = iter 237 857304721313 := by
  decide +kernel
/-- Cell 18 at j = 630: u = 93347 + 630*524288 = 330394787, B = 190307397394, arrivals 136/101. -/
theorem cell18_arrivals :
    iter 136 190307397394 = 1 ∧ iter 101 1712766576545 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 190307397394 ↔ P 1712766576545 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 190307397394 ≠ iter k 1712766576545 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 630: u = 409824419 + 630*452984832 = 285790268579, B = 164615194701586, arrivals 225/225. -/
theorem cell28_arrivals :
    iter 225 164615194701586 = 1 ∧ iter 225 1481536752314273 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 164615194701586 ↔ P 1481536752314273 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 54, value 7742505494. -/
theorem cell28_meet : iter 54 164615194701586 = iter 54 1481536752314273 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 630: [2, 3, 5, 9, 10, 12, 13, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2907154 ≠ iter k 26164385 ∧
    iter k 5812498 ≠ iter k 52312481 ∧
    iter k 23226130 ≠ iter k 209035169 ∧
    iter k 371978002 ≠ iter k 3347802017 ∧
    iter k 743272210 ≠ iter k 6689449889 ∧
    iter k 2976935698 ≠ iter k 26792421281 ∧
    iter k 5947289362 ≠ iter k 53525604257 ∧
    iter k 47579426578 ≠ iter k 428214839201 ∧
    iter k 190307397394 ≠ iter k 1712766576545 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ630
