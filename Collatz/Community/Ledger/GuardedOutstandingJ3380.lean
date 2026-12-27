set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3380.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3380, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3380 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3380.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3380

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










/-- Cell 0 at j = 3380: u = 0 + 3380*2 = 6760, B = 3893842, arrivals 133/114. -/
theorem cell0_arrivals :
    iter 133 3893842 = 1 ∧ iter 114 35044577 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3893842 ↔ P 35044577 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3893842 ≠ iter k 35044577 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3380: u = 1 + 3380*4 = 13521, B = 7788178, arrivals 123/123. -/
theorem cell1_arrivals :
    iter 123 7788178 = 1 ∧ iter 123 70093601 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7788178 ↔ P 70093601 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 23, value 164468. -/
theorem cell1_meet : iter 23 7788178 = iter 23 70093601 := by
  decide +kernel
/-- Cell 2 at j = 3380: u = 7 + 3380*8 = 27047, B = 15579154, arrivals 135/105. -/
theorem cell2_arrivals :
    iter 135 15579154 = 1 ∧ iter 105 140212385 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15579154 ↔ P 140212385 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 134, value 2. -/
theorem cell2_meet : iter 134 15579154 = iter 134 140212385 := by
  decide +kernel
/-- Cell 3 at j = 3380: u = 11 + 3380*16 = 54091, B = 31156498, arrivals 106/136. -/
theorem cell3_arrivals :
    iter 106 31156498 = 1 ∧ iter 136 280408481 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31156498 ↔ P 280408481 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 135, value 2. -/
theorem cell3_meet : iter 135 31156498 = iter 135 280408481 := by
  decide +kernel
/-- Cell 4 at j = 3380: u = 19 + 3380*32 = 108179, B = 62311186, arrivals 126/126. -/
theorem cell4_arrivals :
    iter 126 62311186 = 1 ∧ iter 126 560800673 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62311186 ↔ P 560800673 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 22, value 877241. -/
theorem cell4_meet : iter 22 62311186 = iter 22 560800673 := by
  decide +kernel
/-- Cell 5 at j = 3380: u = 3 + 3380*64 = 216323, B = 124602130, arrivals 138/138. -/
theorem cell5_arrivals :
    iter 138 124602130 = 1 ∧ iter 138 1121419169 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124602130 ↔ P 1121419169 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 109, value 911. -/
theorem cell5_meet : iter 109 124602130 = iter 109 1121419169 := by
  decide +kernel
/-- Cell 6 at j = 3380: u = 99 + 3380*128 = 432739, B = 249257746, arrivals 71/139. -/
theorem cell6_arrivals :
    iter 71 249257746 = 1 ∧ iter 139 2243319713 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 249257746 ↔ P 2243319713 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 138, value 2. -/
theorem cell6_meet : iter 138 249257746 = iter 138 2243319713 := by
  decide +kernel
/-- Cell 7 at j = 3380: u = 35 + 3380*256 = 865315, B = 498421522, arrivals 129/129. -/
theorem cell7_arrivals :
    iter 129 498421522 = 1 ∧ iter 129 4485793697 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 498421522 ↔ P 4485793697 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 49898432. -/
theorem cell7_meet : iter 16 498421522 = iter 16 4485793697 := by
  decide +kernel
/-- Cell 8 at j = 3380: u = 419 + 3380*512 = 1730979, B = 997043986, arrivals 179/125. -/
theorem cell8_arrivals :
    iter 179 997043986 = 1 ∧ iter 125 8973395873 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 997043986 ↔ P 8973395873 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 178, value 2. -/
theorem cell8_meet : iter 178 997043986 = iter 178 8973395873 := by
  decide +kernel
/-- Cell 9 at j = 3380: u = 675 + 3380*1024 = 3461795, B = 1993994002, arrivals 142/142. -/
theorem cell9_arrivals :
    iter 142 1993994002 = 1 ∧ iter 142 17945946017 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1993994002 ↔ P 17945946017 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 35, value 7494374. -/
theorem cell9_meet : iter 35 1993994002 = iter 35 17945946017 := by
  decide +kernel
/-- Cell 10 at j = 3380: u = 163 + 3380*2048 = 6922403, B = 3987304210, arrivals 143/132. -/
theorem cell10_arrivals :
    iter 143 3987304210 = 1 ∧ iter 132 35885737889 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3987304210 ↔ P 35885737889 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3987304210 ≠ iter k 35885737889 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3380: u = 1187 + 3380*4096 = 13845667, B = 7975104274, arrivals 144/144. -/
theorem cell11_arrivals :
    iter 144 7975104274 = 1 ∧ iter 144 71775938465 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7975104274 ↔ P 71775938465 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 24, value 84207404. -/
theorem cell11_meet : iter 24 7975104274 = iter 24 71775938465 := by
  decide +kernel
/-- Cell 12 at j = 3380: u = 7331 + 3380*8192 = 27696291, B = 15953063698, arrivals 77/129. -/
theorem cell12_arrivals :
    iter 77 15953063698 = 1 ∧ iter 129 143577573281 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15953063698 ↔ P 143577573281 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 128, value 2. -/
theorem cell12_meet : iter 128 15953063698 = iter 128 143577573281 := by
  decide +kernel
/-- Cell 13 at j = 3380: u = 3235 + 3380*16384 = 55381155, B = 31899545362, arrivals 303/219. -/
theorem cell13_arrivals :
    iter 303 31899545362 = 1 ∧ iter 219 287095908257 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31899545362 ↔ P 287095908257 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 302, value 2. -/
theorem cell13_meet : iter 302 31899545362 = iter 302 287095908257 := by
  decide +kernel
/-- Cell 14 at j = 3380: u = 11427 + 3380*32768 = 110767267, B = 63801945874, arrivals 147/147. -/
theorem cell14_arrivals :
    iter 147 63801945874 = 1 ∧ iter 147 574217512865 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63801945874 ↔ P 574217512865 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 42, value 151747121. -/
theorem cell14_meet : iter 42 63801945874 = iter 42 574217512865 := by
  decide +kernel
/-- Cell 16 at j = 3380: u = 27811 + 3380*131072 = 443051171, B = 255197474578, arrivals 184/149. -/
theorem cell16_arrivals :
    iter 184 255197474578 = 1 ∧ iter 149 2296777271201 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 255197474578 ↔ P 2296777271201 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 255197474578 ≠ iter k 2296777271201 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3380: u = 224419 + 3380*262144 = 886271139, B = 510492176146, arrivals 150/158. -/
theorem cell17_arrivals :
    iter 150 510492176146 = 1 ∧ iter 158 4594429585313 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 510492176146 ↔ P 4594429585313 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 157, value 2. -/
theorem cell17_meet : iter 157 510492176146 = iter 157 4594429585313 := by
  decide +kernel
/-- Cell 18 at j = 3380: u = 93347 + 3380*524288 = 1772186787, B = 1020779589394, arrivals 170/170. -/
theorem cell18_arrivals :
    iter 170 1020779589394 = 1 ∧ iter 170 9187016304545 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1020779589394 ↔ P 9187016304545 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 43, value 134879519. -/
theorem cell18_meet : iter 43 1020779589394 = iter 43 9187016304545 := by
  decide +kernel
/-- Cell 28 at j = 3380: u = 409824419 + 3380*452984832 = 1531498556579, B = 882143168589586, arrivals 224/224. -/
theorem cell28_arrivals :
    iter 224 882143168589586 = 1 ∧ iter 224 7939288517306273 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 882143168589586 ↔ P 7939288517306273 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 51, value 2987329818098. -/
theorem cell28_meet : iter 51 882143168589586 = iter 51 7939288517306273 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 3380: [0, 10, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3893842 ≠ iter k 35044577 ∧
    iter k 3987304210 ≠ iter k 35885737889 ∧
    iter k 255197474578 ≠ iter k 2296777271201 :=
  ⟨cell0_never_meet k, cell10_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3380
