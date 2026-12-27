set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3440.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3440, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3440 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3440.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3440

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










/-- Cell 0 at j = 3440: u = 0 + 3440*2 = 6880, B = 3962962, arrivals 111/65. -/
theorem cell0_arrivals :
    iter 111 3962962 = 1 ∧ iter 65 35666657 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3962962 ↔ P 35666657 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 110, value 2. -/
theorem cell0_meet : iter 110 3962962 = iter 110 35666657 := by
  decide +kernel
/-- Cell 1 at j = 3440: u = 1 + 3440*4 = 13761, B = 7926418, arrivals 66/215. -/
theorem cell1_arrivals :
    iter 66 7926418 = 1 ∧ iter 215 71337761 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7926418 ↔ P 71337761 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7926418 ≠ iter k 71337761 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3440: u = 7 + 3440*8 = 27527, B = 15855634, arrivals 113/170. -/
theorem cell2_arrivals :
    iter 113 15855634 = 1 ∧ iter 170 142700705 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15855634 ↔ P 142700705 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15855634 ≠ iter k 142700705 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3440: u = 11 + 3440*16 = 55051, B = 31709458, arrivals 190/125. -/
theorem cell3_arrivals :
    iter 190 31709458 = 1 ∧ iter 125 285385121 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31709458 ↔ P 285385121 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 31709458 ≠ iter k 285385121 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3440: u = 19 + 3440*32 = 110099, B = 63417106, arrivals 191/118. -/
theorem cell4_arrivals :
    iter 191 63417106 = 1 ∧ iter 118 570753953 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63417106 ↔ P 570753953 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 63417106 ≠ iter k 570753953 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3440: u = 3 + 3440*64 = 220163, B = 126813970, arrivals 89/89. -/
theorem cell5_arrivals :
    iter 89 126813970 = 1 ∧ iter 89 1141325729 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126813970 ↔ P 1141325729 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 22, value 16068017. -/
theorem cell5_meet : iter 22 126813970 = iter 22 1141325729 := by
  decide +kernel
/-- Cell 6 at j = 3440: u = 99 + 3440*128 = 440419, B = 253681426, arrivals 250/193. -/
theorem cell6_arrivals :
    iter 250 253681426 = 1 ∧ iter 193 2283132833 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 253681426 ↔ P 2283132833 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 253681426 ≠ iter k 2283132833 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3440: u = 35 + 3440*256 = 880675, B = 507268882, arrivals 194/194. -/
theorem cell7_arrivals :
    iter 194 507268882 = 1 ∧ iter 194 4565419937 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 507268882 ↔ P 4565419937 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 50784167. -/
theorem cell7_meet : iter 16 507268882 = iter 16 4565419937 := by
  decide +kernel
/-- Cell 8 at j = 3440: u = 419 + 3440*512 = 1761699, B = 1014738706, arrivals 195/195. -/
theorem cell8_arrivals :
    iter 195 1014738706 = 1 ∧ iter 195 9132648353 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1014738706 ↔ P 9132648353 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 76191338. -/
theorem cell8_meet : iter 18 1014738706 = iter 18 9132648353 := by
  decide +kernel
/-- Cell 9 at j = 3440: u = 675 + 3440*1024 = 3523235, B = 2029383442, arrivals 123/196. -/
theorem cell9_arrivals :
    iter 123 2029383442 = 1 ∧ iter 196 18264450977 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2029383442 ↔ P 18264450977 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2029383442 ≠ iter k 18264450977 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3440: u = 163 + 3440*2048 = 7045283, B = 4058083090, arrivals 140/178. -/
theorem cell10_arrivals :
    iter 140 4058083090 = 1 ∧ iter 178 36522747809 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4058083090 ↔ P 36522747809 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 177, value 2. -/
theorem cell10_meet : iter 177 4058083090 = iter 177 36522747809 := by
  decide +kernel
/-- Cell 11 at j = 3440: u = 1187 + 3440*4096 = 14091427, B = 8116662034, arrivals 95/225. -/
theorem cell11_arrivals :
    iter 95 8116662034 = 1 ∧ iter 225 73049958305 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8116662034 ↔ P 73049958305 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 224, value 2. -/
theorem cell11_meet : iter 224 8116662034 = iter 224 73049958305 := by
  decide +kernel
/-- Cell 12 at j = 3440: u = 7331 + 3440*8192 = 28187811, B = 16236179218, arrivals 123/180. -/
theorem cell12_arrivals :
    iter 123 16236179218 = 1 ∧ iter 180 146125612961 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16236179218 ↔ P 146125612961 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16236179218 ≠ iter k 146125612961 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3440: u = 3235 + 3440*16384 = 56364195, B = 32465776402, arrivals 181/143. -/
theorem cell13_arrivals :
    iter 181 32465776402 = 1 ∧ iter 143 292191987617 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32465776402 ↔ P 292191987617 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 180, value 2. -/
theorem cell13_meet : iter 180 32465776402 = iter 180 292191987617 := by
  decide +kernel
/-- Cell 14 at j = 3440: u = 11427 + 3440*32768 = 112733347, B = 64934407954, arrivals 98/144. -/
theorem cell14_arrivals :
    iter 98 64934407954 = 1 ∧ iter 144 584409671585 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64934407954 ↔ P 584409671585 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 143, value 2. -/
theorem cell14_meet : iter 143 64934407954 = iter 143 584409671585 := by
  decide +kernel
/-- Cell 16 at j = 3440: u = 27811 + 3440*131072 = 450915491, B = 259727322898, arrivals 114/222. -/
theorem cell16_arrivals :
    iter 114 259727322898 = 1 ∧ iter 222 2337545906081 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 259727322898 ↔ P 2337545906081 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 221, value 2. -/
theorem cell16_meet : iter 221 259727322898 = iter 221 2337545906081 := by
  decide +kernel
/-- Cell 17 at j = 3440: u = 224419 + 3440*262144 = 901999779, B = 519551872786, arrivals 185/204. -/
theorem cell17_arrivals :
    iter 185 519551872786 = 1 ∧ iter 204 4675966855073 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 519551872786 ↔ P 4675966855073 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 519551872786 ≠ iter k 4675966855073 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3440: u = 93347 + 3440*524288 = 1803644067, B = 1038898982674, arrivals 132/102. -/
theorem cell18_arrivals :
    iter 132 1038898982674 = 1 ∧ iter 102 9350090844065 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1038898982674 ↔ P 9350090844065 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 131, value 2. -/
theorem cell18_meet : iter 131 1038898982674 = iter 131 9350090844065 := by
  decide +kernel
/-- Cell 28 at j = 3440: u = 409824419 + 3440*452984832 = 1558677646499, B = 897798324383506, arrivals 221/221. -/
theorem cell28_arrivals :
    iter 221 897798324383506 = 1 ∧ iter 221 8080184919451553 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 897798324383506 ↔ P 8080184919451553 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 48, value 900843007691. -/
theorem cell28_meet : iter 48 897798324383506 = iter 48 8080184919451553 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3440: [1, 2, 3, 4, 6, 9, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7926418 ≠ iter k 71337761 ∧
    iter k 15855634 ≠ iter k 142700705 ∧
    iter k 31709458 ≠ iter k 285385121 ∧
    iter k 63417106 ≠ iter k 570753953 ∧
    iter k 253681426 ≠ iter k 2283132833 ∧
    iter k 2029383442 ≠ iter k 18264450977 ∧
    iter k 16236179218 ≠ iter k 146125612961 ∧
    iter k 519551872786 ≠ iter k 4675966855073 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell9_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3440
