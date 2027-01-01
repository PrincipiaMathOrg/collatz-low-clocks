set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2235.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2235, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2235 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2235.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2235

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










/-- Cell 0 at j = 2235: u = 0 + 2235*2 = 4470, B = 2574802, arrivals 115/245. -/
theorem cell0_arrivals :
    iter 115 2574802 = 1 ∧ iter 245 23173217 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2574802 ↔ P 23173217 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 244, value 2. -/
theorem cell0_meet : iter 244 2574802 = iter 244 23173217 := by
  decide +kernel
/-- Cell 1 at j = 2235: u = 1 + 2235*4 = 8941, B = 5150098, arrivals 86/116. -/
theorem cell1_arrivals :
    iter 86 5150098 = 1 ∧ iter 116 46350881 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5150098 ↔ P 46350881 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 115, value 2. -/
theorem cell1_meet : iter 115 5150098 = iter 115 46350881 := by
  decide +kernel
/-- Cell 2 at j = 2235: u = 7 + 2235*8 = 17887, B = 10302994, arrivals 106/106. -/
theorem cell2_arrivals :
    iter 106 10302994 = 1 ∧ iter 106 92726945 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10302994 ↔ P 92726945 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 27, value 367157. -/
theorem cell2_meet : iter 27 10302994 = iter 27 92726945 := by
  decide +kernel
/-- Cell 3 at j = 2235: u = 11 + 2235*16 = 35771, B = 20604178, arrivals 153/137. -/
theorem cell3_arrivals :
    iter 153 20604178 = 1 ∧ iter 137 185437601 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20604178 ↔ P 185437601 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 152, value 2. -/
theorem cell3_meet : iter 152 20604178 = iter 152 185437601 := by
  decide +kernel
/-- Cell 4 at j = 2235: u = 19 + 2235*32 = 71539, B = 41206546, arrivals 127/211. -/
theorem cell4_arrivals :
    iter 127 41206546 = 1 ∧ iter 211 370858913 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41206546 ↔ P 370858913 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 210, value 2. -/
theorem cell4_meet : iter 210 41206546 = iter 210 370858913 := by
  decide +kernel
/-- Cell 5 at j = 2235: u = 3 + 2235*64 = 143043, B = 82392850, arrivals 58/90. -/
theorem cell5_arrivals :
    iter 58 82392850 = 1 ∧ iter 90 741535649 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82392850 ↔ P 741535649 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 89, value 2. -/
theorem cell5_meet : iter 89 82392850 = iter 89 741535649 := by
  decide +kernel
/-- Cell 6 at j = 2235: u = 99 + 2235*128 = 286179, B = 164839186, arrivals 129/156. -/
theorem cell6_arrivals :
    iter 129 164839186 = 1 ∧ iter 156 1483552673 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 164839186 ↔ P 1483552673 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 164839186 ≠ iter k 1483552673 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2235: u = 35 + 2235*256 = 572195, B = 329584402, arrivals 157/157. -/
theorem cell7_arrivals :
    iter 157 329584402 = 1 ∧ iter 157 2966259617 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 329584402 ↔ P 2966259617 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 31, value 178377734. -/
theorem cell7_meet : iter 31 329584402 = iter 31 2966259617 := by
  decide +kernel
/-- Cell 8 at j = 2235: u = 419 + 2235*512 = 1144739, B = 659369746, arrivals 142/161. -/
theorem cell8_arrivals :
    iter 142 659369746 = 1 ∧ iter 161 5934327713 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 659369746 ↔ P 5934327713 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 659369746 ≠ iter k 5934327713 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2235: u = 675 + 2235*1024 = 2289315, B = 1318645522, arrivals 143/62. -/
theorem cell9_arrivals :
    iter 143 1318645522 = 1 ∧ iter 62 11867809697 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1318645522 ↔ P 11867809697 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1318645522 ≠ iter k 11867809697 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2235: u = 163 + 2235*2048 = 4577443, B = 2636607250, arrivals 125/133. -/
theorem cell10_arrivals :
    iter 125 2636607250 = 1 ∧ iter 133 23729465249 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2636607250 ↔ P 23729465249 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 132, value 2. -/
theorem cell10_meet : iter 132 2636607250 = iter 132 23729465249 := by
  decide +kernel
/-- Cell 11 at j = 2235: u = 1187 + 2235*4096 = 9155747, B = 5273710354, arrivals 145/164. -/
theorem cell11_arrivals :
    iter 145 5273710354 = 1 ∧ iter 164 47463393185 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5273710354 ↔ P 47463393185 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5273710354 ≠ iter k 47463393185 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2235: u = 7331 + 2235*8192 = 18316451, B = 10550275858, arrivals 146/135. -/
theorem cell12_arrivals :
    iter 146 10550275858 = 1 ∧ iter 135 94952482721 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10550275858 ↔ P 94952482721 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10550275858 ≠ iter k 94952482721 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2235: u = 3235 + 2235*16384 = 36621475, B = 21093969682, arrivals 258/258. -/
theorem cell13_arrivals :
    iter 258 21093969682 = 1 ∧ iter 258 189845727137 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21093969682 ↔ P 189845727137 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 122, value 40871. -/
theorem cell13_meet : iter 122 21093969682 = iter 122 189845727137 := by
  decide +kernel
/-- Cell 14 at j = 2235: u = 11427 + 2235*32768 = 73247907, B = 42190794514, arrivals 167/137. -/
theorem cell14_arrivals :
    iter 167 42190794514 = 1 ∧ iter 137 379717150625 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42190794514 ↔ P 379717150625 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 166, value 2. -/
theorem cell14_meet : iter 166 42190794514 = iter 166 379717150625 := by
  decide +kernel
/-- Cell 16 at j = 2235: u = 27811 + 2235*131072 = 292973731, B = 168752869138, arrivals 242/242. -/
theorem cell16_arrivals :
    iter 242 168752869138 = 1 ∧ iter 242 1518775822241 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 168752869138 ↔ P 1518775822241 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 334092206. -/
theorem cell16_meet : iter 28 168752869138 = iter 28 1518775822241 := by
  decide +kernel
/-- Cell 17 at j = 2235: u = 224419 + 2235*262144 = 586116259, B = 337602965266, arrivals 159/178. -/
theorem cell17_arrivals :
    iter 159 337602965266 = 1 ∧ iter 178 3038426687393 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 337602965266 ↔ P 3038426687393 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 337602965266 ≠ iter k 3038426687393 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2235: u = 93347 + 2235*524288 = 1171877027, B = 675001167634, arrivals 160/168. -/
theorem cell18_arrivals :
    iter 160 675001167634 = 1 ∧ iter 168 6075010508705 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 675001167634 ↔ P 6075010508705 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 167, value 2. -/
theorem cell18_meet : iter 167 675001167634 = iter 167 6075010508705 := by
  decide +kernel
/-- Cell 28 at j = 2235: u = 409824419 + 2235*452984832 = 1012830923939, B = 583390612188946, arrivals 173/257. -/
theorem cell28_arrivals :
    iter 173 583390612188946 = 1 ∧ iter 257 5250515509700513 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 583390612188946 ↔ P 5250515509700513 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 256, value 2. -/
theorem cell28_meet : iter 256 583390612188946 = iter 256 5250515509700513 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2235: [6, 8, 9, 11, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 164839186 ≠ iter k 1483552673 ∧
    iter k 659369746 ≠ iter k 5934327713 ∧
    iter k 1318645522 ≠ iter k 11867809697 ∧
    iter k 5273710354 ≠ iter k 47463393185 ∧
    iter k 10550275858 ≠ iter k 94952482721 ∧
    iter k 337602965266 ≠ iter k 3038426687393 :=
  ⟨cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2235
