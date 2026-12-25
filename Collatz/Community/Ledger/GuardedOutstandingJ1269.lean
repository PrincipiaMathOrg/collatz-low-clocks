set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1269.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1269, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1269 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1269.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1269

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










/-- Cell 0 at j = 1269: u = 0 + 1269*2 = 2538, B = 1461970, arrivals 100/65. -/
theorem cell0_arrivals :
    iter 100 1461970 = 1 ∧ iter 65 13157729 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1461970 ↔ P 13157729 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1461970 ≠ iter k 13157729 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1269: u = 1 + 1269*4 = 5077, B = 2924434, arrivals 101/139. -/
theorem cell1_arrivals :
    iter 101 2924434 = 1 ∧ iter 139 26319905 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2924434 ↔ P 26319905 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 138, value 2. -/
theorem cell1_meet : iter 138 2924434 = iter 138 26319905 := by
  decide +kernel
/-- Cell 2 at j = 1269: u = 7 + 1269*8 = 10159, B = 5851666, arrivals 102/102. -/
theorem cell2_arrivals :
    iter 102 5851666 = 1 ∧ iter 102 52664993 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5851666 ↔ P 52664993 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 54, value 22295. -/
theorem cell2_meet : iter 54 5851666 = iter 54 52664993 := by
  decide +kernel
/-- Cell 3 at j = 1269: u = 11 + 1269*16 = 20315, B = 11701522, arrivals 84/103. -/
theorem cell3_arrivals :
    iter 84 11701522 = 1 ∧ iter 103 105313697 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11701522 ↔ P 105313697 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 11701522 ≠ iter k 105313697 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1269: u = 19 + 1269*32 = 40627, B = 23401234, arrivals 85/118. -/
theorem cell4_arrivals :
    iter 85 23401234 = 1 ∧ iter 118 210611105 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23401234 ↔ P 210611105 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 23401234 ≠ iter k 210611105 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1269: u = 3 + 1269*64 = 81219, B = 46782226, arrivals 105/105. -/
theorem cell5_arrivals :
    iter 105 46782226 = 1 ∧ iter 105 421040033 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46782226 ↔ P 421040033 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 33, value 6329873. -/
theorem cell5_meet : iter 33 46782226 = iter 33 421040033 := by
  decide +kernel
/-- Cell 6 at j = 1269: u = 99 + 1269*128 = 162531, B = 93617938, arrivals 247/106. -/
theorem cell6_arrivals :
    iter 247 93617938 = 1 ∧ iter 106 842561441 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93617938 ↔ P 842561441 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 93617938 ≠ iter k 842561441 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1269: u = 35 + 1269*256 = 324899, B = 187141906, arrivals 137/145. -/
theorem cell7_arrivals :
    iter 137 187141906 = 1 ∧ iter 145 1684277153 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 187141906 ↔ P 1684277153 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 144, value 2. -/
theorem cell7_meet : iter 144 187141906 = iter 144 1684277153 := by
  decide +kernel
/-- Cell 8 at j = 1269: u = 419 + 1269*512 = 650147, B = 374484754, arrivals 122/122. -/
theorem cell8_arrivals :
    iter 122 374484754 = 1 ∧ iter 122 3370362785 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 374484754 ↔ P 3370362785 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 23, value 23724623. -/
theorem cell8_meet : iter 23 374484754 = iter 23 3370362785 := by
  decide +kernel
/-- Cell 9 at j = 1269: u = 675 + 1269*1024 = 1300131, B = 748875538, arrivals 90/90. -/
theorem cell9_arrivals :
    iter 90 748875538 = 1 ∧ iter 90 6739879841 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 748875538 ↔ P 6739879841 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 48, value 2254250. -/
theorem cell9_meet : iter 48 748875538 = iter 48 6739879841 := by
  decide +kernel
/-- Cell 10 at j = 1269: u = 163 + 1269*2048 = 2599075, B = 1497067282, arrivals 91/178. -/
theorem cell10_arrivals :
    iter 91 1497067282 = 1 ∧ iter 178 13473605537 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1497067282 ↔ P 13473605537 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1497067282 ≠ iter k 13473605537 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1269: u = 1187 + 1269*4096 = 5199011, B = 2994630418, arrivals 260/195. -/
theorem cell11_arrivals :
    iter 260 2994630418 = 1 ∧ iter 195 26951673761 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2994630418 ↔ P 26951673761 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2994630418 ≠ iter k 26951673761 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1269: u = 7331 + 1269*8192 = 10402979, B = 5992115986, arrivals 226/126. -/
theorem cell12_arrivals :
    iter 226 5992115986 = 1 ∧ iter 126 53929043873 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5992115986 ↔ P 53929043873 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 225, value 2. -/
theorem cell12_meet : iter 225 5992115986 = iter 225 53929043873 := by
  decide +kernel
/-- Cell 13 at j = 1269: u = 3235 + 1269*16384 = 20794531, B = 11977649938, arrivals 159/151. -/
theorem cell13_arrivals :
    iter 159 11977649938 = 1 ∧ iter 151 107798849441 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11977649938 ↔ P 107798849441 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 158, value 2. -/
theorem cell13_meet : iter 158 11977649938 = iter 158 107798849441 := by
  decide +kernel
/-- Cell 14 at j = 1269: u = 11427 + 1269*32768 = 41594019, B = 23958155026, arrivals 152/217. -/
theorem cell14_arrivals :
    iter 152 23958155026 = 1 ∧ iter 217 215623395233 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23958155026 ↔ P 215623395233 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 23958155026 ≠ iter k 215623395233 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1269: u = 27811 + 1269*131072 = 166358179, B = 95822311186, arrivals 154/184. -/
theorem cell16_arrivals :
    iter 154 95822311186 = 1 ∧ iter 184 862400800673 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95822311186 ↔ P 862400800673 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 183, value 2. -/
theorem cell16_meet : iter 183 95822311186 = iter 183 862400800673 := by
  decide +kernel
/-- Cell 17 at j = 1269: u = 224419 + 1269*262144 = 332885155, B = 191741849362, arrivals 239/201. -/
theorem cell17_arrivals :
    iter 239 191741849362 = 1 ∧ iter 201 1725676644257 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 191741849362 ↔ P 1725676644257 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 238, value 2. -/
theorem cell17_meet : iter 238 191741849362 = iter 238 1725676644257 := by
  decide +kernel
/-- Cell 18 at j = 1269: u = 93347 + 1269*524288 = 665414819, B = 383278935826, arrivals 118/183. -/
theorem cell18_arrivals :
    iter 118 383278935826 = 1 ∧ iter 183 3449510422433 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 383278935826 ↔ P 3449510422433 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 383278935826 ≠ iter k 3449510422433 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1269: u = 409824419 + 1269*452984832 = 575247576227, B = 331342603906834, arrivals 253/253. -/
theorem cell28_arrivals :
    iter 253 331342603906834 = 1 ∧ iter 253 2982083435161505 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 331342603906834 ↔ P 2982083435161505 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 71, value 2340293087. -/
theorem cell28_meet : iter 71 331342603906834 = iter 71 2982083435161505 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1269: [0, 3, 4, 6, 10, 11, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1461970 ≠ iter k 13157729 ∧
    iter k 11701522 ≠ iter k 105313697 ∧
    iter k 23401234 ≠ iter k 210611105 ∧
    iter k 93617938 ≠ iter k 842561441 ∧
    iter k 1497067282 ≠ iter k 13473605537 ∧
    iter k 2994630418 ≠ iter k 26951673761 ∧
    iter k 23958155026 ≠ iter k 215623395233 ∧
    iter k 383278935826 ≠ iter k 3449510422433 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1269
