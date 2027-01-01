set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3728.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3728, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3728 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3728.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3728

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










/-- Cell 0 at j = 3728: u = 0 + 3728*2 = 7456, B = 4294738, arrivals 103/103. -/
theorem cell0_arrivals :
    iter 103 4294738 = 1 ∧ iter 103 38652641 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4294738 ↔ P 38652641 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 75, value 12440. -/
theorem cell0_meet : iter 75 4294738 = iter 75 38652641 := by
  decide +kernel
/-- Cell 1 at j = 3728: u = 1 + 3728*4 = 14913, B = 8589970, arrivals 166/139. -/
theorem cell1_arrivals :
    iter 166 8589970 = 1 ∧ iter 139 77309729 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8589970 ↔ P 77309729 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8589970 ≠ iter k 77309729 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3728: u = 7 + 3728*8 = 29831, B = 17182738, arrivals 86/102. -/
theorem cell2_arrivals :
    iter 86 17182738 = 1 ∧ iter 102 154644641 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17182738 ↔ P 154644641 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 101, value 2. -/
theorem cell2_meet : iter 101 17182738 = iter 101 154644641 := by
  decide +kernel
/-- Cell 3 at j = 3728: u = 11 + 3728*16 = 59659, B = 34363666, arrivals 106/106. -/
theorem cell3_arrivals :
    iter 106 34363666 = 1 ∧ iter 106 309272993 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34363666 ↔ P 309272993 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 28, value 5510612. -/
theorem cell3_meet : iter 28 34363666 = iter 28 309272993 := by
  decide +kernel
/-- Cell 4 at j = 3728: u = 19 + 3728*32 = 119315, B = 68725522, arrivals 96/169. -/
theorem cell4_arrivals :
    iter 96 68725522 = 1 ∧ iter 169 618529697 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68725522 ↔ P 618529697 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 68725522 ≠ iter k 618529697 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3728: u = 3 + 3728*64 = 238595, B = 137430802, arrivals 143/108. -/
theorem cell5_arrivals :
    iter 143 137430802 = 1 ∧ iter 108 1236877217 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137430802 ↔ P 1236877217 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 137430802 ≠ iter k 1236877217 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3728: u = 99 + 3728*128 = 477283, B = 274915090, arrivals 171/163. -/
theorem cell6_arrivals :
    iter 171 274915090 = 1 ∧ iter 163 2474235809 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 274915090 ↔ P 2474235809 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 170, value 2. -/
theorem cell6_meet : iter 170 274915090 = iter 170 2474235809 := by
  decide +kernel
/-- Cell 7 at j = 3728: u = 35 + 3728*256 = 954403, B = 549736210, arrivals 110/110. -/
theorem cell7_arrivals :
    iter 110 549736210 = 1 ∧ iter 110 4947625889 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 549736210 ↔ P 4947625889 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 55035695. -/
theorem cell7_meet : iter 16 549736210 = iter 16 4947625889 := by
  decide +kernel
/-- Cell 8 at j = 3728: u = 419 + 3728*512 = 1909155, B = 1099673362, arrivals 76/76. -/
theorem cell8_arrivals :
    iter 76 1099673362 = 1 ∧ iter 76 9897060257 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1099673362 ↔ P 9897060257 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 82568630. -/
theorem cell8_meet : iter 18 1099673362 = iter 18 9897060257 := by
  decide +kernel
/-- Cell 9 at j = 3728: u = 675 + 3728*1024 = 3818147, B = 2199252754, arrivals 112/166. -/
theorem cell9_arrivals :
    iter 112 2199252754 = 1 ∧ iter 166 19793274785 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2199252754 ↔ P 19793274785 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 165, value 2. -/
theorem cell9_meet : iter 165 2199252754 = iter 165 19793274785 := by
  decide +kernel
/-- Cell 10 at j = 3728: u = 163 + 3728*2048 = 7635107, B = 4397821714, arrivals 289/148. -/
theorem cell10_arrivals :
    iter 289 4397821714 = 1 ∧ iter 148 39580395425 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4397821714 ↔ P 39580395425 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4397821714 ≠ iter k 39580395425 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3728: u = 1187 + 3728*4096 = 15271075, B = 8796139282, arrivals 176/176. -/
theorem cell11_arrivals :
    iter 176 8796139282 = 1 ∧ iter 176 79165253537 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8796139282 ↔ P 79165253537 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 101, value 5447270. -/
theorem cell11_meet : iter 101 8796139282 = iter 101 79165253537 := by
  decide +kernel
/-- Cell 12 at j = 3728: u = 7331 + 3728*8192 = 30547107, B = 17595133714, arrivals 96/215. -/
theorem cell12_arrivals :
    iter 96 17595133714 = 1 ∧ iter 215 158356203425 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17595133714 ↔ P 158356203425 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17595133714 ≠ iter k 158356203425 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3728: u = 3235 + 3728*16384 = 61082787, B = 35183685394, arrivals 151/151. -/
theorem cell13_arrivals :
    iter 151 35183685394 = 1 ∧ iter 151 316653168545 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35183685394 ↔ P 316653168545 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 44, value 188282684. -/
theorem cell13_meet : iter 44 35183685394 = iter 44 316653168545 := by
  decide +kernel
/-- Cell 14 at j = 3728: u = 11427 + 3728*32768 = 122170531, B = 70370225938, arrivals 152/152. -/
theorem cell14_arrivals :
    iter 152 70370225938 = 1 ∧ iter 152 633332033441 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70370225938 ↔ P 633332033441 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 40, value 24795434. -/
theorem cell14_meet : iter 40 70370225938 = iter 40 633332033441 := by
  decide +kernel
/-- Cell 16 at j = 3728: u = 27811 + 3728*131072 = 488664227, B = 281470594834, arrivals 119/181. -/
theorem cell16_arrivals :
    iter 119 281470594834 = 1 ∧ iter 181 2533235353505 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 281470594834 ↔ P 2533235353505 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 180, value 2. -/
theorem cell16_meet : iter 180 281470594834 = iter 180 2533235353505 := by
  decide +kernel
/-- Cell 17 at j = 3728: u = 224419 + 3728*262144 = 977497251, B = 563038416658, arrivals 155/258. -/
theorem cell17_arrivals :
    iter 155 563038416658 = 1 ∧ iter 258 5067345749921 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 563038416658 ↔ P 5067345749921 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 563038416658 ≠ iter k 5067345749921 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3728: u = 93347 + 3728*524288 = 1954639011, B = 1125872070418, arrivals 156/194. -/
theorem cell18_arrivals :
    iter 156 1125872070418 = 1 ∧ iter 194 10132848633761 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1125872070418 ↔ P 10132848633761 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 193, value 2. -/
theorem cell18_meet : iter 193 1125872070418 = iter 193 10132848633761 := by
  decide +kernel
/-- Cell 28 at j = 3728: u = 409824419 + 3728*452984832 = 1689137278115, B = 972943072194322, arrivals 264/226. -/
theorem cell28_arrivals :
    iter 264 972943072194322 = 1 ∧ iter 226 8756487649748897 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 972943072194322 ↔ P 8756487649748897 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 263, value 2. -/
theorem cell28_meet : iter 263 972943072194322 = iter 263 8756487649748897 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3728: [1, 4, 5, 10, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8589970 ≠ iter k 77309729 ∧
    iter k 68725522 ≠ iter k 618529697 ∧
    iter k 137430802 ≠ iter k 1236877217 ∧
    iter k 4397821714 ≠ iter k 39580395425 ∧
    iter k 17595133714 ≠ iter k 158356203425 ∧
    iter k 563038416658 ≠ iter k 5067345749921 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell10_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3728
