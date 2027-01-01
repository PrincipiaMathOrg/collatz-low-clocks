set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 168.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 168, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 168 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 168.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ168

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










/-- Cell 0 at j = 168: u = 0 + 168*2 = 336, B = 193618, arrivals 67/143. -/
theorem cell0_arrivals :
    iter 67 193618 = 1 ∧ iter 143 1742561 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 193618 ↔ P 1742561 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 142, value 2. -/
theorem cell0_meet : iter 142 193618 = iter 142 1742561 := by
  decide +kernel
/-- Cell 1 at j = 168: u = 1 + 168*4 = 673, B = 387730, arrivals 68/71. -/
theorem cell1_arrivals :
    iter 68 387730 = 1 ∧ iter 71 3489569 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 387730 ↔ P 3489569 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 387730 ≠ iter k 3489569 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 168: u = 7 + 168*8 = 1351, B = 778258, arrivals 126/88. -/
theorem cell2_arrivals :
    iter 126 778258 = 1 ∧ iter 88 7004321 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 778258 ↔ P 7004321 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 125, value 2. -/
theorem cell2_meet : iter 125 778258 = iter 125 7004321 := by
  decide +kernel
/-- Cell 3 at j = 168: u = 11 + 168*16 = 2699, B = 1554706, arrivals 70/103. -/
theorem cell3_arrivals :
    iter 70 1554706 = 1 ∧ iter 103 13992353 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1554706 ↔ P 13992353 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 1554706 ≠ iter k 13992353 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 168: u = 19 + 168*32 = 5395, B = 3107602, arrivals 101/166. -/
theorem cell4_arrivals :
    iter 101 3107602 = 1 ∧ iter 166 27968417 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3107602 ↔ P 27968417 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 3107602 ≠ iter k 27968417 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 168: u = 3 + 168*64 = 10755, B = 6194962, arrivals 129/121. -/
theorem cell5_arrivals :
    iter 129 6194962 = 1 ∧ iter 121 55754657 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6194962 ↔ P 55754657 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 128, value 2. -/
theorem cell5_meet : iter 128 6194962 = iter 128 55754657 := by
  decide +kernel
/-- Cell 6 at j = 168: u = 99 + 168*128 = 21603, B = 12443410, arrivals 130/130. -/
theorem cell6_arrivals :
    iter 130 12443410 = 1 ∧ iter 130 111990689 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12443410 ↔ P 111990689 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 28, value 221717. -/
theorem cell6_meet : iter 28 12443410 = iter 28 111990689 := by
  decide +kernel
/-- Cell 7 at j = 168: u = 35 + 168*256 = 43043, B = 24792850, arrivals 139/139. -/
theorem cell7_arrivals :
    iter 139 24792850 = 1 ∧ iter 139 223135649 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24792850 ↔ P 223135649 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 2482085. -/
theorem cell7_meet : iter 16 24792850 = iter 16 223135649 := by
  decide +kernel
/-- Cell 8 at j = 168: u = 419 + 168*512 = 86435, B = 49786642, arrivals 124/124. -/
theorem cell8_arrivals :
    iter 124 49786642 = 1 ∧ iter 124 448079777 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49786642 ↔ P 448079777 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 3738215. -/
theorem cell8_meet : iter 18 49786642 = iter 18 448079777 := by
  decide +kernel
/-- Cell 9 at j = 168: u = 675 + 168*1024 = 172707, B = 99479314, arrivals 87/76. -/
theorem cell9_arrivals :
    iter 87 99479314 = 1 ∧ iter 76 895313825 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99479314 ↔ P 895313825 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 99479314 ≠ iter k 895313825 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 168: u = 163 + 168*2048 = 344227, B = 198274834, arrivals 77/191. -/
theorem cell10_arrivals :
    iter 77 198274834 = 1 ∧ iter 191 1784473505 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 198274834 ↔ P 1784473505 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 190, value 2. -/
theorem cell10_meet : iter 190 198274834 = iter 190 1784473505 := by
  decide +kernel
/-- Cell 11 at j = 168: u = 1187 + 168*4096 = 689315, B = 397045522, arrivals 116/116. -/
theorem cell11_arrivals :
    iter 116 397045522 = 1 ∧ iter 116 3573409697 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 397045522 ↔ P 3573409697 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 32, value 11938286. -/
theorem cell11_meet : iter 32 397045522 = iter 32 3573409697 := by
  decide +kernel
/-- Cell 12 at j = 168: u = 7331 + 168*8192 = 1383587, B = 796946194, arrivals 63/136. -/
theorem cell12_arrivals :
    iter 63 796946194 = 1 ∧ iter 136 7172515745 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 796946194 ↔ P 7172515745 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 796946194 ≠ iter k 7172515745 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 168: u = 3235 + 168*16384 = 2755747, B = 1587310354, arrivals 175/118. -/
theorem cell13_arrivals :
    iter 175 1587310354 = 1 ∧ iter 118 14285793185 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1587310354 ↔ P 14285793185 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 1587310354 ≠ iter k 14285793185 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 168: u = 11427 + 168*32768 = 5516451, B = 3177475858, arrivals 157/119. -/
theorem cell14_arrivals :
    iter 157 3177475858 = 1 ∧ iter 119 28597282721 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3177475858 ↔ P 28597282721 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 156, value 2. -/
theorem cell14_meet : iter 156 3177475858 = iter 156 28597282721 := by
  decide +kernel
/-- Cell 16 at j = 168: u = 27811 + 168*131072 = 22047907, B = 12699594514, arrivals 121/224. -/
theorem cell16_arrivals :
    iter 121 12699594514 = 1 ∧ iter 224 114296350625 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12699594514 ↔ P 114296350625 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 12699594514 ≠ iter k 114296350625 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 168: u = 224419 + 168*262144 = 44264611, B = 25496416018, arrivals 179/198. -/
theorem cell17_arrivals :
    iter 179 25496416018 = 1 ∧ iter 198 229467744161 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25496416018 ↔ P 229467744161 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 25496416018 ≠ iter k 229467744161 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 168: u = 93347 + 168*524288 = 88173731, B = 50788069138, arrivals 88/123. -/
theorem cell18_arrivals :
    iter 88 50788069138 = 1 ∧ iter 123 457092622241 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50788069138 ↔ P 457092622241 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 50788069138 ≠ iter k 457092622241 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 168: u = 409824419 + 168*452984832 = 76511276195, B = 44070495088402, arrivals 174/174. -/
theorem cell28_arrivals :
    iter 174 44070495088402 = 1 ∧ iter 174 396634455795617 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44070495088402 ↔ P 396634455795617 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 58, value 129550637. -/
theorem cell28_meet : iter 58 44070495088402 = iter 58 396634455795617 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 168: [1, 3, 4, 9, 12, 13, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 387730 ≠ iter k 3489569 ∧
    iter k 1554706 ≠ iter k 13992353 ∧
    iter k 3107602 ≠ iter k 27968417 ∧
    iter k 99479314 ≠ iter k 895313825 ∧
    iter k 796946194 ≠ iter k 7172515745 ∧
    iter k 1587310354 ≠ iter k 14285793185 ∧
    iter k 12699594514 ≠ iter k 114296350625 ∧
    iter k 25496416018 ≠ iter k 229467744161 ∧
    iter k 50788069138 ≠ iter k 457092622241 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ168
