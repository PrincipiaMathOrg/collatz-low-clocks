set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 323.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 323, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 323 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 323.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ323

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










/-- Cell 0 at j = 323: u = 0 + 323*2 = 646, B = 372178, arrivals 106/79. -/
theorem cell0_arrivals :
    iter 106 372178 = 1 ∧ iter 79 3349601 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 372178 ↔ P 3349601 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 372178 ≠ iter k 3349601 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 323: u = 1 + 323*4 = 1293, B = 744850, arrivals 61/118. -/
theorem cell1_arrivals :
    iter 61 744850 = 1 ∧ iter 118 6703649 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 744850 ↔ P 6703649 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 744850 ≠ iter k 6703649 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 323: u = 7 + 323*8 = 2591, B = 1492498, arrivals 108/165. -/
theorem cell2_arrivals :
    iter 108 1492498 = 1 ∧ iter 165 13432481 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1492498 ↔ P 13432481 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1492498 ≠ iter k 13432481 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 323: u = 11 + 323*16 = 5179, B = 2983186, arrivals 231/82. -/
theorem cell3_arrivals :
    iter 231 2983186 = 1 ∧ iter 82 26848673 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2983186 ↔ P 26848673 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 2983186 ≠ iter k 26848673 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 323: u = 19 + 323*32 = 10355, B = 5964562, arrivals 148/83. -/
theorem cell4_arrivals :
    iter 148 5964562 = 1 ∧ iter 83 53681057 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5964562 ↔ P 53681057 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 5964562 ≠ iter k 53681057 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 323: u = 3 + 323*64 = 20675, B = 11908882, arrivals 111/187. -/
theorem cell5_arrivals :
    iter 111 11908882 = 1 ∧ iter 187 107179937 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11908882 ↔ P 107179937 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 186, value 2. -/
theorem cell5_meet : iter 186 11908882 = iter 186 107179937 := by
  decide +kernel
/-- Cell 6 at j = 323: u = 99 + 323*128 = 41443, B = 23871250, arrivals 188/180. -/
theorem cell6_arrivals :
    iter 188 23871250 = 1 ∧ iter 180 214841249 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23871250 ↔ P 214841249 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 187, value 2. -/
theorem cell6_meet : iter 187 23871250 = iter 187 214841249 := by
  decide +kernel
/-- Cell 7 at j = 323: u = 35 + 323*256 = 82723, B = 47648530, arrivals 170/86. -/
theorem cell7_arrivals :
    iter 170 47648530 = 1 ∧ iter 86 428836769 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47648530 ↔ P 428836769 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 169, value 2. -/
theorem cell7_meet : iter 169 47648530 = iter 169 428836769 := by
  decide +kernel
/-- Cell 8 at j = 323: u = 419 + 323*512 = 165795, B = 95498002, arrivals 87/171. -/
theorem cell8_arrivals :
    iter 87 95498002 = 1 ∧ iter 171 859482017 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95498002 ↔ P 859482017 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 170, value 2. -/
theorem cell8_meet : iter 170 95498002 = iter 170 859482017 := by
  decide +kernel
/-- Cell 9 at j = 323: u = 675 + 323*1024 = 331427, B = 190902034, arrivals 115/88. -/
theorem cell9_arrivals :
    iter 115 190902034 = 1 ∧ iter 88 1718118305 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 190902034 ↔ P 1718118305 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 190902034 ≠ iter k 1718118305 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 323: u = 163 + 323*2048 = 661667, B = 381120274, arrivals 173/119. -/
theorem cell10_arrivals :
    iter 173 381120274 = 1 ∧ iter 119 3430082465 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 381120274 ↔ P 3430082465 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 172, value 2. -/
theorem cell10_meet : iter 172 381120274 = iter 172 3430082465 := by
  decide +kernel
/-- Cell 11 at j = 323: u = 1187 + 323*4096 = 1324195, B = 762736402, arrivals 90/104. -/
theorem cell11_arrivals :
    iter 90 762736402 = 1 ∧ iter 104 6864627617 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 762736402 ↔ P 6864627617 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 103, value 2. -/
theorem cell11_meet : iter 103 762736402 = iter 103 6864627617 := by
  decide +kernel
/-- Cell 12 at j = 323: u = 7331 + 323*8192 = 2653347, B = 1528327954, arrivals 175/148. -/
theorem cell12_arrivals :
    iter 175 1528327954 = 1 ∧ iter 148 13754951585 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1528327954 ↔ P 13754951585 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1528327954 ≠ iter k 13754951585 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 323: u = 3235 + 323*16384 = 5295267, B = 3050073874, arrivals 203/122. -/
theorem cell13_arrivals :
    iter 203 3050073874 = 1 ∧ iter 122 27450664865 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3050073874 ↔ P 27450664865 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 3050073874 ≠ iter k 27450664865 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 323: u = 11427 + 323*32768 = 10595491, B = 6103002898, arrivals 96/169. -/
theorem cell14_arrivals :
    iter 96 6103002898 = 1 ∧ iter 169 54927026081 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6103002898 ↔ P 54927026081 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 6103002898 ≠ iter k 54927026081 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 323: u = 27811 + 323*131072 = 42364067, B = 24401702674, arrivals 95/95. -/
theorem cell16_arrivals :
    iter 95 24401702674 = 1 ∧ iter 95 219615324065 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24401702674 ↔ P 219615324065 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 67, value 1262. -/
theorem cell16_meet : iter 67 24401702674 = iter 67 219615324065 := by
  decide +kernel
/-- Cell 17 at j = 323: u = 224419 + 323*262144 = 84896931, B = 48900632338, arrivals 199/142. -/
theorem cell17_arrivals :
    iter 199 48900632338 = 1 ∧ iter 142 440105691041 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48900632338 ↔ P 440105691041 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 48900632338 ≠ iter k 440105691041 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 323: u = 93347 + 323*524288 = 169438371, B = 97596501778, arrivals 97/181. -/
theorem cell18_arrivals :
    iter 97 97596501778 = 1 ∧ iter 181 878368516001 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97596501778 ↔ P 878368516001 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 180, value 2. -/
theorem cell18_meet : iter 180 97596501778 = iter 180 878368516001 := by
  decide +kernel
/-- Cell 28 at j = 323: u = 409824419 + 323*452984832 = 146723925155, B = 84512980889362, arrivals 167/308. -/
theorem cell28_arrivals :
    iter 167 84512980889362 = 1 ∧ iter 308 760616828004257 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84512980889362 ↔ P 760616828004257 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 84512980889362 ≠ iter k 760616828004257 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 323: [0, 1, 2, 3, 4, 9, 12, 13, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 372178 ≠ iter k 3349601 ∧
    iter k 744850 ≠ iter k 6703649 ∧
    iter k 1492498 ≠ iter k 13432481 ∧
    iter k 2983186 ≠ iter k 26848673 ∧
    iter k 5964562 ≠ iter k 53681057 ∧
    iter k 190902034 ≠ iter k 1718118305 ∧
    iter k 1528327954 ≠ iter k 13754951585 ∧
    iter k 3050073874 ≠ iter k 27450664865 ∧
    iter k 6103002898 ≠ iter k 54927026081 ∧
    iter k 48900632338 ≠ iter k 440105691041 ∧
    iter k 84512980889362 ≠ iter k 760616828004257 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ323
