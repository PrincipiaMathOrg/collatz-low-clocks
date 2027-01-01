set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3644.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3644, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3644 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3644.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3644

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










/-- Cell 0 at j = 3644: u = 0 + 3644*2 = 7288, B = 4197970, arrivals 103/233. -/
theorem cell0_arrivals :
    iter 103 4197970 = 1 ∧ iter 233 37781729 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4197970 ↔ P 37781729 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 232, value 2. -/
theorem cell0_meet : iter 232 4197970 = iter 232 37781729 := by
  decide +kernel
/-- Cell 1 at j = 3644: u = 1 + 3644*4 = 14577, B = 8396434, arrivals 177/196. -/
theorem cell1_arrivals :
    iter 177 8396434 = 1 ∧ iter 196 75567905 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8396434 ↔ P 75567905 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8396434 ≠ iter k 75567905 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3644: u = 7 + 3644*8 = 29159, B = 16795666, arrivals 121/121. -/
theorem cell2_arrivals :
    iter 121 16795666 = 1 ∧ iter 121 151160993 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16795666 ↔ P 151160993 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 36, value 852203. -/
theorem cell2_meet : iter 36 16795666 = iter 36 151160993 := by
  decide +kernel
/-- Cell 3 at j = 3644: u = 11 + 3644*16 = 58315, B = 33589522, arrivals 152/152. -/
theorem cell3_arrivals :
    iter 152 33589522 = 1 ∧ iter 152 302305697 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33589522 ↔ P 302305697 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 44, value 19973. -/
theorem cell3_meet : iter 44 33589522 = iter 44 302305697 := by
  decide +kernel
/-- Cell 4 at j = 3644: u = 19 + 3644*32 = 116627, B = 67177234, arrivals 153/96. -/
theorem cell4_arrivals :
    iter 153 67177234 = 1 ∧ iter 96 604595105 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67177234 ↔ P 604595105 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 67177234 ≠ iter k 604595105 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3644: u = 3 + 3644*64 = 233219, B = 134334226, arrivals 154/181. -/
theorem cell5_arrivals :
    iter 154 134334226 = 1 ∧ iter 181 1209008033 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134334226 ↔ P 1209008033 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 134334226 ≠ iter k 1209008033 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3644: u = 99 + 3644*128 = 466531, B = 268721938, arrivals 182/155. -/
theorem cell6_arrivals :
    iter 182 268721938 = 1 ∧ iter 155 2418497441 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 268721938 ↔ P 2418497441 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 268721938 ≠ iter k 2418497441 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3644: u = 35 + 3644*256 = 932899, B = 537349906, arrivals 183/183. -/
theorem cell7_arrivals :
    iter 183 537349906 = 1 ∧ iter 183 4836149153 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 537349906 ↔ P 4836149153 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 53795666. -/
theorem cell7_meet : iter 16 537349906 = iter 16 4836149153 := by
  decide +kernel
/-- Cell 8 at j = 3644: u = 419 + 3644*512 = 1866147, B = 1074900754, arrivals 184/184. -/
theorem cell8_arrivals :
    iter 184 1074900754 = 1 ∧ iter 184 9674106785 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1074900754 ↔ P 9674106785 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 48, value 359516. -/
theorem cell8_meet : iter 48 1074900754 = iter 48 9674106785 := by
  decide +kernel
/-- Cell 9 at j = 3644: u = 675 + 3644*1024 = 3732131, B = 2149707538, arrivals 112/131. -/
theorem cell9_arrivals :
    iter 112 2149707538 = 1 ∧ iter 131 19347367841 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2149707538 ↔ P 19347367841 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2149707538 ≠ iter k 19347367841 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3644: u = 163 + 3644*2048 = 7463075, B = 4298731282, arrivals 113/167. -/
theorem cell10_arrivals :
    iter 113 4298731282 = 1 ∧ iter 167 38688581537 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4298731282 ↔ P 38688581537 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 166, value 2. -/
theorem cell10_meet : iter 166 4298731282 = iter 166 38688581537 := by
  decide +kernel
/-- Cell 11 at j = 3644: u = 1187 + 3644*4096 = 14927011, B = 8597958418, arrivals 214/214. -/
theorem cell11_arrivals :
    iter 214 8597958418 = 1 ∧ iter 214 77381625761 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8597958418 ↔ P 77381625761 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 26, value 68087990. -/
theorem cell11_meet : iter 26 8597958418 = iter 26 77381625761 := by
  decide +kernel
/-- Cell 12 at j = 3644: u = 7331 + 3644*8192 = 29858979, B = 17198771986, arrivals 115/123. -/
theorem cell12_arrivals :
    iter 115 17198771986 = 1 ∧ iter 123 154788947873 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17198771986 ↔ P 154788947873 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 122, value 2. -/
theorem cell12_meet : iter 122 17198771986 = iter 122 154788947873 := by
  decide +kernel
/-- Cell 13 at j = 3644: u = 3235 + 3644*16384 = 59706531, B = 34390961938, arrivals 265/254. -/
theorem cell13_arrivals :
    iter 265 34390961938 = 1 ∧ iter 254 309518657441 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34390961938 ↔ P 309518657441 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 34390961938 ≠ iter k 309518657441 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3644: u = 11427 + 3644*32768 = 119418019, B = 68784779026, arrivals 136/136. -/
theorem cell14_arrivals :
    iter 136 68784779026 = 1 ∧ iter 136 619063011233 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68784779026 ↔ P 619063011233 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 32, value 689402036. -/
theorem cell14_meet : iter 32 68784779026 = iter 32 619063011233 := by
  decide +kernel
/-- Cell 16 at j = 3644: u = 27811 + 3644*131072 = 477654179, B = 275128807186, arrivals 173/192. -/
theorem cell16_arrivals :
    iter 173 275128807186 = 1 ∧ iter 192 2476159264673 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 275128807186 ↔ P 2476159264673 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 275128807186 ≠ iter k 2476159264673 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3644: u = 224419 + 3644*262144 = 955477155, B = 550354841362, arrivals 193/128. -/
theorem cell17_arrivals :
    iter 193 550354841362 = 1 ∧ iter 128 4953193572257 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 550354841362 ↔ P 4953193572257 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 550354841362 ≠ iter k 4953193572257 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3644: u = 93347 + 3644*524288 = 1910598819, B = 1100504919826, arrivals 251/251. -/
theorem cell18_arrivals :
    iter 251 1100504919826 = 1 ∧ iter 251 9904544278433 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1100504919826 ↔ P 9904544278433 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 53, value 103522223. -/
theorem cell18_meet : iter 53 1100504919826 = iter 53 9904544278433 := by
  decide +kernel
/-- Cell 28 at j = 3644: u = 409824419 + 3644*452984832 = 1651086552227, B = 951025854082834, arrivals 180/310. -/
theorem cell28_arrivals :
    iter 180 951025854082834 = 1 ∧ iter 310 8559232686745505 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 951025854082834 ↔ P 8559232686745505 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 309, value 2. -/
theorem cell28_meet : iter 309 951025854082834 = iter 309 8559232686745505 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3644: [1, 4, 5, 6, 9, 13, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8396434 ≠ iter k 75567905 ∧
    iter k 67177234 ≠ iter k 604595105 ∧
    iter k 134334226 ≠ iter k 1209008033 ∧
    iter k 268721938 ≠ iter k 2418497441 ∧
    iter k 2149707538 ≠ iter k 19347367841 ∧
    iter k 34390961938 ≠ iter k 309518657441 ∧
    iter k 275128807186 ≠ iter k 2476159264673 ∧
    iter k 550354841362 ≠ iter k 4953193572257 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3644
