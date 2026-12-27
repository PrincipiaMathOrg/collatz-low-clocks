set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 408.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 408, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 408 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 408.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ408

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










/-- Cell 0 at j = 408: u = 0 + 408*2 = 816, B = 470098, arrivals 119/111. -/
theorem cell0_arrivals :
    iter 119 470098 = 1 ∧ iter 111 4230881 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 470098 ↔ P 4230881 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 118, value 2. -/
theorem cell0_meet : iter 118 470098 = iter 118 4230881 := by
  decide +kernel
/-- Cell 1 at j = 408: u = 1 + 408*4 = 1633, B = 940690, arrivals 158/120. -/
theorem cell1_arrivals :
    iter 158 940690 = 1 ∧ iter 120 8466209 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 940690 ↔ P 8466209 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 157, value 2. -/
theorem cell1_meet : iter 157 940690 = iter 157 8466209 := by
  decide +kernel
/-- Cell 2 at j = 408: u = 7 + 408*8 = 3271, B = 1884178, arrivals 102/121. -/
theorem cell2_arrivals :
    iter 102 1884178 = 1 ∧ iter 121 16957601 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1884178 ↔ P 16957601 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1884178 ≠ iter k 16957601 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 408: u = 11 + 408*16 = 6539, B = 3766546, arrivals 103/103. -/
theorem cell3_arrivals :
    iter 103 3766546 = 1 ∧ iter 103 33898913 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3766546 ↔ P 33898913 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 39, value 645005. -/
theorem cell3_meet : iter 39 3766546 = iter 39 33898913 := by
  decide +kernel
/-- Cell 4 at j = 408: u = 19 + 408*32 = 13075, B = 7531282, arrivals 134/134. -/
theorem cell4_arrivals :
    iter 134 7531282 = 1 ∧ iter 134 67781537 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7531282 ↔ P 67781537 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 27, value 89462. -/
theorem cell4_meet : iter 27 7531282 = iter 27 67781537 := by
  decide +kernel
/-- Cell 5 at j = 408: u = 3 + 408*64 = 26115, B = 15042322, arrivals 97/78. -/
theorem cell5_arrivals :
    iter 97 15042322 = 1 ∧ iter 78 135380897 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15042322 ↔ P 135380897 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 15042322 ≠ iter k 135380897 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 408: u = 99 + 408*128 = 52323, B = 30138130, arrivals 109/125. -/
theorem cell6_arrivals :
    iter 109 30138130 = 1 ∧ iter 125 271243169 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30138130 ↔ P 271243169 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 124, value 2. -/
theorem cell6_meet : iter 124 30138130 = iter 124 271243169 := by
  decide +kernel
/-- Cell 7 at j = 408: u = 35 + 408*256 = 104483, B = 60182290, arrivals 110/110. -/
theorem cell7_arrivals :
    iter 110 60182290 = 1 ∧ iter 110 541640609 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60182290 ↔ P 541640609 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 6025025. -/
theorem cell7_meet : iter 16 60182290 = iter 16 541640609 := by
  decide +kernel
/-- Cell 8 at j = 408: u = 419 + 408*512 = 209315, B = 120565522, arrivals 81/81. -/
theorem cell8_arrivals :
    iter 81 120565522 = 1 ∧ iter 81 1085089697 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120565522 ↔ P 1085089697 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 9052625. -/
theorem cell8_meet : iter 18 120565522 = iter 18 1085089697 := by
  decide +kernel
/-- Cell 9 at j = 408: u = 675 + 408*1024 = 418467, B = 241037074, arrivals 112/66. -/
theorem cell9_arrivals :
    iter 112 241037074 = 1 ∧ iter 66 2169333665 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 241037074 ↔ P 2169333665 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 111, value 2. -/
theorem cell9_meet : iter 111 241037074 = iter 111 2169333665 := by
  decide +kernel
/-- Cell 10 at j = 408: u = 163 + 408*2048 = 835747, B = 481390354, arrivals 129/167. -/
theorem cell10_arrivals :
    iter 129 481390354 = 1 ∧ iter 167 4332513185 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 481390354 ↔ P 4332513185 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 166, value 2. -/
theorem cell10_meet : iter 166 481390354 = iter 166 4332513185 := by
  decide +kernel
/-- Cell 11 at j = 408: u = 1187 + 408*4096 = 1672355, B = 963276562, arrivals 130/130. -/
theorem cell11_arrivals :
    iter 130 963276562 = 1 ∧ iter 130 8669489057 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 963276562 ↔ P 8669489057 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 37, value 905114. -/
theorem cell11_meet : iter 37 963276562 = iter 37 8669489057 := by
  decide +kernel
/-- Cell 12 at j = 408: u = 7331 + 408*8192 = 3349667, B = 1929408274, arrivals 112/115. -/
theorem cell12_arrivals :
    iter 112 1929408274 = 1 ∧ iter 115 17364674465 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1929408274 ↔ P 17364674465 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1929408274 ≠ iter k 17364674465 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 408: u = 3235 + 408*16384 = 6687907, B = 3852234514, arrivals 132/132. -/
theorem cell13_arrivals :
    iter 132 3852234514 = 1 ∧ iter 132 34670110625 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3852234514 ↔ P 34670110625 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 108, value 692. -/
theorem cell13_meet : iter 108 3852234514 = iter 108 34670110625 := by
  decide +kernel
/-- Cell 14 at j = 408: u = 11427 + 408*32768 = 13380771, B = 7707324178, arrivals 133/117. -/
theorem cell14_arrivals :
    iter 133 7707324178 = 1 ∧ iter 117 69365917601 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7707324178 ↔ P 69365917601 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 132, value 2. -/
theorem cell14_meet : iter 132 7707324178 = iter 132 69365917601 := by
  decide +kernel
/-- Cell 16 at j = 408: u = 27811 + 408*131072 = 53505187, B = 30818987794, arrivals 211/192. -/
theorem cell16_arrivals :
    iter 211 30818987794 = 1 ∧ iter 192 277370890145 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30818987794 ↔ P 277370890145 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 30818987794 ≠ iter k 277370890145 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 408: u = 224419 + 408*262144 = 107179171, B = 61735202578, arrivals 323/174. -/
theorem cell17_arrivals :
    iter 323 61735202578 = 1 ∧ iter 174 555616823201 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61735202578 ↔ P 555616823201 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 61735202578 ≠ iter k 555616823201 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 408: u = 93347 + 408*524288 = 214002851, B = 123265642258, arrivals 91/175. -/
theorem cell18_arrivals :
    iter 91 123265642258 = 1 ∧ iter 175 1109390780321 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123265642258 ↔ P 1109390780321 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 174, value 2. -/
theorem cell18_meet : iter 174 123265642258 = iter 174 1109390780321 := by
  decide +kernel
/-- Cell 28 at j = 408: u = 409824419 + 408*452984832 = 185227635875, B = 106691118264082, arrivals 191/256. -/
theorem cell28_arrivals :
    iter 191 106691118264082 = 1 ∧ iter 256 960220064376737 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106691118264082 ↔ P 960220064376737 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 106691118264082 ≠ iter k 960220064376737 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 408: [2, 5, 12, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1884178 ≠ iter k 16957601 ∧
    iter k 15042322 ≠ iter k 135380897 ∧
    iter k 1929408274 ≠ iter k 17364674465 ∧
    iter k 30818987794 ≠ iter k 277370890145 ∧
    iter k 61735202578 ≠ iter k 555616823201 ∧
    iter k 106691118264082 ≠ iter k 960220064376737 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ408
