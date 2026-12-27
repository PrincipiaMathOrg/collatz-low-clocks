set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3536.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3536, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3536 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3536.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3536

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










/-- Cell 0 at j = 3536: u = 0 + 3536*2 = 7072, B = 4073554, arrivals 111/122. -/
theorem cell0_arrivals :
    iter 111 4073554 = 1 ∧ iter 122 36661985 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4073554 ↔ P 36661985 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4073554 ≠ iter k 36661985 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3536: u = 1 + 3536*4 = 14145, B = 8147602, arrivals 77/142. -/
theorem cell1_arrivals :
    iter 77 8147602 = 1 ∧ iter 142 73328417 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8147602 ↔ P 73328417 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8147602 ≠ iter k 73328417 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3536: u = 7 + 3536*8 = 28295, B = 16298002, arrivals 86/113. -/
theorem cell2_arrivals :
    iter 86 16298002 = 1 ∧ iter 113 146682017 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16298002 ↔ P 146682017 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16298002 ≠ iter k 146682017 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3536: u = 11 + 3536*16 = 56587, B = 32594194, arrivals 95/95. -/
theorem cell3_arrivals :
    iter 95 32594194 = 1 ∧ iter 95 293347745 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32594194 ↔ P 293347745 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 29, value 2613428. -/
theorem cell3_meet : iter 29 32594194 = iter 29 293347745 := by
  decide +kernel
/-- Cell 4 at j = 3536: u = 19 + 3536*32 = 113171, B = 65186578, arrivals 96/115. -/
theorem cell4_arrivals :
    iter 96 65186578 = 1 ∧ iter 115 586679201 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65186578 ↔ P 586679201 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 65186578 ≠ iter k 586679201 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3536: u = 3 + 3536*64 = 226307, B = 130352914, arrivals 81/97. -/
theorem cell5_arrivals :
    iter 81 130352914 = 1 ∧ iter 97 1173176225 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130352914 ↔ P 1173176225 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 96, value 2. -/
theorem cell5_meet : iter 96 130352914 = iter 96 1173176225 := by
  decide +kernel
/-- Cell 6 at j = 3536: u = 99 + 3536*128 = 452707, B = 260759314, arrivals 155/136. -/
theorem cell6_arrivals :
    iter 155 260759314 = 1 ∧ iter 136 2346833825 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 260759314 ↔ P 2346833825 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 260759314 ≠ iter k 2346833825 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3536: u = 35 + 3536*256 = 905251, B = 521424658, arrivals 140/140. -/
theorem cell7_arrivals :
    iter 140 521424658 = 1 ∧ iter 140 4692821921 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 521424658 ↔ P 4692821921 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 52201343. -/
theorem cell7_meet : iter 16 521424658 = iter 16 4692821921 := by
  decide +kernel
/-- Cell 8 at j = 3536: u = 419 + 3536*512 = 1810851, B = 1043050258, arrivals 149/149. -/
theorem cell8_arrivals :
    iter 149 1043050258 = 1 ∧ iter 149 9387452321 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1043050258 ↔ P 9387452321 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 78317102. -/
theorem cell8_meet : iter 18 1043050258 = iter 18 9387452321 := by
  decide +kernel
/-- Cell 9 at j = 3536: u = 675 + 3536*1024 = 3621539, B = 2086006546, arrivals 158/150. -/
theorem cell9_arrivals :
    iter 158 2086006546 = 1 ∧ iter 150 18774058913 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2086006546 ↔ P 18774058913 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 157, value 2. -/
theorem cell9_meet : iter 157 2086006546 = iter 157 18774058913 := by
  decide +kernel
/-- Cell 10 at j = 3536: u = 163 + 3536*2048 = 7241891, B = 4171329298, arrivals 132/224. -/
theorem cell10_arrivals :
    iter 132 4171329298 = 1 ∧ iter 224 37541963681 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4171329298 ↔ P 37541963681 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 223, value 2. -/
theorem cell10_meet : iter 223 4171329298 = iter 223 37541963681 := by
  decide +kernel
/-- Cell 11 at j = 3536: u = 1187 + 3536*4096 = 14484643, B = 8343154450, arrivals 152/122. -/
theorem cell11_arrivals :
    iter 152 8343154450 = 1 ∧ iter 122 75088390049 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8343154450 ↔ P 75088390049 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 151, value 2. -/
theorem cell11_meet : iter 151 8343154450 = iter 151 75088390049 := by
  decide +kernel
/-- Cell 12 at j = 3536: u = 7331 + 3536*8192 = 28974243, B = 16689164050, arrivals 153/172. -/
theorem cell12_arrivals :
    iter 153 16689164050 = 1 ∧ iter 172 150202476449 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16689164050 ↔ P 150202476449 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16689164050 ≠ iter k 150202476449 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3536: u = 3235 + 3536*16384 = 57937059, B = 33371746066, arrivals 146/208. -/
theorem cell13_arrivals :
    iter 146 33371746066 = 1 ∧ iter 208 300345714593 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33371746066 ↔ P 300345714593 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 207, value 2. -/
theorem cell13_meet : iter 207 33371746066 = iter 207 300345714593 := by
  decide +kernel
/-- Cell 14 at j = 3536: u = 11427 + 3536*32768 = 115879075, B = 66746347282, arrivals 125/125. -/
theorem cell14_arrivals :
    iter 125 66746347282 = 1 ∧ iter 125 600717125537 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66746347282 ↔ P 600717125537 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 38, value 94074140. -/
theorem cell14_meet : iter 38 66746347282 = iter 38 600717125537 := by
  decide +kernel
/-- Cell 16 at j = 3536: u = 27811 + 3536*131072 = 463498403, B = 266975080210, arrivals 149/149. -/
theorem cell16_arrivals :
    iter 149 266975080210 = 1 ∧ iter 149 2402775721889 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 266975080210 ↔ P 2402775721889 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 55, value 18835346. -/
theorem cell16_meet : iter 55 266975080210 = iter 55 2402775721889 := by
  decide +kernel
/-- Cell 17 at j = 3536: u = 224419 + 3536*262144 = 927165603, B = 534047387410, arrivals 223/204. -/
theorem cell17_arrivals :
    iter 223 534047387410 = 1 ∧ iter 204 4806426486689 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 534047387410 ↔ P 4806426486689 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 534047387410 ≠ iter k 4806426486689 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3536: u = 93347 + 3536*524288 = 1853975715, B = 1067890011922, arrivals 151/151. -/
theorem cell18_arrivals :
    iter 151 1067890011922 = 1 ∧ iter 151 9611010107297 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1067890011922 ↔ P 9611010107297 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 126, value 4790. -/
theorem cell18_meet : iter 126 1067890011922 = iter 126 9611010107297 := by
  decide +kernel
/-- Cell 28 at j = 3536: u = 409824419 + 3536*452984832 = 1602164190371, B = 922846573653778, arrivals 229/191. -/
theorem cell28_arrivals :
    iter 229 922846573653778 = 1 ∧ iter 191 8305619162884001 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 922846573653778 ↔ P 8305619162884001 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 228, value 2. -/
theorem cell28_meet : iter 228 922846573653778 = iter 228 8305619162884001 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3536: [0, 1, 2, 4, 6, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4073554 ≠ iter k 36661985 ∧
    iter k 8147602 ≠ iter k 73328417 ∧
    iter k 16298002 ≠ iter k 146682017 ∧
    iter k 65186578 ≠ iter k 586679201 ∧
    iter k 260759314 ≠ iter k 2346833825 ∧
    iter k 16689164050 ≠ iter k 150202476449 ∧
    iter k 534047387410 ≠ iter k 4806426486689 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3536
