set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1524.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1524, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1524 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1524.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1524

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










/-- Cell 0 at j = 1524: u = 0 + 1524*2 = 3048, B = 1755730, arrivals 132/189. -/
theorem cell0_arrivals :
    iter 132 1755730 = 1 ∧ iter 189 15801569 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1755730 ↔ P 15801569 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1755730 ≠ iter k 15801569 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1524: u = 1 + 1524*4 = 6097, B = 3511954, arrivals 152/87. -/
theorem cell1_arrivals :
    iter 152 3511954 = 1 ∧ iter 87 31607585 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3511954 ↔ P 31607585 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3511954 ≠ iter k 31607585 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1524: u = 7 + 1524*8 = 12199, B = 7026706, arrivals 126/126. -/
theorem cell2_arrivals :
    iter 126 7026706 = 1 ∧ iter 126 63240353 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7026706 ↔ P 63240353 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 60, value 47. -/
theorem cell2_meet : iter 60 7026706 = iter 60 63240353 := by
  decide +kernel
/-- Cell 3 at j = 1524: u = 11 + 1524*16 = 24395, B = 14051602, arrivals 92/92. -/
theorem cell3_arrivals :
    iter 92 14051602 = 1 ∧ iter 92 126464417 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14051602 ↔ P 126464417 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 39, value 7218821. -/
theorem cell3_meet : iter 39 14051602 = iter 39 126464417 := by
  decide +kernel
/-- Cell 4 at j = 1524: u = 19 + 1524*32 = 48787, B = 28101394, arrivals 90/104. -/
theorem cell4_arrivals :
    iter 90 28101394 = 1 ∧ iter 104 252912545 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28101394 ↔ P 252912545 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 103, value 2. -/
theorem cell4_meet : iter 103 28101394 = iter 103 252912545 := by
  decide +kernel
/-- Cell 5 at j = 1524: u = 3 + 1524*64 = 97539, B = 56182546, arrivals 105/137. -/
theorem cell5_arrivals :
    iter 105 56182546 = 1 ∧ iter 137 505642913 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56182546 ↔ P 505642913 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 136, value 2. -/
theorem cell5_meet : iter 136 56182546 = iter 136 505642913 := by
  decide +kernel
/-- Cell 6 at j = 1524: u = 99 + 1524*128 = 195171, B = 112418578, arrivals 130/160. -/
theorem cell6_arrivals :
    iter 130 112418578 = 1 ∧ iter 160 1011767201 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112418578 ↔ P 1011767201 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 159, value 2. -/
theorem cell6_meet : iter 159 112418578 = iter 159 1011767201 := by
  decide +kernel
/-- Cell 7 at j = 1524: u = 35 + 1524*256 = 390179, B = 224743186, arrivals 104/104. -/
theorem cell7_arrivals :
    iter 104 224743186 = 1 ∧ iter 104 2022688673 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 224743186 ↔ P 2022688673 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 22499696. -/
theorem cell7_meet : iter 16 224743186 = iter 16 2022688673 := by
  decide +kernel
/-- Cell 8 at j = 1524: u = 419 + 1524*512 = 780707, B = 449687314, arrivals 197/140. -/
theorem cell8_arrivals :
    iter 197 449687314 = 1 ∧ iter 140 4047185825 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 449687314 ↔ P 4047185825 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 449687314 ≠ iter k 4047185825 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1524: u = 675 + 1524*1024 = 1561251, B = 899280658, arrivals 236/109. -/
theorem cell9_arrivals :
    iter 236 899280658 = 1 ∧ iter 109 8093525921 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 899280658 ↔ P 8093525921 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 899280658 ≠ iter k 8093525921 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1524: u = 163 + 1524*2048 = 3121315, B = 1797877522, arrivals 142/142. -/
theorem cell10_arrivals :
    iter 142 1797877522 = 1 ∧ iter 142 16180897697 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1797877522 ↔ P 16180897697 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 94, value 2414. -/
theorem cell10_meet : iter 94 1797877522 = iter 94 16180897697 := by
  decide +kernel
/-- Cell 11 at j = 1524: u = 1187 + 1524*4096 = 6243491, B = 3596250898, arrivals 97/97. -/
theorem cell11_arrivals :
    iter 97 3596250898 = 1 ∧ iter 97 32366258081 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3596250898 ↔ P 32366258081 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 24, value 37972037. -/
theorem cell11_meet : iter 24 3596250898 = iter 24 32366258081 := by
  decide +kernel
/-- Cell 12 at j = 1524: u = 7331 + 1524*8192 = 12491939, B = 7195356946, arrivals 174/128. -/
theorem cell12_arrivals :
    iter 174 7195356946 = 1 ∧ iter 128 64758212513 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7195356946 ↔ P 64758212513 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 173, value 2. -/
theorem cell12_meet : iter 173 7195356946 = iter 173 64758212513 := by
  decide +kernel
/-- Cell 13 at j = 1524: u = 3235 + 1524*16384 = 24972451, B = 14384131858, arrivals 183/129. -/
theorem cell13_arrivals :
    iter 183 14384131858 = 1 ∧ iter 129 129457186721 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14384131858 ↔ P 129457186721 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 182, value 2. -/
theorem cell13_meet : iter 182 14384131858 = iter 182 129457186721 := by
  decide +kernel
/-- Cell 14 at j = 1524: u = 11427 + 1524*32768 = 49949859, B = 28771118866, arrivals 165/165. -/
theorem cell14_arrivals :
    iter 165 28771118866 = 1 ∧ iter 165 258940069793 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28771118866 ↔ P 258940069793 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 143, value 524. -/
theorem cell14_meet : iter 143 28771118866 = iter 143 258940069793 := by
  decide +kernel
/-- Cell 16 at j = 1524: u = 27811 + 1524*131072 = 199781539, B = 115074166546, arrivals 205/224. -/
theorem cell16_arrivals :
    iter 205 115074166546 = 1 ∧ iter 224 1035667498913 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115074166546 ↔ P 1035667498913 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 115074166546 ≠ iter k 1035667498913 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1524: u = 224419 + 1524*262144 = 399731875, B = 230245560082, arrivals 171/171. -/
theorem cell17_arrivals :
    iter 171 230245560082 = 1 ∧ iter 171 2072210040737 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 230245560082 ↔ P 2072210040737 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 117, value 58745. -/
theorem cell17_meet : iter 117 230245560082 = iter 117 2072210040737 := by
  decide +kernel
/-- Cell 18 at j = 1524: u = 93347 + 1524*524288 = 799108259, B = 460286357266, arrivals 207/207. -/
theorem cell18_arrivals :
    iter 207 460286357266 = 1 ∧ iter 207 4142577215393 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 460286357266 ↔ P 4142577215393 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 63, value 1141652. -/
theorem cell18_meet : iter 63 460286357266 = iter 63 4142577215393 := by
  decide +kernel
/-- Cell 28 at j = 1524: u = 409824419 + 1524*452984832 = 690758708387, B = 397877016030994, arrivals 239/239. -/
theorem cell28_arrivals :
    iter 239 397877016030994 = 1 ∧ iter 239 3580893144278945 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 397877016030994 ↔ P 3580893144278945 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 46, value 532301769902. -/
theorem cell28_meet : iter 46 397877016030994 = iter 46 3580893144278945 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1524: [0, 1, 8, 9, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1755730 ≠ iter k 15801569 ∧
    iter k 3511954 ≠ iter k 31607585 ∧
    iter k 449687314 ≠ iter k 4047185825 ∧
    iter k 899280658 ≠ iter k 8093525921 ∧
    iter k 115074166546 ≠ iter k 1035667498913 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell8_never_meet k, cell9_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1524
