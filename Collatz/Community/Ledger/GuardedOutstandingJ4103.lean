set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4103.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4103, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4103 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4103.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4103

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










/-- Cell 0 at j = 4103: u = 0 + 4103*2 = 8206, B = 4726738, arrivals 108/154. -/
theorem cell0_arrivals :
    iter 108 4726738 = 1 ∧ iter 154 42540641 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4726738 ↔ P 42540641 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 153, value 2. -/
theorem cell0_meet : iter 153 4726738 = iter 153 42540641 := by
  decide +kernel
/-- Cell 1 at j = 4103: u = 1 + 4103*4 = 16413, B = 9453970, arrivals 52/109. -/
theorem cell1_arrivals :
    iter 52 9453970 = 1 ∧ iter 109 85085729 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9453970 ↔ P 85085729 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9453970 ≠ iter k 85085729 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4103: u = 7 + 4103*8 = 32831, B = 18910738, arrivals 86/175. -/
theorem cell2_arrivals :
    iter 86 18910738 = 1 ∧ iter 175 170196641 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18910738 ↔ P 170196641 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18910738 ≠ iter k 170196641 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4103: u = 11 + 4103*16 = 65659, B = 37819666, arrivals 176/92. -/
theorem cell3_arrivals :
    iter 176 37819666 = 1 ∧ iter 92 340376993 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37819666 ↔ P 340376993 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 175, value 2. -/
theorem cell3_meet : iter 175 37819666 = iter 175 340376993 := by
  decide +kernel
/-- Cell 4 at j = 4103: u = 19 + 4103*32 = 131315, B = 75637522, arrivals 93/177. -/
theorem cell4_arrivals :
    iter 93 75637522 = 1 ∧ iter 177 680737697 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75637522 ↔ P 680737697 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 176, value 2. -/
theorem cell4_meet : iter 176 75637522 = iter 176 680737697 := by
  decide +kernel
/-- Cell 5 at j = 4103: u = 3 + 4103*64 = 262595, B = 151254802, arrivals 151/216. -/
theorem cell5_arrivals :
    iter 151 151254802 = 1 ∧ iter 216 1361293217 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151254802 ↔ P 1361293217 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 151254802 ≠ iter k 1361293217 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 4103: u = 99 + 4103*128 = 525283, B = 302563090, arrivals 114/114. -/
theorem cell6_arrivals :
    iter 114 302563090 = 1 ∧ iter 114 2723067809 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 302563090 ↔ P 2723067809 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 39, value 5756951. -/
theorem cell6_meet : iter 39 302563090 = iter 39 2723067809 := by
  decide +kernel
/-- Cell 7 at j = 4103: u = 35 + 4103*256 = 1050403, B = 605032210, arrivals 115/115. -/
theorem cell7_arrivals :
    iter 115 605032210 = 1 ∧ iter 115 5445289889 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 605032210 ↔ P 5445289889 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 24, value 19165214. -/
theorem cell7_meet : iter 24 605032210 = iter 24 5445289889 := by
  decide +kernel
/-- Cell 8 at j = 4103: u = 419 + 4103*512 = 2101155, B = 1210265362, arrivals 97/97. -/
theorem cell8_arrivals :
    iter 97 1210265362 = 1 ∧ iter 97 10892388257 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1210265362 ↔ P 10892388257 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 28, value 7188149. -/
theorem cell8_meet : iter 28 1210265362 = iter 28 10892388257 := by
  decide +kernel
/-- Cell 9 at j = 4103: u = 675 + 4103*1024 = 4202147, B = 2420436754, arrivals 117/117. -/
theorem cell9_arrivals :
    iter 117 2420436754 = 1 ∧ iter 117 21783930785 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2420436754 ↔ P 21783930785 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 29, value 7187870. -/
theorem cell9_meet : iter 29 2420436754 = iter 29 21783930785 := by
  decide +kernel
/-- Cell 10 at j = 4103: u = 163 + 4103*2048 = 8403107, B = 4840189714, arrivals 72/156. -/
theorem cell10_arrivals :
    iter 72 4840189714 = 1 ∧ iter 156 43561707425 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4840189714 ↔ P 43561707425 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 155, value 2. -/
theorem cell10_meet : iter 155 4840189714 = iter 155 43561707425 := by
  decide +kernel
/-- Cell 11 at j = 4103: u = 1187 + 4103*4096 = 16807075, B = 9680875282, arrivals 184/222. -/
theorem cell11_arrivals :
    iter 184 9680875282 = 1 ∧ iter 222 87127877537 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9680875282 ↔ P 87127877537 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 221, value 2. -/
theorem cell11_meet : iter 221 9680875282 = iter 221 87127877537 := by
  decide +kernel
/-- Cell 12 at j = 4103: u = 7331 + 4103*8192 = 33619107, B = 19364605714, arrivals 96/96. -/
theorem cell12_arrivals :
    iter 96 19364605714 = 1 ∧ iter 96 174281451425 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19364605714 ↔ P 174281451425 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 38, value 9097670. -/
theorem cell12_meet : iter 38 19364605714 = iter 38 174281451425 := by
  decide +kernel
/-- Cell 13 at j = 4103: u = 3235 + 4103*16384 = 67226787, B = 38722629394, arrivals 224/121. -/
theorem cell13_arrivals :
    iter 224 38722629394 = 1 ∧ iter 121 348503664545 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38722629394 ↔ P 348503664545 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 38722629394 ≠ iter k 348503664545 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4103: u = 11427 + 4103*32768 = 134458531, B = 77448113938, arrivals 160/198. -/
theorem cell14_arrivals :
    iter 160 77448113938 = 1 ∧ iter 198 697033025441 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77448113938 ↔ P 697033025441 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 197, value 2. -/
theorem cell14_meet : iter 197 77448113938 = iter 197 697033025441 := by
  decide +kernel
/-- Cell 16 at j = 4103: u = 27811 + 4103*131072 = 537816227, B = 309782146834, arrivals 184/189. -/
theorem cell16_arrivals :
    iter 184 309782146834 = 1 ∧ iter 189 2788039321505 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 309782146834 ↔ P 2788039321505 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 309782146834 ≠ iter k 2788039321505 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4103: u = 224419 + 4103*262144 = 1075801251, B = 619661520658, arrivals 190/190. -/
theorem cell17_arrivals :
    iter 190 619661520658 = 1 ∧ iter 190 5576953685921 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 619661520658 ↔ P 5576953685921 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 109, value 686. -/
theorem cell17_meet : iter 109 619661520658 = iter 109 5576953685921 := by
  decide +kernel
/-- Cell 18 at j = 4103: u = 93347 + 4103*524288 = 2151247011, B = 1239118278418, arrivals 126/164. -/
theorem cell18_arrivals :
    iter 126 1239118278418 = 1 ∧ iter 164 11152064505761 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1239118278418 ↔ P 11152064505761 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 163, value 2. -/
theorem cell18_meet : iter 163 1239118278418 = iter 163 11152064505761 := by
  decide +kernel
/-- Cell 28 at j = 4103: u = 409824419 + 4103*452984832 = 1859006590115, B = 1070787795906322, arrivals 188/242. -/
theorem cell28_arrivals :
    iter 188 1070787795906322 = 1 ∧ iter 242 9637090163156897 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1070787795906322 ↔ P 9637090163156897 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 241, value 2. -/
theorem cell28_meet : iter 241 1070787795906322 = iter 241 9637090163156897 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 4103: [1, 2, 5, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9453970 ≠ iter k 85085729 ∧
    iter k 18910738 ≠ iter k 170196641 ∧
    iter k 151254802 ≠ iter k 1361293217 ∧
    iter k 38722629394 ≠ iter k 348503664545 ∧
    iter k 309782146834 ≠ iter k 2788039321505 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ4103
