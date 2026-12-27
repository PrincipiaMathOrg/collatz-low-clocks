set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1446.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1446, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1446 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1446.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1446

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










/-- Cell 0 at j = 1446: u = 0 + 1446*2 = 2892, B = 1665874, arrivals 108/146. -/
theorem cell0_arrivals :
    iter 108 1665874 = 1 ∧ iter 146 14992865 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1665874 ↔ P 14992865 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 145, value 2. -/
theorem cell0_meet : iter 145 1665874 = iter 145 14992865 := by
  decide +kernel
/-- Cell 1 at j = 1446: u = 1 + 1446*4 = 5785, B = 3332242, arrivals 82/82. -/
theorem cell1_arrivals :
    iter 82 3332242 = 1 ∧ iter 82 29990177 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3332242 ↔ P 29990177 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 24, value 105554. -/
theorem cell1_meet : iter 24 3332242 = iter 24 29990177 := by
  decide +kernel
/-- Cell 2 at j = 1446: u = 7 + 1446*8 = 11575, B = 6667282, arrivals 145/145. -/
theorem cell2_arrivals :
    iter 145 6667282 = 1 ∧ iter 145 60005537 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6667282 ↔ P 60005537 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 123, value 524. -/
theorem cell2_meet : iter 123 6667282 = iter 123 60005537 := by
  decide +kernel
/-- Cell 3 at j = 1446: u = 11 + 1446*16 = 23147, B = 13332754, arrivals 146/81. -/
theorem cell3_arrivals :
    iter 146 13332754 = 1 ∧ iter 81 119994785 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13332754 ↔ P 119994785 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 13332754 ≠ iter k 119994785 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1446: u = 19 + 1446*32 = 46291, B = 26663698, arrivals 185/82. -/
theorem cell4_arrivals :
    iter 185 26663698 = 1 ∧ iter 82 239973281 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26663698 ↔ P 239973281 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 26663698 ≠ iter k 239973281 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1446: u = 3 + 1446*64 = 92547, B = 53307154, arrivals 86/83. -/
theorem cell5_arrivals :
    iter 86 53307154 = 1 ∧ iter 83 479764385 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53307154 ↔ P 479764385 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 53307154 ≠ iter k 479764385 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1446: u = 99 + 1446*128 = 185187, B = 106667794, arrivals 187/214. -/
theorem cell6_arrivals :
    iter 187 106667794 = 1 ∧ iter 214 960010145 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106667794 ↔ P 960010145 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 106667794 ≠ iter k 960010145 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1446: u = 35 + 1446*256 = 370211, B = 213241618, arrivals 131/188. -/
theorem cell7_arrivals :
    iter 131 213241618 = 1 ∧ iter 188 1919174561 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 213241618 ↔ P 1919174561 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 213241618 ≠ iter k 1919174561 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1446: u = 419 + 1446*512 = 740771, B = 426684178, arrivals 189/116. -/
theorem cell8_arrivals :
    iter 189 426684178 = 1 ∧ iter 116 3840157601 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 426684178 ↔ P 3840157601 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 426684178 ≠ iter k 3840157601 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1446: u = 675 + 1446*1024 = 1481379, B = 853274386, arrivals 101/101. -/
theorem cell9_arrivals :
    iter 101 853274386 = 1 ∧ iter 101 7679469473 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 853274386 ↔ P 7679469473 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 56, value 812693. -/
theorem cell9_meet : iter 56 853274386 = iter 56 7679469473 := by
  decide +kernel
/-- Cell 10 at j = 1446: u = 163 + 1446*2048 = 2961571, B = 1705864978, arrivals 118/156. -/
theorem cell10_arrivals :
    iter 118 1705864978 = 1 ∧ iter 156 15352784801 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1705864978 ↔ P 15352784801 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 155, value 2. -/
theorem cell10_meet : iter 155 1705864978 = iter 155 15352784801 := by
  decide +kernel
/-- Cell 11 at j = 1446: u = 1187 + 1446*4096 = 5924003, B = 3412225810, arrivals 219/219. -/
theorem cell11_arrivals :
    iter 219 3412225810 = 1 ∧ iter 219 30710032289 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3412225810 ↔ P 30710032289 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 41, value 146082035. -/
theorem cell11_meet : iter 41 3412225810 = iter 41 30710032289 := by
  decide +kernel
/-- Cell 12 at j = 1446: u = 7331 + 1446*8192 = 11852963, B = 6827306770, arrivals 155/193. -/
theorem cell12_arrivals :
    iter 155 6827306770 = 1 ∧ iter 193 61445760929 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6827306770 ↔ P 61445760929 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 192, value 2. -/
theorem cell12_meet : iter 192 6827306770 = iter 192 61445760929 := by
  decide +kernel
/-- Cell 13 at j = 1446: u = 3235 + 1446*16384 = 23694499, B = 13648031506, arrivals 137/221. -/
theorem cell13_arrivals :
    iter 137 13648031506 = 1 ∧ iter 221 122832283553 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13648031506 ↔ P 122832283553 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 220, value 2. -/
theorem cell13_meet : iter 220 13648031506 = iter 220 122832283553 := by
  decide +kernel
/-- Cell 14 at j = 1446: u = 11427 + 1446*32768 = 47393955, B = 27298918162, arrivals 195/233. -/
theorem cell14_arrivals :
    iter 195 27298918162 = 1 ∧ iter 233 245690263457 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27298918162 ↔ P 245690263457 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 232, value 2. -/
theorem cell14_meet : iter 232 27298918162 = iter 232 245690263457 := by
  decide +kernel
/-- Cell 16 at j = 1446: u = 27811 + 1446*131072 = 189557923, B = 109185363730, arrivals 197/224. -/
theorem cell16_arrivals :
    iter 197 109185363730 = 1 ∧ iter 224 982668273569 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109185363730 ↔ P 982668273569 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 109185363730 ≠ iter k 982668273569 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1446: u = 224419 + 1446*262144 = 379284643, B = 218467954450, arrivals 141/163. -/
theorem cell17_arrivals :
    iter 141 218467954450 = 1 ∧ iter 163 1966211590049 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 218467954450 ↔ P 1966211590049 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 162, value 2. -/
theorem cell17_meet : iter 162 218467954450 = iter 162 1966211590049 := by
  decide +kernel
/-- Cell 18 at j = 1446: u = 93347 + 1446*524288 = 758213795, B = 436731146002, arrivals 142/142. -/
theorem cell18_arrivals :
    iter 142 436731146002 = 1 ∧ iter 142 3930580314017 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 436731146002 ↔ P 3930580314017 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 75, value 21422. -/
theorem cell18_meet : iter 75 436731146002 = iter 75 3930580314017 := by
  decide +kernel
/-- Cell 28 at j = 1446: u = 409824419 + 1446*452984832 = 655425891491, B = 377525313498898, arrivals 199/185. -/
theorem cell28_arrivals :
    iter 199 377525313498898 = 1 ∧ iter 185 3397727821490081 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 377525313498898 ↔ P 3397727821490081 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 198, value 2. -/
theorem cell28_meet : iter 198 377525313498898 = iter 198 3397727821490081 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1446: [3, 4, 5, 6, 7, 8, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 13332754 ≠ iter k 119994785 ∧
    iter k 26663698 ≠ iter k 239973281 ∧
    iter k 53307154 ≠ iter k 479764385 ∧
    iter k 106667794 ≠ iter k 960010145 ∧
    iter k 213241618 ≠ iter k 1919174561 ∧
    iter k 426684178 ≠ iter k 3840157601 ∧
    iter k 109185363730 ≠ iter k 982668273569 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1446
