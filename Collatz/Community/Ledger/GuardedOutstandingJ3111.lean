set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3111.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3111, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3111 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3111.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3111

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










/-- Cell 0 at j = 3111: u = 0 + 3111*2 = 6222, B = 3583954, arrivals 98/98. -/
theorem cell0_arrivals :
    iter 98 3583954 = 1 ∧ iter 98 32255585 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3583954 ↔ P 32255585 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 24, value 3065222. -/
theorem cell0_meet : iter 24 3583954 = iter 24 32255585 := by
  decide +kernel
/-- Cell 1 at j = 3111: u = 1 + 3111*4 = 12445, B = 7168402, arrivals 96/153. -/
theorem cell1_arrivals :
    iter 96 7168402 = 1 ∧ iter 153 64515617 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7168402 ↔ P 64515617 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7168402 ≠ iter k 64515617 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3111: u = 7 + 3111*8 = 24895, B = 14339602, arrivals 89/127. -/
theorem cell2_arrivals :
    iter 89 14339602 = 1 ∧ iter 127 129056417 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14339602 ↔ P 129056417 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 126, value 2. -/
theorem cell2_meet : iter 126 14339602 = iter 126 129056417 := by
  decide +kernel
/-- Cell 3 at j = 3111: u = 11 + 3111*16 = 49787, B = 28677394, arrivals 90/155. -/
theorem cell3_arrivals :
    iter 90 28677394 = 1 ∧ iter 155 258096545 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28677394 ↔ P 258096545 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 28677394 ≠ iter k 258096545 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3111: u = 19 + 3111*32 = 99571, B = 57352978, arrivals 72/213. -/
theorem cell4_arrivals :
    iter 72 57352978 = 1 ∧ iter 213 516176801 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57352978 ↔ P 516176801 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 57352978 ≠ iter k 516176801 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3111: u = 3 + 3111*64 = 199107, B = 114685714, arrivals 103/176. -/
theorem cell5_arrivals :
    iter 103 114685714 = 1 ∧ iter 176 1032171425 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114685714 ↔ P 1032171425 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 114685714 ≠ iter k 1032171425 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3111: u = 99 + 3111*128 = 398307, B = 229424914, arrivals 242/131. -/
theorem cell6_arrivals :
    iter 242 229424914 = 1 ∧ iter 131 2064824225 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 229424914 ↔ P 2064824225 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 229424914 ≠ iter k 2064824225 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3111: u = 35 + 3111*256 = 796451, B = 458755858, arrivals 178/102. -/
theorem cell7_arrivals :
    iter 178 458755858 = 1 ∧ iter 102 4128802721 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 458755858 ↔ P 4128802721 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 177, value 2. -/
theorem cell7_meet : iter 177 458755858 = iter 177 4128802721 := by
  decide +kernel
/-- Cell 8 at j = 3111: u = 419 + 3111*512 = 1593251, B = 917712658, arrivals 160/155. -/
theorem cell8_arrivals :
    iter 160 917712658 = 1 ∧ iter 155 8259413921 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 917712658 ↔ P 8259413921 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 917712658 ≠ iter k 8259413921 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3111: u = 675 + 3111*1024 = 3186339, B = 1835331346, arrivals 264/218. -/
theorem cell9_arrivals :
    iter 264 1835331346 = 1 ∧ iter 218 16517982113 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1835331346 ↔ P 16517982113 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 263, value 2. -/
theorem cell9_meet : iter 263 1835331346 = iter 263 16517982113 := by
  decide +kernel
/-- Cell 10 at j = 3111: u = 163 + 3111*2048 = 6371491, B = 3669978898, arrivals 105/181. -/
theorem cell10_arrivals :
    iter 105 3669978898 = 1 ∧ iter 181 33029810081 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3669978898 ↔ P 33029810081 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 180, value 2. -/
theorem cell10_meet : iter 180 3669978898 = iter 180 33029810081 := by
  decide +kernel
/-- Cell 11 at j = 3111: u = 1187 + 3111*4096 = 12743843, B = 7340453650, arrivals 163/163. -/
theorem cell11_arrivals :
    iter 163 7340453650 = 1 ∧ iter 163 66064082849 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7340453650 ↔ P 66064082849 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 30, value 32697956. -/
theorem cell11_meet : iter 30 7340453650 = iter 30 66064082849 := by
  decide +kernel
/-- Cell 12 at j = 3111: u = 7331 + 3111*8192 = 25492643, B = 14683762450, arrivals 99/110. -/
theorem cell12_arrivals :
    iter 99 14683762450 = 1 ∧ iter 110 132153862049 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14683762450 ↔ P 132153862049 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14683762450 ≠ iter k 132153862049 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3111: u = 3235 + 3111*16384 = 50973859, B = 29360942866, arrivals 184/222. -/
theorem cell13_arrivals :
    iter 184 29360942866 = 1 ∧ iter 222 264248485793 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29360942866 ↔ P 264248485793 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 221, value 2. -/
theorem cell13_meet : iter 221 29360942866 = iter 221 264248485793 := by
  decide +kernel
/-- Cell 14 at j = 3111: u = 11427 + 3111*32768 = 101952675, B = 58724740882, arrivals 231/177. -/
theorem cell14_arrivals :
    iter 231 58724740882 = 1 ∧ iter 177 528522667937 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58724740882 ↔ P 528522667937 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 230, value 2. -/
theorem cell14_meet : iter 230 58724740882 = iter 230 528522667937 := by
  decide +kernel
/-- Cell 16 at j = 3111: u = 27811 + 3111*131072 = 407792803, B = 234888654610, arrivals 225/225. -/
theorem cell16_arrivals :
    iter 225 234888654610 = 1 ∧ iter 225 2113997891489 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 234888654610 ↔ P 2113997891489 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 348769487. -/
theorem cell16_meet : iter 30 234888654610 = iter 30 2113997891489 := by
  decide +kernel
/-- Cell 17 at j = 3111: u = 224419 + 3111*262144 = 815754403, B = 469874536210, arrivals 142/169. -/
theorem cell17_arrivals :
    iter 142 469874536210 = 1 ∧ iter 169 4228870825889 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 469874536210 ↔ P 4228870825889 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 469874536210 ≠ iter k 4228870825889 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3111: u = 93347 + 3111*524288 = 1631153315, B = 939544309522, arrivals 227/189. -/
theorem cell18_arrivals :
    iter 227 939544309522 = 1 ∧ iter 189 8455898785697 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 939544309522 ↔ P 8455898785697 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 226, value 2. -/
theorem cell18_meet : iter 226 939544309522 = iter 226 8455898785697 := by
  decide +kernel
/-- Cell 28 at j = 3111: u = 409824419 + 3111*452984832 = 1409645636771, B = 811955886780178, arrivals 186/251. -/
theorem cell28_arrivals :
    iter 186 811955886780178 = 1 ∧ iter 251 7307602981021601 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 811955886780178 ↔ P 7307602981021601 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 811955886780178 ≠ iter k 7307602981021601 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 3111: [1, 3, 4, 5, 6, 8, 12, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7168402 ≠ iter k 64515617 ∧
    iter k 28677394 ≠ iter k 258096545 ∧
    iter k 57352978 ≠ iter k 516176801 ∧
    iter k 114685714 ≠ iter k 1032171425 ∧
    iter k 229424914 ≠ iter k 2064824225 ∧
    iter k 917712658 ≠ iter k 8259413921 ∧
    iter k 14683762450 ≠ iter k 132153862049 ∧
    iter k 469874536210 ≠ iter k 4228870825889 ∧
    iter k 811955886780178 ≠ iter k 7307602981021601 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell12_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3111
