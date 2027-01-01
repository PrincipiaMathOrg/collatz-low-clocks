set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3758.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3758, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3758 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3758.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3758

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










/-- Cell 0 at j = 3758: u = 0 + 3758*2 = 7516, B = 4329298, arrivals 165/138. -/
theorem cell0_arrivals :
    iter 165 4329298 = 1 ∧ iter 138 38963681 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4329298 ↔ P 38963681 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4329298 ≠ iter k 38963681 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3758: u = 1 + 3758*4 = 15033, B = 8659090, arrivals 139/139. -/
theorem cell1_arrivals :
    iter 139 8659090 = 1 ∧ iter 139 77931809 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8659090 ↔ P 77931809 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 51, value 3260. -/
theorem cell1_meet : iter 51 8659090 = iter 51 77931809 := by
  decide +kernel
/-- Cell 2 at j = 3758: u = 7 + 3758*8 = 30071, B = 17320978, arrivals 140/151. -/
theorem cell2_arrivals :
    iter 140 17320978 = 1 ∧ iter 151 155888801 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17320978 ↔ P 155888801 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17320978 ≠ iter k 155888801 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3758: u = 11 + 3758*16 = 60139, B = 34640146, arrivals 160/152. -/
theorem cell3_arrivals :
    iter 160 34640146 = 1 ∧ iter 152 311761313 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34640146 ↔ P 311761313 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 159, value 2. -/
theorem cell3_meet : iter 159 34640146 = iter 159 311761313 := by
  decide +kernel
/-- Cell 4 at j = 3758: u = 19 + 3758*32 = 120275, B = 69278482, arrivals 142/153. -/
theorem cell4_arrivals :
    iter 142 69278482 = 1 ∧ iter 153 623506337 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69278482 ↔ P 623506337 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 69278482 ≠ iter k 623506337 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3758: u = 3 + 3758*64 = 240515, B = 138536722, arrivals 124/70. -/
theorem cell5_arrivals :
    iter 124 138536722 = 1 ∧ iter 70 1246830497 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138536722 ↔ P 1246830497 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 123, value 2. -/
theorem cell5_meet : iter 123 138536722 = iter 123 1246830497 := by
  decide +kernel
/-- Cell 6 at j = 3758: u = 99 + 3758*128 = 481123, B = 277126930, arrivals 144/87. -/
theorem cell6_arrivals :
    iter 144 277126930 = 1 ∧ iter 87 2494142369 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 277126930 ↔ P 2494142369 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 277126930 ≠ iter k 2494142369 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3758: u = 35 + 3758*256 = 962083, B = 554159890, arrivals 126/126. -/
theorem cell7_arrivals :
    iter 126 554159890 = 1 ∧ iter 126 4987439009 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 554159890 ↔ P 4987439009 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 25, value 8776883. -/
theorem cell7_meet : iter 25 554159890 = iter 25 4987439009 := by
  decide +kernel
/-- Cell 8 at j = 3758: u = 419 + 3758*512 = 1924515, B = 1108520722, arrivals 157/157. -/
theorem cell8_arrivals :
    iter 157 1108520722 = 1 ∧ iter 157 9976686497 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1108520722 ↔ P 9976686497 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 124849397. -/
theorem cell8_meet : iter 19 1108520722 = iter 19 9976686497 := by
  decide +kernel
/-- Cell 9 at j = 3758: u = 675 + 3758*1024 = 3848867, B = 2216947474, arrivals 158/158. -/
theorem cell9_arrivals :
    iter 158 2216947474 = 1 ∧ iter 158 19952527265 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2216947474 ↔ P 19952527265 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 40, value 21091232. -/
theorem cell9_meet : iter 40 2216947474 = iter 40 19952527265 := by
  decide +kernel
/-- Cell 10 at j = 3758: u = 163 + 3758*2048 = 7696547, B = 4433211154, arrivals 59/159. -/
theorem cell10_arrivals :
    iter 59 4433211154 = 1 ∧ iter 159 39898900385 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4433211154 ↔ P 39898900385 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 158, value 2. -/
theorem cell10_meet : iter 158 4433211154 = iter 158 39898900385 := by
  decide +kernel
/-- Cell 11 at j = 3758: u = 1187 + 3758*4096 = 15393955, B = 8866918162, arrivals 130/111. -/
theorem cell11_arrivals :
    iter 130 8866918162 = 1 ∧ iter 111 79802263457 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8866918162 ↔ P 79802263457 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8866918162 ≠ iter k 79802263457 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3758: u = 7331 + 3758*8192 = 30792867, B = 17736691474, arrivals 96/177. -/
theorem cell12_arrivals :
    iter 96 17736691474 = 1 ∧ iter 177 159630223265 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17736691474 ↔ P 159630223265 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17736691474 ≠ iter k 159630223265 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3758: u = 3235 + 3758*16384 = 61574307, B = 35466800914, arrivals 132/146. -/
theorem cell13_arrivals :
    iter 132 35466800914 = 1 ∧ iter 146 319201208225 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35466800914 ↔ P 319201208225 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 145, value 2. -/
theorem cell13_meet : iter 145 35466800914 = iter 145 319201208225 := by
  decide +kernel
/-- Cell 14 at j = 3758: u = 11427 + 3758*32768 = 123153571, B = 70936456978, arrivals 133/133. -/
theorem cell14_arrivals :
    iter 133 70936456978 = 1 ∧ iter 133 638428112801 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70936456978 ↔ P 638428112801 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 106, value 16949. -/
theorem cell14_meet : iter 106 70936456978 = iter 106 638428112801 := by
  decide +kernel
/-- Cell 16 at j = 3758: u = 27811 + 3758*131072 = 492596387, B = 283735518994, arrivals 116/116. -/
theorem cell16_arrivals :
    iter 116 283735518994 = 1 ∧ iter 116 2553619670945 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 283735518994 ↔ P 2553619670945 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 35, value 1066412405. -/
theorem cell16_meet : iter 35 283735518994 = iter 35 2553619670945 := by
  decide +kernel
/-- Cell 17 at j = 3758: u = 224419 + 3758*262144 = 985361571, B = 567568264978, arrivals 166/247. -/
theorem cell17_arrivals :
    iter 166 567568264978 = 1 ∧ iter 247 5108114384801 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 567568264978 ↔ P 5108114384801 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 567568264978 ≠ iter k 5108114384801 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3758: u = 93347 + 3758*524288 = 1970367651, B = 1134931767058, arrivals 151/151. -/
theorem cell18_arrivals :
    iter 151 1134931767058 = 1 ∧ iter 151 10214385903521 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1134931767058 ↔ P 10214385903521 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 44, value 674832971. -/
theorem cell18_meet : iter 44 1134931767058 = iter 44 10214385903521 := by
  decide +kernel
/-- Cell 28 at j = 3758: u = 409824419 + 3758*452984832 = 1702726823075, B = 980770650091282, arrivals 188/188. -/
theorem cell28_arrivals :
    iter 188 980770650091282 = 1 ∧ iter 188 8826935850821537 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 980770650091282 ↔ P 8826935850821537 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 45, value 97194737342. -/
theorem cell28_meet : iter 45 980770650091282 = iter 45 8826935850821537 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3758: [0, 2, 4, 6, 11, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4329298 ≠ iter k 38963681 ∧
    iter k 17320978 ≠ iter k 155888801 ∧
    iter k 69278482 ≠ iter k 623506337 ∧
    iter k 277126930 ≠ iter k 2494142369 ∧
    iter k 8866918162 ≠ iter k 79802263457 ∧
    iter k 17736691474 ≠ iter k 159630223265 ∧
    iter k 567568264978 ≠ iter k 5108114384801 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3758
