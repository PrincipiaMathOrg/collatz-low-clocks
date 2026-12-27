set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1970.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1970, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1970 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1970.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1970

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










/-- Cell 0 at j = 1970: u = 0 + 1970*2 = 3940, B = 2269522, arrivals 88/145. -/
theorem cell0_arrivals :
    iter 88 2269522 = 1 ∧ iter 145 20425697 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2269522 ↔ P 20425697 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2269522 ≠ iter k 20425697 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1970: u = 1 + 1970*4 = 7881, B = 4539538, arrivals 89/89. -/
theorem cell1_arrivals :
    iter 89 4539538 = 1 ∧ iter 89 40855841 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4539538 ↔ P 40855841 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 32, value 15167. -/
theorem cell1_meet : iter 32 4539538 = iter 32 40855841 := by
  decide +kernel
/-- Cell 2 at j = 1970: u = 7 + 1970*8 = 15767, B = 9081874, arrivals 90/204. -/
theorem cell2_arrivals :
    iter 90 9081874 = 1 ∧ iter 204 81736865 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9081874 ↔ P 81736865 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 203, value 2. -/
theorem cell2_meet : iter 203 9081874 = iter 203 81736865 := by
  decide +kernel
/-- Cell 3 at j = 1970: u = 11 + 1970*16 = 31531, B = 18161938, arrivals 129/94. -/
theorem cell3_arrivals :
    iter 129 18161938 = 1 ∧ iter 94 163457441 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18161938 ↔ P 163457441 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 18161938 ≠ iter k 163457441 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1970: u = 19 + 1970*32 = 63059, B = 36322066, arrivals 149/130. -/
theorem cell4_arrivals :
    iter 149 36322066 = 1 ∧ iter 130 326898593 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36322066 ↔ P 326898593 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 36322066 ≠ iter k 326898593 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1970: u = 3 + 1970*64 = 126083, B = 72623890, arrivals 123/150. -/
theorem cell5_arrivals :
    iter 123 72623890 = 1 ∧ iter 150 653615009 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72623890 ↔ P 653615009 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 72623890 ≠ iter k 653615009 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1970: u = 99 + 1970*128 = 252259, B = 145301266, arrivals 97/151. -/
theorem cell6_arrivals :
    iter 97 145301266 = 1 ∧ iter 151 1307711393 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145301266 ↔ P 1307711393 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 150, value 2. -/
theorem cell6_meet : iter 150 145301266 = iter 150 1307711393 := by
  decide +kernel
/-- Cell 7 at j = 1970: u = 35 + 1970*256 = 504355, B = 290508562, arrivals 95/98. -/
theorem cell7_arrivals :
    iter 95 290508562 = 1 ∧ iter 98 2614577057 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 290508562 ↔ P 2614577057 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 290508562 ≠ iter k 2614577057 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1970: u = 419 + 1970*512 = 1009059, B = 581218066, arrivals 153/153. -/
theorem cell8_arrivals :
    iter 153 581218066 = 1 ∧ iter 153 5230962593 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 581218066 ↔ P 5230962593 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 98191298. -/
theorem cell8_meet : iter 20 581218066 = iter 20 5230962593 := by
  decide +kernel
/-- Cell 9 at j = 1970: u = 675 + 1970*1024 = 2017955, B = 1162342162, arrivals 146/135. -/
theorem cell9_arrivals :
    iter 146 1162342162 = 1 ∧ iter 135 10461079457 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1162342162 ↔ P 10461079457 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1162342162 ≠ iter k 10461079457 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1970: u = 163 + 1970*2048 = 4034723, B = 2324000530, arrivals 136/90. -/
theorem cell10_arrivals :
    iter 136 2324000530 = 1 ∧ iter 90 20916004769 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2324000530 ↔ P 20916004769 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 135, value 2. -/
theorem cell10_meet : iter 135 2324000530 = iter 135 20916004769 := by
  decide +kernel
/-- Cell 11 at j = 1970: u = 1187 + 1970*4096 = 8070307, B = 4648496914, arrivals 156/129. -/
theorem cell11_arrivals :
    iter 156 4648496914 = 1 ∧ iter 129 41836472225 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4648496914 ↔ P 41836472225 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4648496914 ≠ iter k 41836472225 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1970: u = 7331 + 1970*8192 = 16145571, B = 9299848978, arrivals 100/214. -/
theorem cell12_arrivals :
    iter 100 9299848978 = 1 ∧ iter 214 83698640801 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9299848978 ↔ P 83698640801 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 213, value 2. -/
theorem cell12_meet : iter 213 9299848978 = iter 213 83698640801 := by
  decide +kernel
/-- Cell 13 at j = 1970: u = 3235 + 1970*16384 = 32279715, B = 18593115922, arrivals 169/169. -/
theorem cell13_arrivals :
    iter 169 18593115922 = 1 ∧ iter 169 167338043297 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18593115922 ↔ P 167338043297 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 98, value 10234856. -/
theorem cell13_meet : iter 98 18593115922 = iter 98 167338043297 := by
  decide +kernel
/-- Cell 14 at j = 1970: u = 11427 + 1970*32768 = 64564387, B = 37189086994, arrivals 105/151. -/
theorem cell14_arrivals :
    iter 105 37189086994 = 1 ∧ iter 151 334701782945 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37189086994 ↔ P 334701782945 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 150, value 2. -/
theorem cell14_meet : iter 150 37189086994 = iter 150 334701782945 := by
  decide +kernel
/-- Cell 16 at j = 1970: u = 27811 + 1970*131072 = 258239651, B = 148746039058, arrivals 264/245. -/
theorem cell16_arrivals :
    iter 264 148746039058 = 1 ∧ iter 245 1338714351521 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148746039058 ↔ P 1338714351521 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 148746039058 ≠ iter k 1338714351521 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1970: u = 224419 + 1970*262144 = 516648099, B = 297589305106, arrivals 108/108. -/
theorem cell17_arrivals :
    iter 108 297589305106 = 1 ∧ iter 108 2678303745953 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 297589305106 ↔ P 2678303745953 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 95, value 92. -/
theorem cell17_meet : iter 95 297589305106 = iter 95 2678303745953 := by
  decide +kernel
/-- Cell 18 at j = 1970: u = 93347 + 1970*524288 = 1032940707, B = 594973847314, arrivals 163/182. -/
theorem cell18_arrivals :
    iter 163 594973847314 = 1 ∧ iter 182 5354764625825 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 594973847314 ↔ P 5354764625825 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 594973847314 ≠ iter k 5354764625825 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1970: u = 409824419 + 1970*452984832 = 892789943459, B = 514247007432466, arrivals 317/336. -/
theorem cell28_arrivals :
    iter 317 514247007432466 = 1 ∧ iter 336 4628223066892193 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 514247007432466 ↔ P 4628223066892193 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 514247007432466 ≠ iter k 4628223066892193 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 1970: [0, 3, 4, 5, 7, 9, 11, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2269522 ≠ iter k 20425697 ∧
    iter k 18161938 ≠ iter k 163457441 ∧
    iter k 36322066 ≠ iter k 326898593 ∧
    iter k 72623890 ≠ iter k 653615009 ∧
    iter k 290508562 ≠ iter k 2614577057 ∧
    iter k 1162342162 ≠ iter k 10461079457 ∧
    iter k 4648496914 ≠ iter k 41836472225 ∧
    iter k 148746039058 ≠ iter k 1338714351521 ∧
    iter k 594973847314 ≠ iter k 5354764625825 ∧
    iter k 514247007432466 ≠ iter k 4628223066892193 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell9_never_meet k, cell11_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1970
