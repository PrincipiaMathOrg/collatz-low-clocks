set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2176.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2176, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2176 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2176.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2176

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










/-- Cell 0 at j = 2176: u = 0 + 2176*2 = 4352, B = 2506834, arrivals 142/142. -/
theorem cell0_arrivals :
    iter 142 2506834 = 1 ∧ iter 142 22561505 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2506834 ↔ P 22561505 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 77, value 5447. -/
theorem cell0_meet : iter 77 2506834 = iter 77 22561505 := by
  decide +kernel
/-- Cell 1 at j = 2176: u = 1 + 2176*4 = 8705, B = 5014162, arrivals 78/200. -/
theorem cell1_arrivals :
    iter 78 5014162 = 1 ∧ iter 200 45127457 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5014162 ↔ P 45127457 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 199, value 2. -/
theorem cell1_meet : iter 199 5014162 = iter 199 45127457 := by
  decide +kernel
/-- Cell 2 at j = 2176: u = 7 + 2176*8 = 17415, B = 10031122, arrivals 79/182. -/
theorem cell2_arrivals :
    iter 79 10031122 = 1 ∧ iter 182 90280097 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10031122 ↔ P 90280097 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10031122 ≠ iter k 90280097 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2176: u = 11 + 2176*16 = 34827, B = 20060434, arrivals 183/164. -/
theorem cell3_arrivals :
    iter 183 20060434 = 1 ∧ iter 164 180543905 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20060434 ↔ P 180543905 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 20060434 ≠ iter k 180543905 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2176: u = 19 + 2176*32 = 69651, B = 40119058, arrivals 184/184. -/
theorem cell4_arrivals :
    iter 184 40119058 = 1 ∧ iter 184 361071521 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40119058 ↔ P 361071521 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 54, value 4126781. -/
theorem cell4_meet : iter 54 40119058 = iter 54 361071521 := by
  decide +kernel
/-- Cell 5 at j = 2176: u = 3 + 2176*64 = 139267, B = 80217874, arrivals 128/147. -/
theorem cell5_arrivals :
    iter 128 80217874 = 1 ∧ iter 147 721960865 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80217874 ↔ P 721960865 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 80217874 ≠ iter k 721960865 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2176: u = 99 + 2176*128 = 278627, B = 160489234, arrivals 113/129. -/
theorem cell6_arrivals :
    iter 113 160489234 = 1 ∧ iter 129 1444403105 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 160489234 ↔ P 1444403105 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 128, value 2. -/
theorem cell6_meet : iter 128 160489234 = iter 128 1444403105 := by
  decide +kernel
/-- Cell 7 at j = 2176: u = 35 + 2176*256 = 557091, B = 320884498, arrivals 84/84. -/
theorem cell7_arrivals :
    iter 84 320884498 = 1 ∧ iter 84 2887960481 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 320884498 ↔ P 2887960481 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 32124683. -/
theorem cell7_meet : iter 16 320884498 = iter 16 2887960481 := by
  decide +kernel
/-- Cell 8 at j = 2176: u = 419 + 2176*512 = 1114531, B = 641969938, arrivals 123/123. -/
theorem cell8_arrivals :
    iter 123 641969938 = 1 ∧ iter 123 5777729441 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 641969938 ↔ P 5777729441 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 48202112. -/
theorem cell8_meet : iter 18 641969938 = iter 18 5777729441 := by
  decide +kernel
/-- Cell 9 at j = 2176: u = 675 + 2176*1024 = 2228899, B = 1283845906, arrivals 170/170. -/
theorem cell9_arrivals :
    iter 170 1283845906 = 1 ∧ iter 170 11554613153 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1283845906 ↔ P 11554613153 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 148, value 533. -/
theorem cell9_meet : iter 148 1283845906 = iter 148 11554613153 := by
  decide +kernel
/-- Cell 10 at j = 2176: u = 163 + 2176*2048 = 4456611, B = 2567008018, arrivals 152/198. -/
theorem cell10_arrivals :
    iter 152 2567008018 = 1 ∧ iter 198 23103072161 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2567008018 ↔ P 23103072161 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 197, value 2. -/
theorem cell10_meet : iter 197 2567008018 = iter 197 23103072161 := by
  decide +kernel
/-- Cell 11 at j = 2176: u = 1187 + 2176*4096 = 8914083, B = 5134511890, arrivals 134/210. -/
theorem cell11_arrivals :
    iter 134 5134511890 = 1 ∧ iter 210 46210607009 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5134511890 ↔ P 46210607009 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 209, value 2. -/
theorem cell11_meet : iter 209 5134511890 = iter 209 46210607009 := by
  decide +kernel
/-- Cell 12 at j = 2176: u = 7331 + 2176*8192 = 17833123, B = 10271878930, arrivals 173/173. -/
theorem cell12_arrivals :
    iter 173 10271878930 = 1 ∧ iter 173 92446910369 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10271878930 ↔ P 92446910369 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 154, value 200. -/
theorem cell12_meet : iter 154 10271878930 = iter 154 92446910369 := by
  decide +kernel
/-- Cell 13 at j = 2176: u = 3235 + 2176*16384 = 35654819, B = 20537175826, arrivals 212/201. -/
theorem cell13_arrivals :
    iter 212 20537175826 = 1 ∧ iter 201 184834582433 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20537175826 ↔ P 184834582433 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 20537175826 ≠ iter k 184834582433 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2176: u = 11427 + 2176*32768 = 71314595, B = 41077206802, arrivals 213/213. -/
theorem cell14_arrivals :
    iter 213 41077206802 = 1 ∧ iter 213 369694861217 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41077206802 ↔ P 369694861217 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 117, value 3494. -/
theorem cell14_meet : iter 117 41077206802 = iter 117 369694861217 := by
  decide +kernel
/-- Cell 16 at j = 2176: u = 27811 + 2176*131072 = 285240483, B = 164298518290, arrivals 223/223. -/
theorem cell16_arrivals :
    iter 223 164298518290 = 1 ∧ iter 223 1478686664609 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 164298518290 ↔ P 1478686664609 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 170, value 77618. -/
theorem cell16_meet : iter 170 164298518290 = iter 170 1478686664609 := by
  decide +kernel
/-- Cell 17 at j = 2176: u = 224419 + 2176*262144 = 570649763, B = 328694263570, arrivals 178/197. -/
theorem cell17_arrivals :
    iter 178 328694263570 = 1 ∧ iter 197 2958248372129 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 328694263570 ↔ P 2958248372129 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 328694263570 ≠ iter k 2958248372129 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2176: u = 93347 + 2176*524288 = 1140944035, B = 657183764242, arrivals 209/217. -/
theorem cell18_arrivals :
    iter 209 657183764242 = 1 ∧ iter 217 5914653878177 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 657183764242 ↔ P 5914653878177 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 216, value 2. -/
theorem cell18_meet : iter 216 657183764242 = iter 216 5914653878177 := by
  decide +kernel
/-- Cell 28 at j = 2176: u = 409824419 + 2176*452984832 = 986104818851, B = 567996375658258, arrivals 287/184. -/
theorem cell28_arrivals :
    iter 287 567996375658258 = 1 ∧ iter 184 5111967380924321 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 567996375658258 ↔ P 5111967380924321 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 567996375658258 ≠ iter k 5111967380924321 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 2176: [2, 3, 5, 13, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 10031122 ≠ iter k 90280097 ∧
    iter k 20060434 ≠ iter k 180543905 ∧
    iter k 80217874 ≠ iter k 721960865 ∧
    iter k 20537175826 ≠ iter k 184834582433 ∧
    iter k 328694263570 ≠ iter k 2958248372129 ∧
    iter k 567996375658258 ≠ iter k 5111967380924321 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell13_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2176
