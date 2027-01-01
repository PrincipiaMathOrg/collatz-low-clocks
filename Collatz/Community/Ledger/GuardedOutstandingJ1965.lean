set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1965.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1965, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1965 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1965.  For the 13 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1965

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










/-- Cell 0 at j = 1965: u = 0 + 1965*2 = 3930, B = 2263762, arrivals 118/145. -/
theorem cell0_arrivals :
    iter 118 2263762 = 1 ∧ iter 145 20373857 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2263762 ↔ P 20373857 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2263762 ≠ iter k 20373857 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1965: u = 1 + 1965*4 = 7861, B = 4528018, arrivals 165/146. -/
theorem cell1_arrivals :
    iter 165 4528018 = 1 ∧ iter 146 40752161 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4528018 ↔ P 40752161 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4528018 ≠ iter k 40752161 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1965: u = 7 + 1965*8 = 15727, B = 9058834, arrivals 93/204. -/
theorem cell2_arrivals :
    iter 93 9058834 = 1 ∧ iter 204 81529505 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9058834 ↔ P 81529505 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9058834 ≠ iter k 81529505 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1965: u = 11 + 1965*16 = 31451, B = 18115858, arrivals 102/102. -/
theorem cell3_arrivals :
    iter 102 18115858 = 1 ∧ iter 102 163042721 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18115858 ↔ P 163042721 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 49, value 19876880. -/
theorem cell3_meet : iter 49 18115858 = iter 49 163042721 := by
  decide +kernel
/-- Cell 4 at j = 1965: u = 19 + 1965*32 = 62899, B = 36229906, arrivals 114/95. -/
theorem cell4_arrivals :
    iter 114 36229906 = 1 ∧ iter 95 326069153 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36229906 ↔ P 326069153 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 36229906 ≠ iter k 326069153 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1965: u = 3 + 1965*64 = 125763, B = 72439570, arrivals 115/150. -/
theorem cell5_arrivals :
    iter 115 72439570 = 1 ∧ iter 150 651956129 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72439570 ↔ P 651956129 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 72439570 ≠ iter k 651956129 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1965: u = 99 + 1965*128 = 251619, B = 144932626, arrivals 113/116. -/
theorem cell6_arrivals :
    iter 113 144932626 = 1 ∧ iter 116 1304393633 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144932626 ↔ P 1304393633 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 144932626 ≠ iter k 1304393633 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1965: u = 35 + 1965*256 = 503075, B = 289771282, arrivals 209/95. -/
theorem cell7_arrivals :
    iter 209 289771282 = 1 ∧ iter 95 2607941537 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 289771282 ↔ P 2607941537 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 208, value 2. -/
theorem cell7_meet : iter 208 289771282 = iter 208 2607941537 := by
  decide +kernel
/-- Cell 8 at j = 1965: u = 419 + 1965*512 = 1006499, B = 579743506, arrivals 145/210. -/
theorem cell8_arrivals :
    iter 145 579743506 = 1 ∧ iter 210 5217691553 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 579743506 ↔ P 5217691553 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 579743506 ≠ iter k 5217691553 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1965: u = 675 + 1965*1024 = 2012835, B = 1159393042, arrivals 146/154. -/
theorem cell9_arrivals :
    iter 146 1159393042 = 1 ∧ iter 154 10434537377 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1159393042 ↔ P 10434537377 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 153, value 2. -/
theorem cell9_meet : iter 153 1159393042 = iter 153 10434537377 := by
  decide +kernel
/-- Cell 10 at j = 1965: u = 163 + 1965*2048 = 4024483, B = 2318102290, arrivals 193/155. -/
theorem cell10_arrivals :
    iter 193 2318102290 = 1 ∧ iter 155 20862920609 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2318102290 ↔ P 20862920609 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 192, value 2. -/
theorem cell10_meet : iter 192 2318102290 = iter 192 20862920609 := by
  decide +kernel
/-- Cell 11 at j = 1965: u = 1187 + 1965*4096 = 8049827, B = 4636700434, arrivals 183/102. -/
theorem cell11_arrivals :
    iter 183 4636700434 = 1 ∧ iter 102 41730303905 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4636700434 ↔ P 41730303905 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4636700434 ≠ iter k 41730303905 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1965: u = 7331 + 1965*8192 = 16104611, B = 9276256018, arrivals 103/252. -/
theorem cell12_arrivals :
    iter 103 9276256018 = 1 ∧ iter 252 83486304161 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9276256018 ↔ P 83486304161 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9276256018 ≠ iter k 83486304161 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1965: u = 3235 + 1965*16384 = 32197795, B = 18545930002, arrivals 177/158. -/
theorem cell13_arrivals :
    iter 177 18545930002 = 1 ∧ iter 158 166913370017 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18545930002 ↔ P 166913370017 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 18545930002 ≠ iter k 166913370017 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1965: u = 11427 + 1965*32768 = 64400547, B = 37094715154, arrivals 178/113. -/
theorem cell14_arrivals :
    iter 178 37094715154 = 1 ∧ iter 113 333852436385 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37094715154 ↔ P 333852436385 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 37094715154 ≠ iter k 333852436385 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1965: u = 27811 + 1965*131072 = 257584291, B = 148368551698, arrivals 188/188. -/
theorem cell16_arrivals :
    iter 188 148368551698 = 1 ∧ iter 188 1335316965281 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148368551698 ↔ P 1335316965281 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 62, value 2207999. -/
theorem cell16_meet : iter 62 148368551698 = iter 62 1335316965281 := by
  decide +kernel
/-- Cell 17 at j = 1965: u = 224419 + 1965*262144 = 515337379, B = 296834330386, arrivals 162/162. -/
theorem cell17_arrivals :
    iter 162 296834330386 = 1 ∧ iter 162 2671508973473 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 296834330386 ↔ P 2671508973473 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 83, value 124382. -/
theorem cell17_meet : iter 83 296834330386 = iter 83 2671508973473 := by
  decide +kernel
/-- Cell 18 at j = 1965: u = 93347 + 1965*524288 = 1030319267, B = 593463897874, arrivals 182/247. -/
theorem cell18_arrivals :
    iter 182 593463897874 = 1 ∧ iter 247 5341175080865 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 593463897874 ↔ P 5341175080865 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 593463897874 ≠ iter k 5341175080865 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1965: u = 409824419 + 1965*452984832 = 890525019299, B = 512942411116306, arrivals 206/225. -/
theorem cell28_arrivals :
    iter 206 512942411116306 = 1 ∧ iter 225 4616481700046753 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 512942411116306 ↔ P 4616481700046753 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 512942411116306 ≠ iter k 4616481700046753 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 13 opposite-parity cells at j = 1965: [0, 1, 2, 4, 5, 6, 8, 11, 12, 13, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2263762 ≠ iter k 20373857 ∧
    iter k 4528018 ≠ iter k 40752161 ∧
    iter k 9058834 ≠ iter k 81529505 ∧
    iter k 36229906 ≠ iter k 326069153 ∧
    iter k 72439570 ≠ iter k 651956129 ∧
    iter k 144932626 ≠ iter k 1304393633 ∧
    iter k 579743506 ≠ iter k 5217691553 ∧
    iter k 4636700434 ≠ iter k 41730303905 ∧
    iter k 9276256018 ≠ iter k 83486304161 ∧
    iter k 18545930002 ≠ iter k 166913370017 ∧
    iter k 37094715154 ≠ iter k 333852436385 ∧
    iter k 593463897874 ≠ iter k 5341175080865 ∧
    iter k 512942411116306 ≠ iter k 4616481700046753 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1965
