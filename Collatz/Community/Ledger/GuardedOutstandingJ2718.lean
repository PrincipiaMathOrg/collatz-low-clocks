set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2718.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2718, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2718 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2718.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2718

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










/-- Cell 0 at j = 2718: u = 0 + 2718*2 = 5436, B = 3131218, arrivals 193/193. -/
theorem cell0_arrivals :
    iter 193 3131218 = 1 ∧ iter 193 28180961 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3131218 ↔ P 28180961 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 127, value 47. -/
theorem cell0_meet : iter 127 3131218 = iter 127 28180961 := by
  decide +kernel
/-- Cell 1 at j = 2718: u = 1 + 2718*4 = 10873, B = 6262930, arrivals 72/194. -/
theorem cell1_arrivals :
    iter 72 6262930 = 1 ∧ iter 194 56366369 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6262930 ↔ P 56366369 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 193, value 2. -/
theorem cell1_meet : iter 193 6262930 = iter 193 56366369 := by
  decide +kernel
/-- Cell 2 at j = 2718: u = 7 + 2718*8 = 21751, B = 12528658, arrivals 176/195. -/
theorem cell2_arrivals :
    iter 176 12528658 = 1 ∧ iter 195 112757921 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12528658 ↔ P 112757921 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12528658 ≠ iter k 112757921 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2718: u = 11 + 2718*16 = 43499, B = 25055506, arrivals 196/120. -/
theorem cell3_arrivals :
    iter 196 25055506 = 1 ∧ iter 120 225499553 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25055506 ↔ P 225499553 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 195, value 2. -/
theorem cell3_meet : iter 195 25055506 = iter 195 225499553 := by
  decide +kernel
/-- Cell 4 at j = 2718: u = 19 + 2718*32 = 86995, B = 50109202, arrivals 94/197. -/
theorem cell4_arrivals :
    iter 94 50109202 = 1 ∧ iter 197 450982817 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50109202 ↔ P 450982817 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 50109202 ≠ iter k 450982817 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2718: u = 3 + 2718*64 = 173955, B = 100198162, arrivals 122/125. -/
theorem cell5_arrivals :
    iter 122 100198162 = 1 ∧ iter 125 901783457 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100198162 ↔ P 901783457 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 100198162 ≠ iter k 901783457 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2718: u = 99 + 2718*128 = 348003, B = 200449810, arrivals 123/123. -/
theorem cell6_arrivals :
    iter 123 200449810 = 1 ∧ iter 123 1804048289 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 200449810 ↔ P 1804048289 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 36, value 10170704. -/
theorem cell6_meet : iter 36 200449810 = iter 36 1804048289 := by
  decide +kernel
/-- Cell 7 at j = 2718: u = 35 + 2718*256 = 695843, B = 400805650, arrivals 111/124. -/
theorem cell7_arrivals :
    iter 111 400805650 = 1 ∧ iter 124 3607250849 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 400805650 ↔ P 3607250849 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 400805650 ≠ iter k 3607250849 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2718: u = 419 + 2718*512 = 1392035, B = 801812242, arrivals 201/201. -/
theorem cell8_arrivals :
    iter 201 801812242 = 1 ∧ iter 201 7216310177 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 801812242 ↔ P 7216310177 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 90305732. -/
theorem cell8_meet : iter 19 801812242 = iter 19 7216310177 := by
  decide +kernel
/-- Cell 9 at j = 2718: u = 675 + 2718*1024 = 2783907, B = 1603530514, arrivals 202/156. -/
theorem cell9_arrivals :
    iter 202 1603530514 = 1 ∧ iter 156 14431774625 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1603530514 ↔ P 14431774625 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 201, value 2. -/
theorem cell9_meet : iter 201 1603530514 = iter 201 14431774625 := by
  decide +kernel
/-- Cell 10 at j = 2718: u = 163 + 2718*2048 = 5566627, B = 3206377234, arrivals 100/165. -/
theorem cell10_arrivals :
    iter 100 3206377234 = 1 ∧ iter 165 28857395105 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3206377234 ↔ P 28857395105 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3206377234 ≠ iter k 28857395105 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2718: u = 1187 + 2718*4096 = 11134115, B = 6413250322, arrivals 115/101. -/
theorem cell11_arrivals :
    iter 115 6413250322 = 1 ∧ iter 101 57719252897 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6413250322 ↔ P 57719252897 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 114, value 2. -/
theorem cell11_meet : iter 114 6413250322 = iter 114 57719252897 := by
  decide +kernel
/-- Cell 12 at j = 2718: u = 7331 + 2718*8192 = 22273187, B = 12829355794, arrivals 132/148. -/
theorem cell12_arrivals :
    iter 132 12829355794 = 1 ∧ iter 148 115464202145 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12829355794 ↔ P 115464202145 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 147, value 2. -/
theorem cell12_meet : iter 147 12829355794 = iter 147 115464202145 := by
  decide +kernel
/-- Cell 13 at j = 2718: u = 3235 + 2718*16384 = 44534947, B = 25652129554, arrivals 187/187. -/
theorem cell13_arrivals :
    iter 187 25652129554 = 1 ∧ iter 187 230869165985 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25652129554 ↔ P 230869165985 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 63, value 15460913. -/
theorem cell13_meet : iter 63 25652129554 = iter 63 230869165985 := by
  decide +kernel
/-- Cell 14 at j = 2718: u = 11427 + 2718*32768 = 89074851, B = 51307114258, arrivals 161/150. -/
theorem cell14_arrivals :
    iter 161 51307114258 = 1 ∧ iter 150 461764028321 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51307114258 ↔ P 461764028321 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 51307114258 ≠ iter k 461764028321 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2718: u = 27811 + 2718*131072 = 356281507, B = 205218148114, arrivals 144/190. -/
theorem cell16_arrivals :
    iter 144 205218148114 = 1 ∧ iter 190 1846963333025 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 205218148114 ↔ P 1846963333025 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 189, value 2. -/
theorem cell16_meet : iter 189 205218148114 = iter 189 1846963333025 := by
  decide +kernel
/-- Cell 17 at j = 2718: u = 224419 + 2718*262144 = 712731811, B = 410533523218, arrivals 134/153. -/
theorem cell17_arrivals :
    iter 134 410533523218 = 1 ∧ iter 153 3694801708961 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 410533523218 ↔ P 3694801708961 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 410533523218 ≠ iter k 3694801708961 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2718: u = 93347 + 2718*524288 = 1425108131, B = 820862283538, arrivals 192/192. -/
theorem cell18_arrivals :
    iter 192 820862283538 = 1 ∧ iter 192 7387760551841 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 820862283538 ↔ P 7387760551841 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 162, value 1682. -/
theorem cell18_meet : iter 162 820862283538 = iter 162 7387760551841 := by
  decide +kernel
/-- Cell 28 at j = 2718: u = 409824419 + 2718*452984832 = 1231622597795, B = 709414616330002, arrivals 216/200. -/
theorem cell28_arrivals :
    iter 216 709414616330002 = 1 ∧ iter 200 6384731546970017 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 709414616330002 ↔ P 6384731546970017 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 215, value 2. -/
theorem cell28_meet : iter 215 709414616330002 = iter 215 6384731546970017 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2718: [2, 4, 5, 7, 10, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 12528658 ≠ iter k 112757921 ∧
    iter k 50109202 ≠ iter k 450982817 ∧
    iter k 100198162 ≠ iter k 901783457 ∧
    iter k 400805650 ≠ iter k 3607250849 ∧
    iter k 3206377234 ≠ iter k 28857395105 ∧
    iter k 51307114258 ≠ iter k 461764028321 ∧
    iter k 410533523218 ≠ iter k 3694801708961 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell10_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2718
