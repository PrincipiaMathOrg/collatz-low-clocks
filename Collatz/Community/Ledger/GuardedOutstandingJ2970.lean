set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2970.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2970, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2970 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2970.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2970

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










/-- Cell 0 at j = 2970: u = 0 + 2970*2 = 5940, B = 3421522, arrivals 90/90. -/
theorem cell0_arrivals :
    iter 90 3421522 = 1 ∧ iter 90 30793697 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3421522 ↔ P 30793697 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 38, value 130205. -/
theorem cell0_meet : iter 38 3421522 = iter 38 30793697 := by
  decide +kernel
/-- Cell 1 at j = 2970: u = 1 + 2970*4 = 11881, B = 6843538, arrivals 91/61. -/
theorem cell1_arrivals :
    iter 91 6843538 = 1 ∧ iter 61 61591841 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6843538 ↔ P 61591841 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 90, value 2. -/
theorem cell1_meet : iter 90 6843538 = iter 90 61591841 := by
  decide +kernel
/-- Cell 2 at j = 2970: u = 7 + 2970*8 = 23767, B = 13689874, arrivals 81/165. -/
theorem cell2_arrivals :
    iter 81 13689874 = 1 ∧ iter 165 123208865 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13689874 ↔ P 123208865 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 164, value 2. -/
theorem cell2_meet : iter 164 13689874 = iter 164 123208865 := by
  decide +kernel
/-- Cell 3 at j = 2970: u = 11 + 2970*16 = 47531, B = 27377938, arrivals 120/185. -/
theorem cell3_arrivals :
    iter 120 27377938 = 1 ∧ iter 185 246401441 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27377938 ↔ P 246401441 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 27377938 ≠ iter k 246401441 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2970: u = 19 + 2970*32 = 95059, B = 54754066, arrivals 243/140. -/
theorem cell4_arrivals :
    iter 243 54754066 = 1 ∧ iter 140 492786593 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54754066 ↔ P 492786593 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 54754066 ≠ iter k 492786593 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2970: u = 3 + 2970*64 = 190083, B = 109487890, arrivals 149/160. -/
theorem cell5_arrivals :
    iter 149 109487890 = 1 ∧ iter 160 985391009 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109487890 ↔ P 985391009 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 109487890 ≠ iter k 985391009 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2970: u = 99 + 2970*128 = 380259, B = 219029266, arrivals 150/112. -/
theorem cell6_arrivals :
    iter 150 219029266 = 1 ∧ iter 112 1971263393 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 219029266 ↔ P 1971263393 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 149, value 2. -/
theorem cell6_meet : iter 149 219029266 = iter 149 1971263393 := by
  decide +kernel
/-- Cell 7 at j = 2970: u = 35 + 2970*256 = 760355, B = 437964562, arrivals 132/162. -/
theorem cell7_arrivals :
    iter 132 437964562 = 1 ∧ iter 162 3941681057 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 437964562 ↔ P 3941681057 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 161, value 2. -/
theorem cell7_meet : iter 161 437964562 = iter 161 3941681057 := by
  decide +kernel
/-- Cell 8 at j = 2970: u = 419 + 2970*512 = 1521059, B = 876130066, arrivals 133/133. -/
theorem cell8_arrivals :
    iter 133 876130066 = 1 ∧ iter 133 7885170593 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 876130066 ↔ P 7885170593 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 24, value 749320328. -/
theorem cell8_meet : iter 24 876130066 = iter 24 7885170593 := by
  decide +kernel
/-- Cell 9 at j = 2970: u = 675 + 2970*1024 = 3041955, B = 1752166162, arrivals 134/115. -/
theorem cell9_arrivals :
    iter 134 1752166162 = 1 ∧ iter 115 15769495457 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1752166162 ↔ P 15769495457 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1752166162 ≠ iter k 15769495457 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2970: u = 163 + 2970*2048 = 6082723, B = 3503648530, arrivals 219/165. -/
theorem cell10_arrivals :
    iter 219 3503648530 = 1 ∧ iter 165 31532836769 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3503648530 ↔ P 31532836769 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 218, value 2. -/
theorem cell10_meet : iter 218 3503648530 = iter 218 31532836769 := by
  decide +kernel
/-- Cell 11 at j = 2970: u = 1187 + 2970*4096 = 12166307, B = 7007792914, arrivals 101/239. -/
theorem cell11_arrivals :
    iter 101 7007792914 = 1 ∧ iter 239 63070136225 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7007792914 ↔ P 63070136225 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 238, value 2. -/
theorem cell11_meet : iter 238 7007792914 = iter 238 63070136225 := by
  decide +kernel
/-- Cell 12 at j = 2970: u = 7331 + 2970*8192 = 24337571, B = 14018440978, arrivals 121/213. -/
theorem cell12_arrivals :
    iter 121 14018440978 = 1 ∧ iter 213 126165968801 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14018440978 ↔ P 126165968801 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 212, value 2. -/
theorem cell12_meet : iter 212 14018440978 = iter 212 126165968801 := by
  decide +kernel
/-- Cell 13 at j = 2970: u = 3235 + 2970*16384 = 48663715, B = 28030299922, arrivals 222/222. -/
theorem cell13_arrivals :
    iter 222 28030299922 = 1 ∧ iter 222 252272699297 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28030299922 ↔ P 252272699297 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 54, value 106788476. -/
theorem cell13_meet : iter 54 28030299922 = iter 54 252272699297 := by
  decide +kernel
/-- Cell 14 at j = 2970: u = 11427 + 2970*32768 = 97332387, B = 56063454994, arrivals 104/139. -/
theorem cell14_arrivals :
    iter 104 56063454994 = 1 ∧ iter 139 504571094945 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56063454994 ↔ P 504571094945 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 56063454994 ≠ iter k 504571094945 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2970: u = 27811 + 2970*131072 = 389311651, B = 224243511058, arrivals 160/225. -/
theorem cell16_arrivals :
    iter 160 224243511058 = 1 ∧ iter 225 2018191599521 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 224243511058 ↔ P 2018191599521 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 224243511058 ≠ iter k 2018191599521 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2970: u = 224419 + 2970*262144 = 778792099, B = 448584249106, arrivals 142/218. -/
theorem cell17_arrivals :
    iter 142 448584249106 = 1 ∧ iter 218 4037258241953 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 448584249106 ↔ P 4037258241953 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 217, value 2. -/
theorem cell17_meet : iter 217 448584249106 = iter 217 4037258241953 := by
  decide +kernel
/-- Cell 18 at j = 2970: u = 93347 + 2970*524288 = 1557228707, B = 896963735314, arrivals 154/189. -/
theorem cell18_arrivals :
    iter 154 896963735314 = 1 ∧ iter 189 8072673617825 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 896963735314 ↔ P 8072673617825 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 896963735314 ≠ iter k 8072673617825 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2970: u = 409824419 + 2970*452984832 = 1345774775459, B = 775166270664466, arrivals 205/270. -/
theorem cell28_arrivals :
    iter 205 775166270664466 = 1 ∧ iter 270 6976496435980193 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 775166270664466 ↔ P 6976496435980193 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 775166270664466 ≠ iter k 6976496435980193 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 2970: [3, 4, 5, 9, 14, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 27377938 ≠ iter k 246401441 ∧
    iter k 54754066 ≠ iter k 492786593 ∧
    iter k 109487890 ≠ iter k 985391009 ∧
    iter k 1752166162 ≠ iter k 15769495457 ∧
    iter k 56063454994 ≠ iter k 504571094945 ∧
    iter k 224243511058 ≠ iter k 2018191599521 ∧
    iter k 896963735314 ≠ iter k 8072673617825 ∧
    iter k 775166270664466 ≠ iter k 6976496435980193 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2970
