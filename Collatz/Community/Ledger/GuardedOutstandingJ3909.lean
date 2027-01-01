set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3909.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3909, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3909 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3909.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3909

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










/-- Cell 0 at j = 3909: u = 0 + 3909*2 = 7818, B = 4503250, arrivals 92/65. -/
theorem cell0_arrivals :
    iter 92 4503250 = 1 ∧ iter 65 40529249 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4503250 ↔ P 40529249 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4503250 ≠ iter k 40529249 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3909: u = 1 + 3909*4 = 15637, B = 9006994, arrivals 66/166. -/
theorem cell1_arrivals :
    iter 66 9006994 = 1 ∧ iter 166 81062945 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9006994 ↔ P 81062945 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 165, value 2. -/
theorem cell1_meet : iter 165 9006994 = iter 165 81062945 := by
  decide +kernel
/-- Cell 2 at j = 3909: u = 7 + 3909*8 = 31279, B = 18016786, arrivals 129/243. -/
theorem cell2_arrivals :
    iter 129 18016786 = 1 ∧ iter 243 162151073 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18016786 ↔ P 162151073 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 242, value 2. -/
theorem cell2_meet : iter 242 18016786 = iter 242 162151073 := by
  decide +kernel
/-- Cell 3 at j = 3909: u = 11 + 3909*16 = 62555, B = 36031762, arrivals 168/79. -/
theorem cell3_arrivals :
    iter 168 36031762 = 1 ∧ iter 79 324285857 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36031762 ↔ P 324285857 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 36031762 ≠ iter k 324285857 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3909: u = 19 + 3909*32 = 125107, B = 72061714, arrivals 96/196. -/
theorem cell4_arrivals :
    iter 96 72061714 = 1 ∧ iter 196 648555425 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72061714 ↔ P 648555425 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 195, value 2. -/
theorem cell4_meet : iter 195 72061714 = iter 195 648555425 := by
  decide +kernel
/-- Cell 5 at j = 3909: u = 3 + 3909*64 = 250179, B = 144103186, arrivals 81/170. -/
theorem cell5_arrivals :
    iter 81 144103186 = 1 ∧ iter 170 1296928673 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144103186 ↔ P 1296928673 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 144103186 ≠ iter k 1296928673 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3909: u = 99 + 3909*128 = 500451, B = 288259858, arrivals 190/190. -/
theorem cell6_arrivals :
    iter 190 288259858 = 1 ∧ iter 190 2594338721 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 288259858 ↔ P 2594338721 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 184, value 20. -/
theorem cell6_meet : iter 184 288259858 = iter 184 2594338721 := by
  decide +kernel
/-- Cell 7 at j = 3909: u = 35 + 3909*256 = 1000739, B = 576425746, arrivals 137/172. -/
theorem cell7_arrivals :
    iter 137 576425746 = 1 ∧ iter 172 5187831713 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 576425746 ↔ P 5187831713 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 576425746 ≠ iter k 5187831713 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3909: u = 419 + 3909*512 = 2001827, B = 1153052434, arrivals 192/200. -/
theorem cell8_arrivals :
    iter 192 1153052434 = 1 ∧ iter 200 10377471905 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1153052434 ↔ P 10377471905 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 199, value 2. -/
theorem cell8_meet : iter 199 1153052434 = iter 199 10377471905 := by
  decide +kernel
/-- Cell 9 at j = 3909: u = 675 + 3909*1024 = 4003491, B = 2306010898, arrivals 212/174. -/
theorem cell9_arrivals :
    iter 212 2306010898 = 1 ∧ iter 174 20754098081 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2306010898 ↔ P 20754098081 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 211, value 2. -/
theorem cell9_meet : iter 211 2306010898 = iter 211 20754098081 := by
  decide +kernel
/-- Cell 10 at j = 3909: u = 163 + 3909*2048 = 8005795, B = 4611338002, arrivals 118/156. -/
theorem cell10_arrivals :
    iter 118 4611338002 = 1 ∧ iter 156 41502042017 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4611338002 ↔ P 41502042017 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 155, value 2. -/
theorem cell10_meet : iter 155 4611338002 = iter 155 41502042017 := by
  decide +kernel
/-- Cell 11 at j = 3909: u = 1187 + 3909*4096 = 16012451, B = 9223171858, arrivals 203/214. -/
theorem cell11_arrivals :
    iter 203 9223171858 = 1 ∧ iter 214 83008546721 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9223171858 ↔ P 83008546721 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9223171858 ≠ iter k 83008546721 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3909: u = 7331 + 3909*8192 = 32029859, B = 18449198866, arrivals 204/196. -/
theorem cell12_arrivals :
    iter 204 18449198866 = 1 ∧ iter 196 166042789793 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18449198866 ↔ P 166042789793 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 203, value 2. -/
theorem cell12_meet : iter 203 18449198866 = iter 203 166042789793 := by
  decide +kernel
/-- Cell 13 at j = 3909: u = 3235 + 3909*16384 = 64048291, B = 36891815698, arrivals 173/173. -/
theorem cell13_arrivals :
    iter 173 36891815698 = 1 ∧ iter 173 332026341281 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36891815698 ↔ P 332026341281 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 62, value 4941164. -/
theorem cell13_meet : iter 62 36891815698 = iter 62 332026341281 := by
  decide +kernel
/-- Cell 14 at j = 3909: u = 11427 + 3909*32768 = 128101539, B = 73786486546, arrivals 125/179. -/
theorem cell14_arrivals :
    iter 125 73786486546 = 1 ∧ iter 179 664078378913 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73786486546 ↔ P 664078378913 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 178, value 2. -/
theorem cell14_meet : iter 178 73786486546 = iter 178 664078378913 := by
  decide +kernel
/-- Cell 16 at j = 3909: u = 27811 + 3909*131072 = 512388259, B = 295135637266, arrivals 176/124. -/
theorem cell16_arrivals :
    iter 176 295135637266 = 1 ∧ iter 124 2656220735393 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 295135637266 ↔ P 2656220735393 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 175, value 2. -/
theorem cell16_meet : iter 175 295135637266 = iter 175 2656220735393 := by
  decide +kernel
/-- Cell 17 at j = 3909: u = 224419 + 3909*262144 = 1024945315, B = 590368501522, arrivals 82/209. -/
theorem cell17_arrivals :
    iter 82 590368501522 = 1 ∧ iter 209 5313316513697 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 590368501522 ↔ P 5313316513697 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 590368501522 ≠ iter k 5313316513697 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3909: u = 93347 + 3909*524288 = 2049535139, B = 1180532240146, arrivals 202/210. -/
theorem cell18_arrivals :
    iter 202 1180532240146 = 1 ∧ iter 210 10624790161313 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1180532240146 ↔ P 10624790161313 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 209, value 2. -/
theorem cell18_meet : iter 209 1180532240146 = iter 209 10624790161313 := by
  decide +kernel
/-- Cell 28 at j = 3909: u = 409824419 + 3909*452984832 = 1771127532707, B = 1020169458839314, arrivals 272/264. -/
theorem cell28_arrivals :
    iter 272 1020169458839314 = 1 ∧ iter 264 9181525129553825 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1020169458839314 ↔ P 9181525129553825 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 271, value 2. -/
theorem cell28_meet : iter 271 1020169458839314 = iter 271 9181525129553825 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3909: [0, 3, 5, 7, 11, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4503250 ≠ iter k 40529249 ∧
    iter k 36031762 ≠ iter k 324285857 ∧
    iter k 144103186 ≠ iter k 1296928673 ∧
    iter k 576425746 ≠ iter k 5187831713 ∧
    iter k 9223171858 ≠ iter k 83008546721 ∧
    iter k 590368501522 ≠ iter k 5313316513697 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell5_never_meet k, cell7_never_meet k, cell11_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3909
