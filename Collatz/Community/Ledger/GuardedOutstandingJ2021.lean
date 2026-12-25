set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2021.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2021, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2021 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2021.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2021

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










/-- Cell 0 at j = 2021: u = 0 + 2021*2 = 4042, B = 2328274, arrivals 88/61. -/
theorem cell0_arrivals :
    iter 88 2328274 = 1 ∧ iter 61 20954465 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2328274 ↔ P 20954465 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2328274 ≠ iter k 20954465 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2021: u = 1 + 2021*4 = 8085, B = 4657042, arrivals 211/192. -/
theorem cell1_arrivals :
    iter 211 4657042 = 1 ∧ iter 192 41913377 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4657042 ↔ P 41913377 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4657042 ≠ iter k 41913377 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2021: u = 7 + 2021*8 = 16175, B = 9316882, arrivals 166/128. -/
theorem cell2_arrivals :
    iter 166 9316882 = 1 ∧ iter 128 83851937 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9316882 ↔ P 83851937 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 165, value 2. -/
theorem cell2_meet : iter 165 9316882 = iter 165 83851937 := by
  decide +kernel
/-- Cell 3 at j = 2021: u = 11 + 2021*16 = 32347, B = 18631954, arrivals 213/129. -/
theorem cell3_arrivals :
    iter 213 18631954 = 1 ∧ iter 129 167687585 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18631954 ↔ P 167687585 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 212, value 2. -/
theorem cell3_meet : iter 212 18631954 = iter 212 167687585 := by
  decide +kernel
/-- Cell 4 at j = 2021: u = 19 + 2021*32 = 64691, B = 37262098, arrivals 195/149. -/
theorem cell4_arrivals :
    iter 195 37262098 = 1 ∧ iter 149 335358881 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37262098 ↔ P 335358881 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 194, value 2. -/
theorem cell4_meet : iter 194 37262098 = iter 194 335358881 := by
  decide +kernel
/-- Cell 5 at j = 2021: u = 3 + 2021*64 = 129347, B = 74503954, arrivals 169/169. -/
theorem cell5_arrivals :
    iter 169 74503954 = 1 ∧ iter 169 670535585 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74503954 ↔ P 670535585 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 32, value 6720509. -/
theorem cell5_meet : iter 32 74503954 = iter 32 670535585 := by
  decide +kernel
/-- Cell 6 at j = 2021: u = 99 + 2021*128 = 258787, B = 149061394, arrivals 216/216. -/
theorem cell6_arrivals :
    iter 216 149061394 = 1 ∧ iter 216 1341552545 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149061394 ↔ P 1341552545 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 27, value 5311937. -/
theorem cell6_meet : iter 27 149061394 = iter 27 1341552545 := by
  decide +kernel
/-- Cell 7 at j = 2021: u = 35 + 2021*256 = 517411, B = 298028818, arrivals 79/95. -/
theorem cell7_arrivals :
    iter 79 298028818 = 1 ∧ iter 95 2682259361 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 298028818 ↔ P 2682259361 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 94, value 2. -/
theorem cell7_meet : iter 94 298028818 = iter 94 2682259361 := by
  decide +kernel
/-- Cell 8 at j = 2021: u = 419 + 2021*512 = 1035171, B = 596258578, arrivals 115/115. -/
theorem cell8_arrivals :
    iter 115 596258578 = 1 ∧ iter 115 5366327201 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 596258578 ↔ P 5366327201 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 27, value 21248210. -/
theorem cell8_meet : iter 27 596258578 = iter 27 5366327201 := by
  decide +kernel
/-- Cell 9 at j = 2021: u = 675 + 2021*1024 = 2070179, B = 1192423186, arrivals 173/173. -/
theorem cell9_arrivals :
    iter 173 1192423186 = 1 ∧ iter 173 10731808673 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1192423186 ↔ P 10731808673 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 25, value 18885809. -/
theorem cell9_meet : iter 25 1192423186 = iter 25 10731808673 := by
  decide +kernel
/-- Cell 10 at j = 2021: u = 163 + 2021*2048 = 4139171, B = 2384162578, arrivals 220/220. -/
theorem cell10_arrivals :
    iter 220 2384162578 = 1 ∧ iter 220 21457463201 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2384162578 ↔ P 21457463201 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 105, value 92279. -/
theorem cell10_meet : iter 105 2384162578 = iter 105 21457463201 := by
  decide +kernel
/-- Cell 11 at j = 2021: u = 1187 + 2021*4096 = 8279203, B = 4768821010, arrivals 281/281. -/
theorem cell11_arrivals :
    iter 281 4768821010 = 1 ∧ iter 281 42919389089 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4768821010 ↔ P 42919389089 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 29, value 42485303. -/
theorem cell11_meet : iter 29 4768821010 = iter 29 42919389089 := by
  decide +kernel
/-- Cell 12 at j = 2021: u = 7331 + 2021*8192 = 16563363, B = 9540497170, arrivals 84/298. -/
theorem cell12_arrivals :
    iter 84 9540497170 = 1 ∧ iter 298 85864474529 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9540497170 ↔ P 85864474529 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 297, value 2. -/
theorem cell12_meet : iter 297 9540497170 = iter 297 85864474529 := by
  decide +kernel
/-- Cell 13 at j = 2021: u = 3235 + 2021*16384 = 33115299, B = 19074412306, arrivals 120/204. -/
theorem cell13_arrivals :
    iter 120 19074412306 = 1 ∧ iter 204 171669710753 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19074412306 ↔ P 171669710753 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 203, value 2. -/
theorem cell13_meet : iter 203 19074412306 = iter 203 171669710753 := by
  decide +kernel
/-- Cell 14 at j = 2021: u = 11427 + 2021*32768 = 66235555, B = 38151679762, arrivals 232/205. -/
theorem cell14_arrivals :
    iter 232 38151679762 = 1 ∧ iter 205 343365117857 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38151679762 ↔ P 343365117857 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 38151679762 ≠ iter k 343365117857 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2021: u = 27811 + 2021*131072 = 264924323, B = 152596410130, arrivals 123/123. -/
theorem cell16_arrivals :
    iter 123 152596410130 = 1 ∧ iter 123 1373367691169 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152596410130 ↔ P 1373367691169 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 43, value 20163149. -/
theorem cell16_meet : iter 43 152596410130 = iter 43 1373367691169 := by
  decide +kernel
/-- Cell 17 at j = 2021: u = 224419 + 2021*262144 = 530017443, B = 305290047250, arrivals 124/227. -/
theorem cell17_arrivals :
    iter 124 305290047250 = 1 ∧ iter 227 2747610425249 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 305290047250 ↔ P 2747610425249 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 305290047250 ≠ iter k 2747610425249 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2021: u = 93347 + 2021*524288 = 1059679395, B = 610375331602, arrivals 90/190. -/
theorem cell18_arrivals :
    iter 90 610375331602 = 1 ∧ iter 190 5493377984417 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 610375331602 ↔ P 5493377984417 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 189, value 2. -/
theorem cell18_meet : iter 189 610375331602 = iter 189 5493377984417 := by
  decide +kernel
/-- Cell 28 at j = 2021: u = 409824419 + 2021*452984832 = 915892169891, B = 527553889857298, arrivals 225/225. -/
theorem cell28_arrivals :
    iter 225 527553889857298 = 1 ∧ iter 225 4747985008715681 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 527553889857298 ↔ P 4747985008715681 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 152, value 4552886. -/
theorem cell28_meet : iter 152 527553889857298 = iter 152 4747985008715681 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2021: [0, 1, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2328274 ≠ iter k 20954465 ∧
    iter k 4657042 ≠ iter k 41913377 ∧
    iter k 38151679762 ≠ iter k 343365117857 ∧
    iter k 305290047250 ≠ iter k 2747610425249 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2021
