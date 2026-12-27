import Collatz.Community.Ledger.Row314DriftZeroLaps

/-! # Drift-zero fusions at every offset, all eleven shells, by a verified affine stepper

For `3h+2 = 2^L w`, `B = 82+288h`, write `L = Lb+11n` (`m = L mod 11`, `Lb = 14+((m-3) mod 11)`)
and `u = 2187^n w`. After the entry step and laps of 55 the `B` arm is `KB*u-55`; after `yhead`
and laps of 37 the `9B-1` arm is `KY*u-37`. For any `C`, write `u = 2^C R + u0`: both arms stay
affine in `R` for `m+C+4` resp. `e+C` more steps; `aiter` computes those maps (`aiter_spec`).
`gcheck` says they agree; then `B` and `9B-1` meet at clock `L+C+5` for EVERY `n` and `w` with
`2187^n w ≡ u0 mod 2^C` (`gfusion`). `Mm.Cell` (union over all offsets `C`) contains the
clock-5, c=6, c=7, c=9 and c=10 sibling families and all non-minimal offsets. -/

namespace CollatzConjecture.Row314DriftZeroAnyOffset
open Function

/-- One shortcut step on the affine form `a*R+b` (valid when `a` is even). -/
def astep (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.2 % 2 = 0 then (p.1 / 2, p.2 / 2) else (3 * p.1 / 2, (3 * p.2 + 1) / 2)

/-- `k` affine steps. -/
def aiter : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, p => p
  | k+1, p => aiter k (astep p)

/-- The coefficient stays even for `k` steps. -/
def aok : ℕ → ℕ × ℕ → Bool
  | 0, _ => true
  | k+1, p => decide (p.1 % 2 = 0) && aok k (astep p)

theorem astep_spec (a b R : ℕ) (ha : a % 2 = 0) :
    shortcutStep (a*R+b) = (astep (a, b)).1*R + (astep (a, b)).2 := by
  obtain ⟨a', rfl⟩ : ∃ a', a = 2*a' := ⟨a/2, by omega⟩
  unfold astep
  dsimp only
  by_cases hb : b % 2 = 0
  · rw [if_pos hb, show 2*a'/2 = a' by omega, show 2*a'*R = 2*(a'*R) by ring]
    generalize a'*R = X
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  · rw [if_neg hb, show 3*(2*a')/2 = 3*a' by omega, show 2*a'*R = 2*(a'*R) by ring,
      show 3*a'*R = 3*(a'*R) by ring]
    generalize a'*R = X
    simp only [shortcutStep, Nat.even_iff]; split <;> omega

theorem aiter_spec : ∀ (k : ℕ) (p : ℕ × ℕ) (R : ℕ), aok k p = true →
    shortcutStep^[k] (p.1*R+p.2) = (aiter k p).1*R + (aiter k p).2
  | 0, p, R, _ => by simp [aiter]
  | k+1, p, R, h => by
    simp only [aok, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [Function.iterate_succ_apply, astep_spec p.1 p.2 R h.1]
    exact aiter_spec k (astep p) R h.2

/-- The Bool test: `u` odd, both tails stay affine, and their affine maps agree. -/
def gcheck (KB KY tb ty C u : ℕ) : Bool :=
  decide (u % 2 = 1) && aok (C+tb) (KB*2^C, KB*u-55) && aok (C+ty) (KY*2^C, KY*u-37) &&
    decide (aiter (C+tb) (KB*2^C, KB*u-55) = aiter (C+ty) (KY*2^C, KY*u-37))

/-- Generic fusion for one shell, from its numeric data. -/
theorem gfusion (C96 a0 Km Cb KB KY Cy tb ty C n w : ℕ)
    (hB : ∀ X, 1 ≤ X → shortcutStep (C96*X-110) = Cb*X-55) (hCb : 2048^a0*Km = Cb)
    (hKB : 2187^a0*Km = KB) (hY : ∀ X, 1 ≤ X → 9*(C96*X-110)-1 = 524288*(Cy*X)-991)
    (hKY : 19683*Cy = KY) (hclk : tb+(11*a0+1) = ty+19) (hKm : 1 ≤ Km) (h55 : 55 ≤ KB)
    (h37 : 37 ≤ KY) (hCy : 1 ≤ Cy) (hc : gcheck KB KY tb ty C ((2187^n*w) % 2^C) = true) :
    shortcutStep^[C+ty+19+11*n] (C96*2048^n*w-110) =
      shortcutStep^[C+ty+19+11*n] (9*(C96*2048^n*w-110)-1) := by
  have hR : 2187^n*w = 2^C*((2187^n*w)/2^C) + (2187^n*w) % 2^C := (Nat.div_add_mod _ _).symm
  generalize (2187^n*w) % 2^C = u at hc hR
  generalize (2187^n*w)/2^C = R at hR
  unfold gcheck at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hodd, hokB⟩, hokY⟩, heq⟩ := hc
  have u1 : 1 ≤ u := by omega
  have hu55 : 55 ≤ KB*u := by nlinarith
  have hu37 : 37 ≤ KY*u := by nlinarith
  have pos : 0 < 2187^n*w := by omega
  have w1 : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with h0 | h0
    · subst h0; simp at pos
    · exact h0
  have p : 1 ≤ 2048^n*w := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
  have bside : shortcutStep^[C+ty+19+11*n] (C96*2048^n*w-110) =
      (aiter (C+tb) (KB*2^C, KB*u-55)).1*R + (aiter (C+tb) (KB*2^C, KB*u-55)).2 := by
    rw [show C+ty+19+11*n = (C+tb)+(11*(n+a0)+1) by omega,
      Function.iterate_add_apply shortcutStep (C+tb) (11*(n+a0)+1),
      Function.iterate_add_apply shortcutStep (11*(n+a0)) 1, Function.iterate_one,
      show C96*2048^n*w = C96*(2048^n*w) by ring, hB _ p,
      show Cb*(2048^n*w) = 2048^(n+a0)*(Km*w) by rw [← hCb]; ring,
      Row314DriftZeroLaps.laps55 _ _ (Nat.mul_pos hKm w1),
      show 2187^(n+a0)*(Km*w) = KB*(2187^n*w) by rw [← hKB]; ring, hR,
      show KB*(2^C*R+u)-55 = (KB*2^C)*R+(KB*u-55) by rw [mul_add, ← mul_assoc]; omega]
    exact aiter_spec (C+tb) (KB*2^C, KB*u-55) R hokB
  have yside : shortcutStep^[C+ty+19+11*n] (9*(C96*2048^n*w-110)-1) =
      (aiter (C+ty) (KY*2^C, KY*u-37)).1*R + (aiter (C+ty) (KY*2^C, KY*u-37)).2 := by
    rw [show C+ty+19+11*n = (C+ty)+(11*n+19) by omega,
      Function.iterate_add_apply shortcutStep (C+ty) (11*n+19),
      Function.iterate_add_apply shortcutStep (11*n) 19,
      show C96*2048^n*w = C96*(2048^n*w) by ring, hY _ p,
      Row314DriftZeroLaps.yhead _ (Nat.mul_pos hCy p),
      show 19683*(Cy*(2048^n*w)) = 2048^n*(KY*w) by rw [← hKY]; ring,
      Row314DriftZeroLaps.laps37 _ _ (Nat.mul_pos (by omega) w1),
      show 2187^n*(KY*w) = KY*(2187^n*w) by ring, hR,
      show KY*(2^C*R+u)-37 = (KY*2^C)*R+(KY*u-37) by rw [mul_add, ← mul_assoc]; omega]
    exact aiter_spec (C+ty) (KY*2^C, KY*u-37) R hokY
  rw [bside, yside, heq]

theorem gcaller_eq (Lb C96 : ℕ) (hC : C96 = 96*2^Lb) {n w h : ℕ}
    (eq : 3*h+2 = 2^(Lb+11*n)*w) : C96*2048^n*w-110 = 82+288*h := by
  have pw : 2^(Lb+11*n) = 2^Lb*2048^n := by rw [pow_add, pow_mul]; norm_num
  rw [pw] at eq
  rw [hC, show 96*2^Lb*2048^n*w = 96*(2^Lb*2048^n*w) by ring, ← eq]
  omega

/-- Drift-zero fusions of one shell at every offset `C`. -/
def gCell (KB KY tb ty Lb h : ℕ) : Prop :=
  ∃ C n w, gcheck KB KY tb ty C ((2187^n*w) % 2^C) = true ∧ 3*h+2 = 2^(Lb+11*n)*w

theorem ggoal (C96 a0 Km Cb KB KY Cy tb ty Lb : ℕ) (hC : C96 = 96*2^Lb)
    (hB : ∀ X, 1 ≤ X → shortcutStep (C96*X-110) = Cb*X-55) (hCb : 2048^a0*Km = Cb)
    (hKB : 2187^a0*Km = KB) (hY : ∀ X, 1 ≤ X → 9*(C96*X-110)-1 = 524288*(Cy*X)-991)
    (hKY : 19683*Cy = KY) (hclk : tb+(11*a0+1) = ty+19) (hKm : 1 ≤ Km) (h55 : 55 ≤ KB)
    (h37 : 37 ≤ KY) (hCy : 1 ≤ Cy) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ}
    (hit : gCell KB KY tb ty Lb h) : P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  obtain ⟨C, n, w, hc, eq⟩ := hit
  rw [← gcaller_eq Lb C96 hC eq,
    Row314DriftZeroLaps.labels inv (C+ty+19+11*n) (C96*2048^n*w-110),
    Row314DriftZeroLaps.labels inv (C+ty+19+11*n) (9*(C96*2048^n*w-110)-1),
    gfusion C96 a0 Km Cb KB KY Cy tb ty C n w hB hCb hKB hY hKY hclk hKm h55 h37 hCy hc]

namespace M0
/-- Shell `L ≡ 0 mod 11`, `L = 22+11n`; fusion at clock `L+C+5`. -/
def check : ℕ → ℕ → Bool := gcheck 229582512 136048896 4 8
def Cell : ℕ → Prop := gCell 229582512 136048896 4 8 22
theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) :=
  ggoal 402653184 2 48 201326592 229582512 136048896 6912 4 8 22 (by norm_num)
    (fun X hX => by simp only [shortcutStep, Nat.even_iff]; split <;> omega) (by norm_num)
    (by norm_num) (fun X hX => by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) inv hit
end M0

namespace M1
/-- Shell `L ≡ 1 mod 11`, `L = 23+11n`; fusion at clock `L+C+5`. -/
def check : ℕ → ℕ → Bool := gcheck 459165024 272097792 5 9
def Cell : ℕ → Prop := gCell 459165024 272097792 5 9 23
theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) :=
  ggoal 805306368 2 96 402653184 459165024 272097792 13824 5 9 23 (by norm_num)
    (fun X hX => by simp only [shortcutStep, Nat.even_iff]; split <;> omega) (by norm_num)
    (by norm_num) (fun X hX => by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) inv hit
end M1

namespace M2
/-- Shell `L ≡ 2 mod 11`, `L = 24+11n`; fusion at clock `L+C+5`. -/
def check : ℕ → ℕ → Bool := gcheck 918330048 544195584 6 10
def Cell : ℕ → Prop := gCell 918330048 544195584 6 10 24
theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) :=
  ggoal 1610612736 2 192 805306368 918330048 544195584 27648 6 10 24 (by norm_num)
    (fun X hX => by simp only [shortcutStep, Nat.even_iff]; split <;> omega) (by norm_num)
    (by norm_num) (fun X hX => by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) inv hit
end M2

namespace M3
/-- Shell `L ≡ 3 mod 11`, `L = 14+11n`; fusion at clock `L+C+5`. -/
def check : ℕ → ℕ → Bool := gcheck 839808 531441 7 0
def Cell : ℕ → Prop := gCell 839808 531441 7 0 14
theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) :=
  ggoal 1572864 1 384 786432 839808 531441 27 7 0 14 (by norm_num)
    (fun X hX => by simp only [shortcutStep, Nat.even_iff]; split <;> omega) (by norm_num)
    (by norm_num) (fun X hX => by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) inv hit
end M3

namespace M4
/-- Shell `L ≡ 4 mod 11`, `L = 15+11n`; fusion at clock `L+C+5`. -/
def check : ℕ → ℕ → Bool := gcheck 1679616 1062882 8 1
def Cell : ℕ → Prop := gCell 1679616 1062882 8 1 15
theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) :=
  ggoal 3145728 1 768 1572864 1679616 1062882 54 8 1 15 (by norm_num)
    (fun X hX => by simp only [shortcutStep, Nat.even_iff]; split <;> omega) (by norm_num)
    (by norm_num) (fun X hX => by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) inv hit
end M4

namespace M5
/-- Shell `L ≡ 5 mod 11`, `L = 16+11n`; fusion at clock `L+C+5`. -/
def check : ℕ → ℕ → Bool := gcheck 3359232 2125764 9 2
def Cell : ℕ → Prop := gCell 3359232 2125764 9 2 16
theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) :=
  ggoal 6291456 1 1536 3145728 3359232 2125764 108 9 2 16 (by norm_num)
    (fun X hX => by simp only [shortcutStep, Nat.even_iff]; split <;> omega) (by norm_num)
    (by norm_num) (fun X hX => by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) inv hit
end M5

namespace M6
/-- Shell `L ≡ 6 mod 11`, `L = 17+11n`; fusion at clock `L+C+5`. -/
def check : ℕ → ℕ → Bool := gcheck 6718464 4251528 10 3
def Cell : ℕ → Prop := gCell 6718464 4251528 10 3 17
theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) :=
  ggoal 12582912 1 3072 6291456 6718464 4251528 216 10 3 17 (by norm_num)
    (fun X hX => by simp only [shortcutStep, Nat.even_iff]; split <;> omega) (by norm_num)
    (by norm_num) (fun X hX => by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) inv hit
end M6

namespace M7
/-- Shell `L ≡ 7 mod 11`, `L = 18+11n`; fusion at clock `L+C+5`. -/
def check : ℕ → ℕ → Bool := gcheck 13436928 8503056 11 4
def Cell : ℕ → Prop := gCell 13436928 8503056 11 4 18
theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) :=
  ggoal 25165824 1 6144 12582912 13436928 8503056 432 11 4 18 (by norm_num)
    (fun X hX => by simp only [shortcutStep, Nat.even_iff]; split <;> omega) (by norm_num)
    (by norm_num) (fun X hX => by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) inv hit
end M7

namespace M8
/-- Shell `L ≡ 8 mod 11`, `L = 19+11n`; fusion at clock `L+C+5`. -/
def check : ℕ → ℕ → Bool := gcheck 26873856 17006112 12 5
def Cell : ℕ → Prop := gCell 26873856 17006112 12 5 19
theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) :=
  ggoal 50331648 1 12288 25165824 26873856 17006112 864 12 5 19 (by norm_num)
    (fun X hX => by simp only [shortcutStep, Nat.even_iff]; split <;> omega) (by norm_num)
    (by norm_num) (fun X hX => by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) inv hit
end M8

namespace M9
/-- Shell `L ≡ 9 mod 11`, `L = 20+11n`; fusion at clock `L+C+5`. -/
def check : ℕ → ℕ → Bool := gcheck 53747712 34012224 13 6
def Cell : ℕ → Prop := gCell 53747712 34012224 13 6 20
theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) :=
  ggoal 100663296 1 24576 50331648 53747712 34012224 1728 13 6 20 (by norm_num)
    (fun X hX => by simp only [shortcutStep, Nat.even_iff]; split <;> omega) (by norm_num)
    (by norm_num) (fun X hX => by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) inv hit
end M9

namespace M10
/-- Shell `L ≡ 10 mod 11`, `L = 21+11n`; fusion at clock `L+C+5`. -/
def check : ℕ → ℕ → Bool := gcheck 107495424 68024448 14 7
def Cell : ℕ → Prop := gCell 107495424 68024448 14 7 21
theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) :=
  ggoal 201326592 1 49152 100663296 107495424 68024448 3456 14 7 21 (by norm_num)
    (fun X hX => by simp only [shortcutStep, Nat.even_iff]; split <;> omega) (by norm_num)
    (by norm_num) (fun X hX => by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) inv hit
end M10

/-- Sanity: the known minimal classes pass the kernel check. -/
theorem known_classes :
    M9.check 10 895 = true ∧ M1.check 9 423 = true ∧ M5.check 9 287 = true ∧
    M10.check 9 323 = true ∧ M0.check 6 29 = true ∧ M7.check 7 51 = true ∧
    M8.check 7 3 = true ∧ M2.check 5 27 = true ∧ M6.check 5 1 = true := by decide

#print axioms M0.goal
#print axioms M3.goal
#print axioms known_classes
end CollatzConjecture.Row314DriftZeroAnyOffset
