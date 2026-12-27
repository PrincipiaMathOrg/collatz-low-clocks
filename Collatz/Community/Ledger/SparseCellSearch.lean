import Collatz.Community.Ledger.ShortcutBasics
import Collatz.Community.Ledger.SparseDigitPath
import Collatz.Community.Ledger.FitsCylinderSparse
/-!
# Exact two-clock search for sparse Fits cells

Formalization of n-ee51923d36. The price argument here works directly
with the inverse word intercept and exact Fits formula, independently
of the generic meeting bounds in the SparseCellPrice dry run.
-/

/-!
# Inverse shortcut words on ternary cells

A word records its length p, its number b of odd inverses, and its affine
constant A. The residue condition at a positive endpoint suffices for
every intervening inverse to be legal and positive.
-/

namespace CollatzConjecture.SparseCell

open Function

/-- Read the inverse branches starting at the endpoint. -/
inductive Word : ℕ → ℕ → ℕ → Prop
  | nil : Word 0 0 0
  | dbl {p b A : ℕ} : Word p b A → Word (p+1) b (2*A)
  | inv {p b A : ℕ} : Word p b A → Word (p+1) (b+1) (2*A+Nat.pow 3 b)

/-- The endpoint congruence alone certifies a positive replay of the word. -/
theorem Word.replay {p b A z : ℕ} (w : Word p b A) (pos : 0 < z)
    (h : 2^p*z ≡ A [MOD 3^b]) :
    ∃ y : ℕ, 0 < y ∧ 2^p*z = 3^b*y + A ∧ shortcutStep^[p] y = z ∧
      shortcutSlope p y = 3^b := by
  induction w with
  | nil => exact ⟨z,pos,by simp,rfl,by simp [shortcutSlope]⟩
  | @dbl p b A w ih =>
    rw [pow_succ',mul_assoc] at h
    have h₀ : 2^p*z ≡ A [MOD 3^b] :=
      Nat.ModEq.cancel_left_of_coprime ((show Nat.Coprime 3 2 by decide).pow_left b) h
    obtain ⟨x,hx,eq,run,slope⟩ := ih h₀
    refine ⟨2*x, by positivity, ?_, ?_, ?_⟩
    · rw [pow_succ',mul_assoc,eq]
      ring
    · rw [iterate_succ_apply,shortcutStep_two_mul,run]
    · rw [shortcutSlope,ite_eq_left (show Even (2*x) from even_two_mul x),
        shortcutStep_two_mul,slope,one_mul]
  | @inv p b A w ih =>
    rw [pow_succ' 2,mul_assoc,pow_succ 3] at h
    have h₀ : 2^p*z ≡ A [MOD 3^b] :=
      Nat.ModEq.cancel_left_of_coprime ((show Nat.Coprime 3 2 by decide).pow_left b)
        (Nat.modEq_add_modulus_iff.mp (h.of_mul_right 3))
    obtain ⟨x,hx,eq,run,slope⟩ := ih h₀
    rw [eq, show 2*(3^b*x+A) = 2*A+3^b*(2*x) by ring] at h
    have hm : 2*x ≡ 1 [MOD 3] := by
      apply Nat.ModEq.mul_left_cancel' (show 3^b ≠ 0 by positivity)
      rw [mul_one]
      exact Nat.ModEq.add_left_cancel' (2*A) h
    change 2*x % 3 = 1 % 3 at hm
    let y := (2*x-1)/3
    have hy : 2*x = 3*y+1 := by unfold y; omega
    have ho : ¬Even y := by rw [Nat.even_iff]; omega
    have step : shortcutStep y = x := by rw [shortcutStep_of_not_even ho]; omega
    refine ⟨y, by omega, ?_, ?_, ?_⟩
    · rw [pow_succ' 2,mul_assoc,eq,show 2*(3^b*x+A) = 3^b*(2*x)+2*A by ring,hy,pow_succ, show Nat.pow 3 b = 3^b from rfl]
      ring
    · rw [iterate_succ_apply,step,run]
    · rw [shortcutSlope,ite_eq_right ho,step,slope,pow_succ']

/-- Conversely, an actual segment determines an inverse word with the same
affine formula and shortcut slope. -/
theorem encode (p y : ℕ) :
    ∃ b A : ℕ, Word p b A ∧ 2^p*shortcutStep^[p] y = 3^b*y + A ∧
      shortcutSlope p y = 3^b := by
  induction p generalizing y with
  | zero => exact ⟨0,0,Word.nil,by simp,by simp [shortcutSlope]⟩
  | succ p ih =>
    obtain ⟨b,A,w,eq,slope⟩ := ih (shortcutStep y)
    by_cases he : Even y
    · refine ⟨b,2*A,w.dbl,?_,?_⟩
      · rw [iterate_succ_apply,pow_succ',mul_assoc,eq]
        calc
          2*(3^b*shortcutStep y+A) = 3^b*(2*shortcutStep y)+2*A := by ring
          _ = _ := by rw [two_mul_shortcutStep_of_mod_two_eq_zero (Nat.even_iff.mp he)]
      · rw [shortcutSlope,ite_eq_left he,slope,one_mul]
    · refine ⟨b+1,2*A+3^b,w.inv,?_,?_⟩
      · rw [iterate_succ_apply,pow_succ' 2,mul_assoc,eq]
        calc
          2*(3^b*shortcutStep y+A) = 3^b*(2*shortcutStep y)+2*A := by ring
          _ = _ := by
            rw [two_mul_shortcutStep_of_mod_two_eq_one (Nat.not_even_iff.mp he),pow_succ]
            ring
      · rw [shortcutSlope,ite_eq_right he,slope,pow_succ']

#print axioms Word.replay
#print axioms encode

end CollatzConjecture.SparseCell


namespace CollatzConjecture.SparseCell
open SparseReverseBlocks Function

def u (j : ℕ) := if j = 0 then 0 else if j = 1 then 1 else j-1
def upper (k : ℕ) := 9*buyer k-1

private theorem prefix_shape (k : ℕ) :
    upper k%2=1 ∧ shortcutStep (upper k)=134+1944*k ∧
    shortcutStep^[2] (upper k)=4*tower k-1 := by
  have form : upper k = 89+1296*k := by unfold upper buyer; omega
  have odd : upper k%2=1 := by rw [form]; omega
  have first : shortcutStep (upper k)=134+1944*k := by
    rw [shortcutStep_of_mod_two_eq_one odd,form]; omega
  refine ⟨odd,first,?_⟩
  change shortcutStep (shortcutStep (upper k)) = _
  rw [first,shortcutStep_of_mod_two_eq_zero (by omega)]
  unfold tower
  omega

private theorem shape {N k j : ℕ} (fit : Fits N k) (hj : j ≤ 4*N+100) :
    shortcutOddCount j (upper k)=u j ∧
    2^j*(shortcutStep^[j] (upper k)+1)=3^u j*(upper k+1)+
      (if j<2 then 0 else 2*3^(j-2)) := by
  obtain ⟨odd,first,second⟩ := prefix_shape k
  rcases j with _|_|d
  · exact ⟨rfl,by simp [u]⟩
  · refine ⟨?_,?_⟩
    · rw [shortcutOddCount_succ_mod,odd]; rfl
    · change 2*(shortcutStep (upper k)+1)=3*(upper k+1)+0
      rw [first]
      unfold upper buyer
      omega
  · have exp : d ≤ 4*N+100 := by omega
    have dvd : 2^d ∣ 4*tower k :=
      dvd_mul_of_dvd_right (dvd_trans (Nat.pow_dvd_pow 2 exp) fit.1) _
    obtain ⟨w,hw⟩ := dvd
    have pos : 0<w := by
      by_contra! h
      have : w=0 := by omega
      rw [this,mul_zero] at hw
      unfold tower at hw
      omega
    have even : shortcutStep (upper k)%2=0 := by rw [first]; omega
    have two : shortcutOddCount 2 (upper k)=1 := by
      rw [shortcutOddCount_succ_mod,shortcutOddCount_succ_mod,even,odd]
      rfl
    change shortcutOddCount (d+2) (upper k)=u (d+2) ∧ _
    have ud : u (d+2) = d+1 := by simp [u]
    constructor
    · rw [show d+2=2+d by omega,shortcutOddCount_iterate_add,two,second,hw,
        shortcutOddCount_two_pow_mul_sub_one d pos,show 2+d=d+2 by omega,ud]
      omega
    · change 2^(d+2)*(shortcutStep^[d+2] (upper k)+1)=3^u (d+2)*(upper k+1)+
          (if d+2<2 then 0 else 2*3^(d+2-2))
      rw [iterate_add_apply,second,hw,shortcutIterate_two_pow_mul_sub_one_add_one d pos,ud,
        ite_eq_right (by omega),Nat.add_sub_cancel,pow_add,pow_succ]
      have org : 4*(4*tower k) = 3*(upper k+1)+2 := by unfold tower upper buyer; omega
      calc
        _ = 3^d*(4*(2^d*w)) := by ring
        _ = _ := by rw [←hw,org]; ring

private theorem slope_le (j : ℕ) : 3^j ≤ 3*3^u j := by
  rcases j with _|_|j
  · decide
  · decide
  · simp [u,pow_succ']
private theorem bounds {N k P : ℕ} (fit : Fits N k)
    (budget : 9*196609*2^P ≤ 3^(N+4)) :
    P ≤ 2*(N+4) ∧ 196609*3^P < buyer k := by
  have hb : 2^P ≤ 2^(2*(N+4)) := by
    calc
      2^P ≤ 3^(N+4) := by omega
      _ ≤ 4^(N+4) := Nat.pow_le_pow_left (by decide) _
      _ = 2^(2*(N+4)) := by rw [pow_mul]; rfl
  have hP : P ≤ 2*(N+4) := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hb
  have hc : 3^P ≤ 2^(4*(N+4)) := by
    calc
      3^P ≤ 4^P := Nat.pow_le_pow_left (by decide) _
      _ = (2:ℕ)^(2*P) := by rw [pow_mul]; rfl
      _ ≤ 2^(4*(N+4)) := Nat.pow_le_pow_right (by decide) (by omega)
  have ht := fit.2.1
  unfold width tower at ht
  rw [show 4*N+100 = 4*(N+4)+84 by omega, pow_add] at ht
  norm_num at ht
  unfold buyer
  exact ⟨hP, by omega⟩

theorem rise {N k P j : ℕ} (fit : Fits N k) (budget : 9*196609*2^P ≤ 3^(N+4)) (hj : j ≤ P) :
    shortcutSlope j (upper k) = 3^u j ∧ 3^j ≤ 3*3^u j ∧ 196609*3^P < buyer k := by
  obtain ⟨cap,cost⟩ := bounds fit budget
  exact ⟨(shortcutSlope_eq_three_pow _ _).trans (congrArg _ (shape fit (by omega : j≤4*N+100)).1),
    slope_le _,cost⟩

theorem affine {N k P j : ℕ} (fit : Fits N k) (budget : 9*196609*2^P ≤ 3^(N+4)) (hj : j ≤ P) :
    2^j*(shortcutStep^[j] (upper k)+1) = 3^u j*(upper k+1) + (if j < 2 then 0 else 2*3^(j-2)) := by
  have cap := (bounds fit budget).1
  exact (shape fit (by omega : j≤4*N+100)).2

#print axioms rise
#print axioms affine
end CollatzConjecture.SparseCell


namespace CollatzConjecture.SparseCell
open SparseReverseBlocks SparseDigitPath Function

/-- The remaining trits pay for the doubles from the digit path. -/
private theorem offer_price {M d g : ℕ} (cost : 2*g ≤ 5*M+2)
    (room : 18*M+264 ≤ 7*(M+d)) :
    9*196609*2^(g+d) ≤ 3^(M+d) := by
  calc
    _ ≤ 2^21 * 2^(g+d) := Nat.mul_le_mul_right _ (by decide)
    _ = 2^(21+(g+d)) := (pow_add _ _ _).symm
    _ ≤ _ := by
      apply (Nat.pow_le_pow_iff_left (by decide : 12 ≠ 0)).mp
      rw [← pow_mul, ← pow_mul, Nat.mul_comm (M+d)]
      calc
        _ ≤ 2^(19*(M+d)) := Nat.pow_le_pow_right (by decide) (by omega)
        _ = (2^19)^(M+d) := pow_mul _ _ _
        _ ≤ (3^12)^(M+d) := Nat.pow_le_pow_left (by decide) _
        _ = _ := (pow_mul _ _ _).symm

/-- Choose a complete residue class of continuations that can be read by
an all-odd prefix. The extra factor 16 preserves the four fixed ternary digits. -/
private theorem offer_digit (g d z : ℕ) :
    ∃ t < 3^d, ∀ r : ℕ, 3^d ∣ z + 2^g*(16*(t + 3^d*r)) + 1 := by
  let f := 2^g * 16
  let D := 3^d
  have hf : 1 < f := by have h := Nat.two_pow_pos g; unfold f; omega
  have cop : Nat.Coprime f D :=
    (((show Nat.Coprime 2 3 by decide).pow_left g).mul_left (by decide : Nat.Coprime 16 3)).pow_right _
  let q := Nat.chineseRemainder cop 1 0
  have eq : 1 + f * (q.val/f) = q.val := by
    have h : q.val % f = 1 := (show q.val % f = 1 % f from q.property.1).trans (Nat.mod_eq_of_lt hf)
    simpa only [h] using Nat.mod_add_div q.val f
  let t := (q.val/f)*(z+1)
  have base : D ∣ z + 2^g*(16*t) + 1 := by
    rw [show z + 2^g*(16*t) + 1 = q.val * (z+1) by
      calc
        _ = (1+f*(q.val/f))*(z+1) := by unfold t f; ring
        _ = _ := by rw [eq]]
    exact dvd_mul_of_dvd_left (Nat.modEq_zero_iff_dvd.mp q.property.2) _
  refine ⟨t % D,Nat.mod_lt _ (by unfold D; positivity),fun r => ?_⟩
  have m : t % D + D*r ≡ t [MOD D] := by
    simpa using (Nat.mod_modEq t D).add
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right D r))
  have h := ((((m.mul_left 16).mul_left (2^g)).add_left z).add_right 1)
  exact (h.dvd_iff (dvd_refl D)).mpr base

private theorem offer_fits {m a d t : ℕ} (ha : a < 3^m) (ht : t < 3^d) :
    ∃ r : ℕ, Fits (m+d) (a+3^m*(t+3^d*r)) := by
  have small : a + 3^m*t < 3^(m+d) := by
    rw [pow_add]
    have h := Nat.mul_le_mul_left (3^m) ht
    rw [Nat.mul_succ] at h
    omega
  obtain ⟨r,hr⟩ := impose small (le_refl _)
  refine ⟨r,?_⟩
  have h := hr 0 (by simp)
  rw [mul_zero, add_zero, pow_add] at h
  convert h using 1
  ring

private theorem offer_prefix {d v : ℕ} (hd : 0 < d) (hv : 3^d ∣ v+1) :
    ∃ y : ℕ, 0 < y ∧ 3^d*y ≤ 2^d*v ∧ shortcutStep^[d] y = v := by
  obtain ⟨u,hu⟩ := hv
  have up : 0 < u := by
    by_contra! e
    rw [show u = 0 by omega, mul_zero] at hu
    omega
  have pow : 2 ≤ 2^d := Nat.le_self_pow (by omega) _
  have yp := Nat.le_mul_of_pos_right (2^d) up
  refine ⟨2^d*u-1,by omega,?_,?_⟩
  · have h : 3^d * (2^d*u-1) + 3^d = 2^d*v + 2^d := by
      calc
        _ = 3^d * (2^d*u-1+1) := by rw [mul_add, mul_one]
        _ = 2^d * (v+1) := by rw [Nat.sub_add_cancel (by omega),hu]; ring
        _ = _ := by rw [mul_add, mul_one]
    have := Nat.pow_le_pow_left (by decide : 2 ≤ 3) d
    omega
  · rw [shortcutIterate_two_pow_mul_sub_one, ← hu, Nat.add_sub_cancel]

private theorem offer_paid {M d g y v B : ℕ}
    (pre : 3^d*y ≤ 2^d*v) (suffix : 3^M*v ≤ 2^g*(9*B-1))
    (price : 9*196609*2^(g+d) ≤ 3^(M+d)) :
    196609*y ≤ B := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 3^(M+d))
  calc
    _ = 196609*3^M * (3^d*y) := by rw [pow_add]; ring
    _ ≤ 196609*3^M * (2^d*v) := Nat.mul_le_mul_left _ pre
    _ = 196609*2^d * (3^M*v) := by ring
    _ ≤ 196609*2^d * (2^g*(9*B-1)) := Nat.mul_le_mul_left _ suffix
    _ ≤ 196609*2^d * (2^g*(9*B)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    _ = 9*196609*2^(g+d)*B := by rw [pow_add]; ring
    _ ≤ _ := Nat.mul_le_mul_right B price

/-- A paid preimage exists in every ternary centre with room for the odd prefix. -/
theorem offer {N m a : ℕ} (ha : a < 3^m) (room : 18*(m+4)+264 ≤ 7*(N+4)) :
    ∃ k p y : ℕ, Fits N k ∧ k ≡ a [MOD 3^m] ∧ 9*196609*2^p ≤ 3^(N+4) ∧
      0 < y ∧ 196609*y ≤ buyer k ∧ shortcutStep^[p] y = 9*buyer k-1 := by
  let M := m+4
  let d := N-m
  let x := 89+1296*a
  have hd : 0 < d := by unfold d; omega
  have dn : m+d = N := by unfold d; omega
  have R : M+d = N+4 := by unfold M; omega
  have score_x : score x = 2 := by
    rw [score,show x%81 = 8 by unfold x; omega]
    decide
  obtain ⟨g,z,_,cost,bound,path⟩ := SparseDigitPath.read M x (by unfold x; omega)
  rw [score_x] at cost
  have price := offer_price (M:=M) (d:=d) (g:=g) (by omega) (by rw [R]; exact room)
  obtain ⟨t,ht,div⟩ := offer_digit g d z
  obtain ⟨r,fit⟩ := offer_fits ha ht
  rw [dn] at fit
  let w := t + 3^d*r
  let k := a + 3^m*w
  obtain ⟨y,yp,pre,run⟩ := offer_prefix hd (div r)
  have center : k ≡ a [MOD 3^m] := by
    simpa only [k,add_zero] using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (3^m) w)).add_left a
  have target : x+3^M*(16*w) = 9*buyer k-1 := by
    unfold x M buyer k
    rw [pow_add,show 3^4 = 81 by decide]
    rw [show 3^m*81*(16*w) = 1296*(3^m*w) by ring]
    omega
  refine ⟨k,g+d,y,fit,center,by rwa [← R],yp,?_,?_⟩
  · apply offer_paid pre _ price
    rw [← target, mul_add (3^M) z, mul_add (2^g) x]
    refine Nat.add_le_add bound (le_of_eq ?_)
    unfold w
    ring
  · rw [iterate_add_apply,run,path, target]

end CollatzConjecture.SparseCell


/-!
# First affordable prefix in the exact inverse-word search

Every successful word has a first affordable prefix on the same input.
It ends in an odd inverse. Its price failure one step earlier bounds
the number of free trits needed to test it.
-/

namespace CollatzConjecture.SparseCell
open SparseReverseBlocks Function
set_option maxHeartbeats 650000

def Bid (j p b : ℕ) : Prop := Nat.pow 2 j * Nat.pow 3 b ≥
  9*196609 * Nat.pow 2 p * Nat.pow 3 (u j)

theorem bid_iff (j p b : ℕ) :
    Bid j p b ↔ 2^j*3^b ≥ 9*196609*2^p*3^u j := Iff.rfl

inductive Pending (j : ℕ) : ℕ → ℕ → ℕ → Prop
  | nil : Pending j 0 0 0
  | dbl {p b A : ℕ} : Pending j p b A → Pending j (p+1) b (2*A)
  | inv {p b A : ℕ} : Pending j p b A → ¬Bid j (p+1) (b+1) →
      Pending j (p+1) (b+1) (2*A+Nat.pow 3 b)

inductive Stop (j : ℕ) : ℕ → ℕ → ℕ → Prop
  | win {p b A : ℕ} : Pending j p b A → Bid j (p+1) (b+1) →
      Stop j (p+1) (b+1) (2*A+Nat.pow 3 b)

variable {N P j p b A z k : ℕ}

theorem Pending.word (h : Pending j p b A) : Word p b A := by
  induction h with
  | nil => exact .nil
  | dbl _ ih => exact .dbl ih
  | inv _ _ ih => exact .inv ih

theorem Pending.loss (h : Pending j p b A) : ¬Bid j p b := by
  induction h with
  | nil =>
    have hu : j ≤ u j + 1 := by unfold u; split_ifs <;> omega
    have h2 : 2^j ≤ 3^j := Nat.pow_le_pow_left (by decide) _
    have h3 : 3^j ≤ 3^(u j + 1) := Nat.pow_le_pow_right (by decide) hu
    rw [pow_succ] at h3
    rw [bid_iff]
    simp only [pow_zero,mul_one]
    have : 0 < 3^u j := by positivity
    omega
  | @dbl p b A h ih =>
    simp only [bid_iff] at *
    rw [pow_succ, show 9*196609*(2^p*2)*3^u j=9*196609*2^p*3^u j*2 by ring]
    omega
  | inv _ no _ => exact no

theorem Stop.info (h : Stop j p b A) : Word p b A ∧ Bid j p b := by
  cases h with
  | win f e => exact ⟨.inv f.word,e⟩

theorem Stop.precision (h : Stop j p b A) (hp : p ≤ P)
    (budget : 9*196609*2^P ≤ 3^(N+4)) : b ≤ N+4+u j := by
  cases h with
  | @win r t B f e =>
    have no := f.loss
    simp only [bid_iff] at no
    have ht : 3^t < 3^(N+4+u j) := by
      rw [pow_add]
      calc
        _ ≤ 2^j * 3^t := Nat.le_mul_of_pos_left _ (by positivity)
        _ < 9*196609*2^r*3^u j := lt_of_not_ge no
        _ ≤ 9*196609*2^P*3^u j :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
        _ ≤ _ := Nat.mul_le_mul_right _ budget
    exact (pow_lt_pow_iff_right₀ (by decide : 1 < (3:ℕ))).mp ht

theorem Word.cut (w : Word p b A) (j : ℕ) (hz : 2^p*z ≡ A [MOD 3^b]) :
    Pending j p b A ∨ ∃ r t C, r ≤ p ∧ Stop j r t C ∧ 2^r*z ≡ C [MOD 3^t] := by
  induction w with
  | nil => exact .inl .nil
  | @dbl p b A w ih =>
    rw [pow_succ',mul_assoc] at hz
    have prev := Nat.ModEq.cancel_left_of_coprime ((show Nat.Coprime 3 2 by decide).pow_left b) hz
    rcases ih prev with h | ⟨r,t,C,hr,st,con⟩
    · exact .inl (.dbl h)
    · exact .inr ⟨r,t,C,by omega,st,con⟩
  | @inv p b A w ih =>
    have prev : 2^p*z ≡ A [MOD 3^b] := by
      rw [pow_succ' 2,mul_assoc,pow_succ 3] at hz
      exact Nat.ModEq.cancel_left_of_coprime ((show Nat.Coprime 3 2 by decide).pow_left b)
        (Nat.modEq_add_modulus_iff.mp (hz.of_mul_right 3))
    rcases ih prev with h | ⟨r,t,C,hr,st,con⟩
    · by_cases win : Bid j (p+1) (b+1)
      · exact .inr ⟨_,_,_,le_rfl,.win h win,hz⟩
      · exact .inl (.inv h win)
    · exact .inr ⟨r,t,C,by omega,st,con⟩

#print axioms Stop.precision
#print axioms Word.cut

/-- Affine numerator for the upper clock after the compulsory shift by 1. -/
def target (j k : ℕ) := 3^u j * (upper k + 1) + (if j < 2 then 0 else 2*3^(j-2))

def Test (j p b A k : ℕ) := 2^p * target j k ≡ 2^j*(A+2^p) [MOD 3^b]

theorem test_iff (fit : Fits N k) (budget : 9*196609*2^P ≤ 3^(N+4)) (hj : j ≤ P) :
    Test j p b A k ↔ 2^p * shortcutStep^[j] (upper k) ≡ A [MOD 3^b] := by
  unfold Test target
  rw [← affine fit budget hj,
    show 2^p*(2^j*(shortcutStep^[j] (upper k)+1)) =
      2^j*(2^p*shortcutStep^[j] (upper k)+2^p) by ring]
  constructor
  · intro h
    exact Nat.ModEq.add_right_cancel' _
      (Nat.ModEq.cancel_left_of_coprime (((show Nat.Coprime 3 2 by decide).pow_left b).pow_right j) h)
  · intro h
    exact (h.add_right _).mul_left _

private theorem scaled_trits {a b k r : ℕ} :
    3^a*k ≡ 3^a*r [MOD 3^b] ↔ k ≡ r [MOD 3^(b-a)] := by
  rcases le_total a b with h|h
  · have eq : 3^b = 3^a*3^(b-a) := by rw [← pow_add,Nat.add_sub_of_le h]
    rw [eq]
    exact ⟨Nat.ModEq.mul_left_cancel' (by positivity),Nat.ModEq.mul_left' _⟩
  · rw [Nat.sub_eq_zero_of_le h,pow_zero]
    have dv := Nat.pow_dvd_pow 3 h
    exact iff_of_true
      ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left dv k)).trans
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left dv r)).symm)
      (by unfold Nat.ModEq; omega)

private theorem target_normal (j k : ℕ) :
    target j k = target j 0 + 16*(3^(4+u j)*k) := by
  have form (r : ℕ) : upper r + 1 = 90+1296*r := by unfold upper buyer; omega
  unfold target
  rw [form,form,pow_add]
  ring

theorem cylinder {r : ℕ} (win : Test j p b A r) :
    Test j p b A k ↔ k ≡ r [MOD 3^(b-(4+u j))] := by
  have same : Test j p b A k ↔ 2^p*target j k ≡ 2^p*target j r [MOD 3^b] :=
    ⟨fun h => h.trans (Nat.ModEq.symm win), fun h => h.trans win⟩
  rw [same,target_normal j k,target_normal j r,← scaled_trits]
  have cp : Nat.Coprime (3^b) (2^p) := ((show Nat.Coprime 3 2 by decide).pow_left _).pow_right _
  have cs : Nat.Coprime (3^b) 16 := (show Nat.Coprime 3 16 by decide).pow_left _
  constructor
  · intro h
    exact Nat.ModEq.cancel_left_of_coprime cs (Nat.ModEq.add_left_cancel' _
      (Nat.ModEq.cancel_left_of_coprime cp h))
  · intro h
    exact ((h.mul_left 16).add_left _).mul_left _

theorem cylinder_in_cell {r a m : ℕ} (win : Test j p b A r) (hr : r ≡ a [MOD 3^m]) :
    k ≡ a [MOD 3^m] ∧ Test j p b A k ↔ k ≡ r [MOD 3^max m (b-(4+u j))] := by
  rw [cylinder win]
  rcases le_total m (b-(4+u j)) with le|le
  · rw [max_eq_right le]
    exact ⟨And.right,fun h => ⟨(h.of_dvd (Nat.pow_dvd_pow 3 le)).trans hr,h⟩⟩
  · rw [max_eq_left le]
    exact ⟨fun h => h.1.trans hr.symm,fun h => ⟨h.trans hr,h.of_dvd (Nat.pow_dvd_pow 3 le)⟩⟩

#print axioms test_iff
#print axioms cylinder_in_cell
end CollatzConjecture.SparseCell


/-!
# Both clock costs at all ternary addresses

Use the exact affine intercept of each inverse word to test the payment
on the actual buyer. Only the selected trit calculation involves k.
-/
namespace CollatzConjecture.SparseCell
open SparseReverseBlocks Function
set_option maxHeartbeats 850000

inductive Mode where
  | maximum
  | total

def cost (mode : Mode) (p j : ℕ) := match mode with
  | .maximum => max p j
  | .total => p+j

variable {mode : Mode} {p j b A k P N y : ℕ}

theorem cost_le (h : cost mode p j ≤ P) :
    p ≤ P ∧ j ≤ P ∧ ∀ r ≤ p, cost mode r j ≤ P := by
  refine ⟨?_,?_,fun r hr => ?_⟩ <;> cases mode <;> simp only [cost] at * <;> omega

theorem Word.intercept (w : Word p b A) :
    3^b ≤ A+2^p ∧ A+2^p ≤ 3^p := by
  induction w with
  | nil => simp
  | dbl _ ih => rw [pow_succ,pow_succ 3]; omega
  | @inv p b A _ ih => rw [pow_succ,pow_succ 2,pow_succ 3,show Nat.pow 3 b = 3^b from rfl]; omega

private theorem book (fit : Fits N k) (budget : 9*196609*2^P ≤ 3^(N+4))
    (hj : j ≤ P)
    (read : 2^p * shortcutStep^[j] (upper k) = 3^b*y + A) :
    2^j * (3^b*y+(A+2^p)) = 2^p * (9*buyer k*3^u j + (if j<2 then 0 else 2*3^(j-2))) := by
  have q := affine fit budget hj
  rw [show upper k+1=9*buyer k by unfold upper buyer; omega,mul_comm (3^u j)] at q
  rw [← q,← add_assoc (3^b*y),← read]
  ring

/-- No word costing less than j on its own clock can supply the payment.
Uses the closed-form height of the Fits rise and the word intercept. -/
theorem paid_word (fit : Fits N k) (budget : 9*196609*2^P ≤ 3^(N+4))
    (hp : p ≤ P) (hj : j ≤ P) (w : Word p b A)
    (read : 2^p * shortcutStep^[j] (upper k) = 3^b*y + A)
    (paid : 196609*y ≤ buyer k) : Bid j p b := by
  have hb : 0 < buyer k := by unfold buyer; omega
  obtain ⟨_,hu,big⟩ := rise fit budget hj
  obtain ⟨lo,hi⟩ := w.intercept
  have eq := book fit budget hj read
  have le : 2^p*(9*buyer k*3^u j) ≤ 2^j*(3^b*y+(A+2^p)) := by
    rw [eq]
    exact Nat.mul_le_mul_left _ (Nat.le_add_right ..)
  have jp : j ≤ p := by
    by_contra! pj
    have top : 3^b*y+(A+2^p) ≤ 3^p*buyer k := by
      have yl : y+1 ≤ buyer k := by unfold buyer at *; omega
      apply le_trans _ (Nat.mul_le_mul_left (3^p) yl)
      rw [mul_add,mul_one]
      exact Nat.add_le_add (Nat.mul_le_mul_right y (lo.trans hi)) hi
    have less : 2^j * 3^p ≤ 2^p * 3^j := by
      let d := j-p
      have hd : j = p+d := by unfold d; omega
      rw [hd,pow_add,pow_add]
      calc
        _ = 2^p*(2^d*3^p) := by ring
        _ ≤ 2^p*(3^d*3^p) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _))
        _ = _ := by ring
    have bad : 2^p*(9*buyer k*3^u j) ≤ 2^p*(3*3^u j*buyer k) := by
      calc
        _ ≤ _ := le
        _ ≤ _ := Nat.mul_le_mul_left _ top
        _ = (2^j * 3^p) * buyer k := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ less
        _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hu)
    have : 0 < 2^p * 3^u j * buyer k := by positivity
    linarith only [this,bad]
  have eqp : 2^p = 2^j*2^(p-j) := by rw [← pow_add, Nat.add_sub_of_le jp]
  rw [eqp,mul_assoc] at le
  have q := Nat.le_of_mul_le_mul_left le (by positivity)
  rw [← eqp] at q
  have small : 196609*(A+2^p) < buyer k :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (hi.trans (Nat.pow_le_pow_right (by decide) hp))) big
  have slope : 9*196609*2^(p-j)*3^u j ≤ 3^b := by
    by_contra! no
    have gap := Nat.mul_le_mul_right (buyer k) (Nat.succ_le_of_lt no)
    linarith only [Nat.mul_le_mul_left 196609 q, Nat.mul_le_mul_left (3^b) paid, gap, small]
  rw [bid_iff]
  rw [eqp]
  linarith only [Nat.mul_le_mul_left (2^j) slope]

theorem stopped_word (fit : Fits N k) (budget : 9*196609*2^P ≤ 3^(N+4))
    (hj : j ≤ P) (st : Stop j p b A) (test : Test j p b A k) :
    ∃ y, 0 < y ∧ 196609*y < buyer k ∧ shortcutStep^[p] y = shortcutStep^[j] (upper k) := by
  have pos : 0 < upper k := by unfold upper buyer; omega
  obtain ⟨w,bid⟩ := st.info
  obtain ⟨y,hy,read,run,_⟩ := w.replay (shortcutIterate_pos pos j)
    ((test_iff fit budget hj).mp test)
  refine ⟨y,hy,?_,run⟩
  have eq := book fit budget hj read
  have small : (if j < 2 then 0 else 2*3^(j-2)) ≤ 3^u j := by
    split
    · exact Nat.zero_le _
    · rw [show u j = j-2+1 by unfold u; split_ifs <;> omega, pow_succ]
      omega
  have ok := Nat.mul_le_mul_left (196609*2^p) small
  have shift := Nat.mul_le_mul_left (2^j * 196609) w.intercept.1
  simp only [bid_iff] at bid
  have strict : 0 < 2^j * 3^b := by positivity
  apply Nat.lt_of_mul_lt_mul_left (a := 2^j * 3^b)
  linarith only [congrArg (196609*·) eq,ok,shift,strict,bid,Nat.mul_le_mul_right (buyer k) bid]

def Pay (mode : Mode) (P k : ℕ) :=
  ∃ p j y, cost mode p j ≤ P ∧ 0 < y ∧ 196609*y ≤ buyer k ∧
    shortcutStep^[p] y = shortcutStep^[j] (upper k)

def Accept (mode : Mode) (P k : ℕ) :=
  ∃ p j b A, cost mode p j ≤ P ∧ Stop j p b A ∧ Test j p b A k

/-- Both the maximum of the two clocks and their sum have this same
finite search. Depth N occurs in the validity range only. -/
theorem exact_search (fit : Fits N k) (budget : 9*196609*2^P ≤ 3^(N+4)) :
    Pay mode P k ↔ Accept mode P k := by
  constructor
  · rintro ⟨p,j,y,cost,_,paid,meet⟩
    obtain ⟨hp,hj,mono⟩ := cost_le cost
    obtain ⟨b,A,w,read,_⟩ := encode p y
    rw [meet] at read
    have bid := paid_word fit budget hp hj w read paid
    have con : 2^p*shortcutStep^[j] (upper k) ≡ A [MOD 3^b] := by
      rw [read]
      simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (3^b) y)).add_right A
    obtain ⟨r,t,C,hr,st,co⟩ := (w.cut j con).resolve_left (fun h => h.loss bid)
    exact ⟨r,j,t,C,mono r hr,st,(test_iff fit budget hj).mpr co⟩
  · rintro ⟨p,j,b,A,cost,st,test⟩
    obtain ⟨y,hy,fee,hit⟩ := stopped_word fit budget (cost_le cost).2.1 st test
    exact ⟨p,j,y,cost,hy,fee.le,hit⟩

#print axioms exact_search

theorem same_trits {r : ℕ} (budget : 9*196609*2^P ≤ 3^(N+4))
    (eq : k ≡ r [MOD 3^N]) (h : Accept mode P r) : Accept mode P k := by
  obtain ⟨p,j,b,A,hc,st,win⟩ := h
  have hb := st.precision (cost_le hc).1 budget
  exact ⟨p,j,b,A,hc,st,(cylinder win).mpr (eq.of_dvd (Nat.pow_dvd_pow _ (by omega)))⟩

/-- The accepted classes stay the same at all larger binary depths. -/
theorem stable {r L : ℕ} (fit : Fits N k) (fit' : Fits L r) (larger : N ≤ L)
    (budget : 9*196609*2^P ≤ 3^(N+4)) (eq : k ≡ r [MOD 3^N]) :
    Pay mode P k ↔ Pay mode P r := by
  have more : 9*196609*2^P ≤ 3^(L+4) :=
    budget.trans (Nat.pow_le_pow_right (by decide) (by omega))
  rw [exact_search fit budget, exact_search fit' more]
  exact ⟨same_trits budget eq.symm,same_trits budget eq⟩

def InCell (mode : Mode) (N m a P : ℕ) : Prop :=
  ∃ k, Fits N k ∧ k ≡ a [MOD 3^m] ∧ Pay mode P k

theorem cell_search {m a : ℕ} (hm : m ≤ N) (budget : 9*196609*2^P ≤ 3^(N+4)) :
    InCell mode N m a P ↔ ∃ r < 3^N, r ≡ a [MOD 3^m] ∧ Accept mode P r := by
  constructor
  · rintro ⟨k,fit,cell,h⟩
    have hmod : k % 3^N ≡ k [MOD 3^N] := Nat.mod_modEq _ _
    exact ⟨_,Nat.mod_lt _ (by positivity),
      (hmod.of_dvd (Nat.pow_dvd_pow 3 hm)).trans cell,
      same_trits budget hmod ((exact_search fit budget).mp h)⟩
  · rintro ⟨r,hr,cell,h⟩
    obtain ⟨t,rep⟩ := impose hr (le_refl N)
    have fit := rep 0 (by positivity)
    simp only [mul_zero,add_zero] at fit
    have hmod : r + 3^N*t ≡ r [MOD 3^N] := by
      simpa only [add_zero] using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (3^N) t)).add_left r
    exact ⟨_,fit,(hmod.of_dvd (Nat.pow_dvd_pow 3 hm)).trans cell,
      (exact_search fit budget).mpr (same_trits budget hmod h)⟩

/-- There is no imposed horizon on the competing offers in the last
quantifier. An unrestricted minimum lies inside the tested range. -/
theorem minimum (mode : Mode) {m a : ℕ} (ha : a < 3^m)
    (room : 18*(m+4)+264 ≤ 7*(N+4)) :
    ∃ P, 9*196609*2^P ≤ 3^(N+4) ∧ InCell mode N m a P ∧
      (∃ r < 3^N, r ≡ a [MOD 3^m] ∧ Accept mode P r) ∧
      ∀ C, InCell mode N m a C → P ≤ C := by
  classical
  obtain ⟨k,p,y,fit,cell,cash,hy,fee,hit⟩ := offer ha room
  have h : InCell mode N m a p :=
    ⟨k,fit,cell,p,0,y,by cases mode <;> simp [cost],hy,fee,hit⟩
  have ex : ∃ C, InCell mode N m a C := ⟨p,h⟩
  have budget : 9*196609*2^(Nat.find ex) ≤ 3^(N+4) :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.find_min' ex h))).trans cash
  exact ⟨_,budget,Nat.find_spec ex,(cell_search (by omega) budget).mp (Nat.find_spec ex),
    fun _ => Nat.find_min' ex⟩

#print axioms stable
#print axioms minimum
end CollatzConjecture.SparseCell


/-! # Executable first-crossing trit test -/
namespace CollatzConjecture.SparseCell
open SparseReverseBlocks Function
set_option maxHeartbeats 700000

instance bidDec (j p b : ℕ) : Decidable (Bid j p b) := by unfold Bid; infer_instance
instance testDec (j p b A k : ℕ) : Decidable (Test j p b A k) := by
  unfold Test Nat.ModEq
  infer_instance

def unspent (j : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => [(0,0)]
  | p+1 => (unspent j p).flatMap fun v =>
    (v.1,2*v.2) :: (if Bid j (p+1) (v.1+1) then [] else [(v.1+1,2*v.2+3^v.1)])

def wins (j : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | p+1 => (unspent j p).flatMap fun v =>
    if Bid j (p+1) (v.1+1) then [(v.1+1,2*v.2+3^v.1)] else []

def search (mode : Mode) (P k : ℕ) : Bool :=
  (List.range (P+1)).any fun j =>
    (List.range (P+1)).any fun p =>
      decide (cost mode p j ≤ P) && (wins j p).any fun v => decide (Test j p v.1 v.2 k)

theorem pending_iff (j p b A : ℕ) : (b,A) ∈ unspent j p ↔ Pending j p b A := by
  induction p generalizing b A with
  | zero =>
    constructor
    · simp [unspent]
      rintro rfl rfl
      exact .nil
    · intro h; cases h; simp [unspent]
  | succ p ih =>
    rw [unspent,List.mem_flatMap]
    constructor
    · rintro ⟨⟨t,C⟩,h,hh⟩
      have pre := (ih t C).mp h
      rcases List.mem_cons.mp hh with e | e
      · cases e; exact .dbl pre
      · split at e
        · simp at e
        · rename_i no
          cases List.mem_singleton.mp e
          exact .inv pre no
    · intro h
      cases h with
      | dbl h => exact ⟨_,(ih _ _).mpr h,List.mem_cons.mpr (.inl rfl)⟩
      | inv h no =>
        refine ⟨_,(ih _ _).mpr h,List.mem_cons.mpr (.inr ?_)⟩
        simp [no]

theorem wins_iff (j p b A : ℕ) : (b,A) ∈ wins j p ↔ Stop j p b A := by
  cases p with
  | zero =>
    constructor
    · simp [wins]
    · intro h; cases h
  | succ p =>
    rw [wins,List.mem_flatMap]
    constructor
    · rintro ⟨⟨t,C⟩,h,hh⟩
      split at hh
      · rename_i yes
        cases List.mem_singleton.mp hh
        exact .win ((pending_iff j p t C).mp h) yes
      · simp at hh
    · intro h
      cases h with
      | win h yes =>
        refine ⟨_,(pending_iff _ _ _ _).mpr h,?_⟩
        simp [yes]

theorem search_iff (mode : Mode) (P k : ℕ) : search mode P k = true ↔ Accept mode P k := by
  simp only [search,List.any_eq_true,List.mem_range, Nat.lt_succ_iff, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨j,_,p,_,hc,⟨b,A⟩,hs,ht⟩
    exact ⟨p,j,b,A,hc,(wins_iff ..).mp hs,ht⟩
  · rintro ⟨p,j,b,A,hc,hs,ht⟩
    obtain ⟨hp,hj,_⟩ := cost_le hc
    exact ⟨j,hj,p,hp,hc,(b,A),(wins_iff ..).mpr hs,ht⟩

theorem search_exact {N k P : ℕ} (fit : Fits N k) (budget : 9*196609*2^P ≤ 3^(N+4))
    (mode : Mode) : search mode P k = true ↔ Pay mode P k :=
  (search_iff ..).trans (exact_search fit budget).symm

#print axioms search_exact
end CollatzConjecture.SparseCell

namespace CollatzConjecture.SparseCell
open SparseReverseBlocks Function
open OneFamilyChainEndToEnd (V label_iterate)
open TriplingOneFamilySparseRequests (Q)
open SparseReversePaid (Paid)
set_option maxHeartbeats 900000

/-- The two-clock hit yields the required label agreement at the
original interval price, using the established lower arm at time 81. -/
theorem Pay.label {mode : Mode} {k N C : ℕ} (h : Pay mode C k) (fit : Fits N k)
    {F : ℕ → Prop} (inv : ∀ n, F n ↔ F (shortcutStep n))
    (small : ∀ x, 0 < x → 196609*x ≤ buyer k → (F x ↔ F 1)) :
    Q F (buyer k) := by
  obtain ⟨p,j,y,_,hy,fee,hit⟩ := h
  obtain ⟨pos,low⟩ := SparseReverseClock.low fit
  have hi := label_iterate inv p y
  rw [hit] at hi
  have back := label_iterate inv j (upper k)
  exact (label_iterate inv 81 (buyer k)).trans ((small _ pos low.le).trans
    ((small y hy fee).symm.trans (hi.trans back.symm)))

/-- All accepted buyers are paid under the actual Below predicate. -/
theorem Pay.paid {mode : Mode} {k N C : ℕ} (h : Pay mode C k) (fit : Fits N k) :
    Paid (buyer k) := by
  have mem : TriplingMersenneSupport.S (buyer k) :=
    (FitsCylinderSparse.oorWitness_S
      (FitsCylinderSparse.fits_oorWitness (N:=N) (k:=k) fit)).2
  intro F inv below
  apply h.label fit inv
  intro x xp cash
  have price : V (buyer k) = buyer k := TriplingOneFamilySparseRequests.rank_at_sparse
    (fuel:=Nat.size) (rays:=TriplingMersenneSupport.paperRequests) mem
  exact TriplingOneFamilySparseRequests.interval OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds inv below xp (cash.trans_eq price.symm)

theorem accepted_paid {mode : Mode} {k N C : ℕ} (fit : Fits N k)
    (budget : 9*196609*2^C ≤ 3^(N+4)) (h : search mode C k = true) :
    Paid (buyer k) := ((search_exact fit budget mode).mp h).paid fit

theorem every_center {m a N : ℕ} (ha : a < 3^m) (room : 18*(m+4)+264 ≤ 7*(N+4)) :
    ∃ k, Fits N k ∧ k ≡ a [MOD 3^m] ∧ Paid (buyer k) := by
  obtain ⟨_,_,⟨k,hk,cell,pay⟩,_⟩ := minimum .total ha room
  exact ⟨k,hk,cell,pay.paid hk⟩

#print axioms Pay.paid
#print axioms accepted_paid
#print axioms every_center
end CollatzConjecture.SparseCell
