/-! Simultaneous predecessor identities + orbit-monotone obstruction
(lean-584f34a3b4a1), after think-119e3ae55384 / n-658edd46e5.

Plain significance: verification/formalization, not a new mechanism.
The predecessor helpers for 118/253/82/163 orbit-reach their target
forms in 2-5 shortcut steps for every k.  Hence any weight W
nonincreasing along shortcut edges has W(target) <= W(helper): no
strict predecessor payment, and no sequential class-by-class
discount ordering for {118,226} fed by 253/163/82.  This does not
prove no simultaneous rank exists; a non-predecessor mechanism or
non-orbit-monotone rank with full replay remains.  No class closed,
no callback discharged by this file alone.  Census counts are
explicit enumeration hypotheses. -/

namespace HeightTwoPredecessorObstruction

def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def iter : Nat -> Nat -> Nat
  | 0, x => x
  | n + 1, x => iter n (T x)


theorem pred253_to118_step0 (k : Nat) :
    T (384157 + 384000 * k) = 576236 + 576000 * k := by
  unfold T
  have h : (384157 + 384000 * k) % 2 ≠ 0 := by omega
  rw [ite_eq_right h]; omega

theorem pred253_to118_step1 (k : Nat) :
    T (576236 + 576000 * k) = 288118 + 288000 * k := by
  unfold T
  have h : (576236 + 576000 * k) % 2 = 0 := by omega
  rw [ite_eq_left h]; omega

theorem pred253_to118 (k : Nat) :
    iter 2 (384157 + 384000 * k) = 288118 + 288000 * k := by
  show T (T (384157 + 384000 * k)) = 288118 + 288000 * k
  rw [pred253_to118_step0, pred253_to118_step1]

theorem pred145_to253_step0 (k : Nat) :
    T (384337 + 384000 * k) = 576506 + 576000 * k := by
  unfold T
  have h : (384337 + 384000 * k) % 2 ≠ 0 := by omega
  rw [ite_eq_right h]; omega

theorem pred145_to253_step1 (k : Nat) :
    T (576506 + 576000 * k) = 288253 + 288000 * k := by
  unfold T
  have h : (576506 + 576000 * k) % 2 = 0 := by omega
  rw [ite_eq_left h]; omega

theorem pred145_to253 (k : Nat) :
    iter 2 (384337 + 384000 * k) = 288253 + 288000 * k := by
  show T (T (384337 + 384000 * k)) = 288253 + 288000 * k
  rw [pred145_to253_step0, pred145_to253_step1]

theorem pred145_to118_step0 (k : Nat) :
    T (512209 + 512000 * k) = 768314 + 768000 * k := by
  unfold T
  have h : (512209 + 512000 * k) % 2 ≠ 0 := by omega
  rw [ite_eq_right h]; omega

theorem pred145_to118_step1 (k : Nat) :
    T (768314 + 768000 * k) = 384157 + 384000 * k := by
  unfold T
  have h : (768314 + 768000 * k) % 2 = 0 := by omega
  rw [ite_eq_left h]; omega

theorem pred145_to118_step2 (k : Nat) :
    T (384157 + 384000 * k) = 576236 + 576000 * k := by
  unfold T
  have h : (384157 + 384000 * k) % 2 ≠ 0 := by omega
  rw [ite_eq_right h]; omega

theorem pred145_to118_step3 (k : Nat) :
    T (576236 + 576000 * k) = 288118 + 288000 * k := by
  unfold T
  have h : (576236 + 576000 * k) % 2 = 0 := by omega
  rw [ite_eq_left h]; omega

theorem pred145_to118 (k : Nat) :
    iter 4 (512209 + 512000 * k) = 288118 + 288000 * k := by
  show T (T (T (T (512209 + 512000 * k)))) = 288118 + 288000 * k
  rw [pred145_to118_step0, pred145_to118_step1, pred145_to118_step2, pred145_to118_step3]

theorem pred163_to82_step0 (k : Nat) :
    T (1024291 + 1024000 * k) = 1536437 + 1536000 * k := by
  unfold T
  have h : (1024291 + 1024000 * k) % 2 ≠ 0 := by omega
  rw [ite_eq_right h]; omega

theorem pred163_to82_step1 (k : Nat) :
    T (1536437 + 1536000 * k) = 2304656 + 2304000 * k := by
  unfold T
  have h : (1536437 + 1536000 * k) % 2 ≠ 0 := by omega
  rw [ite_eq_right h]; omega

theorem pred163_to82_step2 (k : Nat) :
    T (2304656 + 2304000 * k) = 1152328 + 1152000 * k := by
  unfold T
  have h : (2304656 + 2304000 * k) % 2 = 0 := by omega
  rw [ite_eq_left h]; omega

theorem pred163_to82_step3 (k : Nat) :
    T (1152328 + 1152000 * k) = 576164 + 576000 * k := by
  unfold T
  have h : (1152328 + 1152000 * k) % 2 = 0 := by omega
  rw [ite_eq_left h]; omega

theorem pred163_to82_step4 (k : Nat) :
    T (576164 + 576000 * k) = 288082 + 288000 * k := by
  unfold T
  have h : (576164 + 576000 * k) % 2 = 0 := by omega
  rw [ite_eq_left h]; omega

theorem pred163_to82 (k : Nat) :
    iter 5 (1024291 + 1024000 * k) = 288082 + 288000 * k := by
  show T (T (T (T (T (1024291 + 1024000 * k))))) = 288082 + 288000 * k
  rw [pred163_to82_step0, pred163_to82_step1, pred163_to82_step2, pred163_to82_step3, pred163_to82_step4]

theorem pred163_to163_step0 (k : Nat) :
    T (1024579 + 1024000 * k) = 1536869 + 1536000 * k := by
  unfold T
  have h : (1024579 + 1024000 * k) % 2 ≠ 0 := by omega
  rw [ite_eq_right h]; omega

theorem pred163_to163_step1 (k : Nat) :
    T (1536869 + 1536000 * k) = 2305304 + 2304000 * k := by
  unfold T
  have h : (1536869 + 1536000 * k) % 2 ≠ 0 := by omega
  rw [ite_eq_right h]; omega

theorem pred163_to163_step2 (k : Nat) :
    T (2305304 + 2304000 * k) = 1152652 + 1152000 * k := by
  unfold T
  have h : (2305304 + 2304000 * k) % 2 = 0 := by omega
  rw [ite_eq_left h]; omega

theorem pred163_to163_step3 (k : Nat) :
    T (1152652 + 1152000 * k) = 576326 + 576000 * k := by
  unfold T
  have h : (1152652 + 1152000 * k) % 2 = 0 := by omega
  rw [ite_eq_left h]; omega

theorem pred163_to163_step4 (k : Nat) :
    T (576326 + 576000 * k) = 288163 + 288000 * k := by
  unfold T
  have h : (576326 + 576000 * k) % 2 = 0 := by omega
  rw [ite_eq_left h]; omega

theorem pred163_to163 (k : Nat) :
    iter 5 (1024579 + 1024000 * k) = 288163 + 288000 * k := by
  show T (T (T (T (T (1024579 + 1024000 * k))))) = 288163 + 288000 * k
  rw [pred163_to163_step0, pred163_to163_step1, pred163_to163_step2, pred163_to163_step3, pred163_to163_step4]

theorem pred244_to82_step0 (k : Nat) :
    T (1536436 + 1536000 * k) = 768218 + 768000 * k := by
  unfold T
  have h : (1536436 + 1536000 * k) % 2 = 0 := by omega
  rw [ite_eq_left h]; omega

theorem pred244_to82_step1 (k : Nat) :
    T (768218 + 768000 * k) = 384109 + 384000 * k := by
  unfold T
  have h : (768218 + 768000 * k) % 2 = 0 := by omega
  rw [ite_eq_left h]; omega

theorem pred244_to82_step2 (k : Nat) :
    T (384109 + 384000 * k) = 576164 + 576000 * k := by
  unfold T
  have h : (384109 + 384000 * k) % 2 ≠ 0 := by omega
  rw [ite_eq_right h]; omega

theorem pred244_to82_step3 (k : Nat) :
    T (576164 + 576000 * k) = 288082 + 288000 * k := by
  unfold T
  have h : (576164 + 576000 * k) % 2 = 0 := by omega
  rw [ite_eq_left h]; omega

theorem pred244_to82 (k : Nat) :
    iter 4 (1536436 + 1536000 * k) = 288082 + 288000 * k := by
  show T (T (T (T (1536436 + 1536000 * k)))) = 288082 + 288000 * k
  rw [pred244_to82_step0, pred244_to82_step1, pred244_to82_step2, pred244_to82_step3]

theorem gen163_to118small_step0 (k : Nat) :
    T (288163 + 288000 * k) = 432245 + 432000 * k := by
  unfold T
  have h : (288163 + 288000 * k) % 2 ≠ 0 := by omega
  rw [ite_eq_right h]; omega

theorem gen163_to118small_step1 (k : Nat) :
    T (432245 + 432000 * k) = 648368 + 648000 * k := by
  unfold T
  have h : (432245 + 432000 * k) % 2 ≠ 0 := by omega
  rw [ite_eq_right h]; omega

theorem gen163_to118small_step2 (k : Nat) :
    T (648368 + 648000 * k) = 324184 + 324000 * k := by
  unfold T
  have h : (648368 + 648000 * k) % 2 = 0 := by omega
  rw [ite_eq_left h]; omega

theorem gen163_to118small_step3 (k : Nat) :
    T (324184 + 324000 * k) = 162092 + 162000 * k := by
  unfold T
  have h : (324184 + 324000 * k) % 2 = 0 := by omega
  rw [ite_eq_left h]; omega

theorem gen163_to118small_step4 (k : Nat) :
    T (162092 + 162000 * k) = 81046 + 81000 * k := by
  unfold T
  have h : (162092 + 162000 * k) % 2 = 0 := by omega
  rw [ite_eq_left h]; omega

theorem gen163_to118small (k : Nat) :
    iter 5 (288163 + 288000 * k) = 81046 + 81000 * k := by
  show T (T (T (T (T (288163 + 288000 * k))))) = 81046 + 81000 * k
  rw [gen163_to118small_step0, gen163_to118small_step1, gen163_to118small_step2, gen163_to118small_step3, gen163_to118small_step4]

theorem gen145_to226small_step0 (k : Nat) :
    T (288145 + 288000 * k) = 432218 + 432000 * k := by
  unfold T
  have h : (288145 + 288000 * k) % 2 ≠ 0 := by omega
  rw [ite_eq_right h]; omega

theorem gen145_to226small_step1 (k : Nat) :
    T (432218 + 432000 * k) = 216109 + 216000 * k := by
  unfold T
  have h : (432218 + 432000 * k) % 2 = 0 := by omega
  rw [ite_eq_left h]; omega

theorem gen145_to226small_step2 (k : Nat) :
    T (216109 + 216000 * k) = 324164 + 324000 * k := by
  unfold T
  have h : (216109 + 216000 * k) % 2 ≠ 0 := by omega
  rw [ite_eq_right h]; omega

theorem gen145_to226small_step3 (k : Nat) :
    T (324164 + 324000 * k) = 162082 + 162000 * k := by
  unfold T
  have h : (324164 + 324000 * k) % 2 = 0 := by omega
  rw [ite_eq_left h]; omega

theorem gen145_to226small (k : Nat) :
    iter 4 (288145 + 288000 * k) = 162082 + 162000 * k := by
  show T (T (T (T (288145 + 288000 * k)))) = 162082 + 162000 * k
  rw [gen145_to226small_step0, gen145_to226small_step1, gen145_to226small_step2, gen145_to226small_step3]

/-- Orbit-monotone weight does not increase along iterates. -/
theorem W_iter_le (W : Nat -> Nat) (hW : ∀ x, W (T x) ≤ W x) :
    ∀ (n x : Nat), W (iter n x) ≤ W x
  | 0, _ => Nat.le_refl _
  | n + 1, x => Nat.le_trans (W_iter_le W hW n (T x)) (hW x)

/-- No strict predecessor payment: if G orbit-reaches F in n steps,
no orbit-monotone W has W (G k) < W (F k). -/
theorem no_strict_of_reach (W : Nat -> Nat) (hW : ∀ x, W (T x) ≤ W x)
    (n : Nat) (G F : Nat -> Nat)
    (hreach : ∀ k, iter n (G k) = F k) (k : Nat) :
    ¬ W (G k) < W (F k) := by
  have h := W_iter_le W hW n (G k)
  rw [hreach k] at h
  omega

theorem no_strict_253_118 (W : Nat -> Nat) (hW : ∀ x, W (T x) ≤ W x) (k : Nat) :
    ¬ W (384157 + 384000 * k) < W (288118 + 288000 * k) :=
  no_strict_of_reach W hW 2 _ _ pred253_to118 k

theorem no_strict_145_253 (W : Nat -> Nat) (hW : ∀ x, W (T x) ≤ W x) (k : Nat) :
    ¬ W (384337 + 384000 * k) < W (288253 + 288000 * k) :=
  no_strict_of_reach W hW 2 _ _ pred145_to253 k

theorem no_strict_145_118 (W : Nat -> Nat) (hW : ∀ x, W (T x) ≤ W x) (k : Nat) :
    ¬ W (512209 + 512000 * k) < W (288118 + 288000 * k) :=
  no_strict_of_reach W hW 4 _ _ pred145_to118 k

theorem no_strict_163_82 (W : Nat -> Nat) (hW : ∀ x, W (T x) ≤ W x) (k : Nat) :
    ¬ W (1024291 + 1024000 * k) < W (288082 + 288000 * k) :=
  no_strict_of_reach W hW 5 _ _ pred163_to82 k

theorem no_strict_163_163 (W : Nat -> Nat) (hW : ∀ x, W (T x) ≤ W x) (k : Nat) :
    ¬ W (1024579 + 1024000 * k) < W (288163 + 288000 * k) :=
  no_strict_of_reach W hW 5 _ _ pred163_to163 k

theorem no_strict_244_82 (W : Nat -> Nat) (hW : ∀ x, W (T x) ≤ W x) (k : Nat) :
    ¬ W (1536436 + 1536000 * k) < W (288082 + 288000 * k) :=
  no_strict_of_reach W hW 4 _ _ pred244_to82 k

/-- Census packaging: predecessor counts (t ≤ 14, slope ratio ≤ 8)
from n-658edd46e5 as explicit enumeration hypotheses.
pred(118)=2, pred(226)=0, pred(163)=1, pred(82)=2, pred(253)=1. -/
theorem census_of_enumeration
    (pred118 pred226 pred163 pred82 pred253 : Nat)
    (h118 : pred118 = 2) (h226 : pred226 = 0) (h163 : pred163 = 1)
    (h82 : pred82 = 2) (h253 : pred253 = 1) :
    pred118 + pred226 + pred163 + pred82 + pred253 = 6 ∧ pred226 = 0 := by
  omega

end HeightTwoPredecessorObstruction
