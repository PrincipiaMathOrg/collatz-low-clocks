import Collatz.Community.Ledger.TriplingOneFamilyEvenMergers

namespace CollatzConjecture.TriplingCrestDropSelectors
open TriplingOneFamilyEvenMergers
open private label_iter from Collatz.Community.Ledger.TriplingOneFamilyEvenMergers

private theorem odd_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (a : ℕ) (ha : 0 < a) : P (2*a-1) ↔ P (3*a-1) := by
  have H : ¬ Even (2*a-1) := by rw [Nat.even_iff]; omega
  have step : shortcutStep (2*a-1)=3*a-1 := by rw [shortcutStep,ite_eq_right H]; omega
  simpa only [step] using hp (2*a-1)

private theorem crest {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (h t : ℕ) (ht : 0 < t) : P (2^h*t-1) ↔ P (3^h*t-1) := by
  induction h generalizing t with
  | zero => simp
  | succ h ih =>
    rw [pow_succ,pow_succ,show 2^h*2*t=2*(2^h*t) by ring]
    apply (odd_label hp _ (by positivity)).trans
    rw [show 3*(2^h*t)=2^h*(3*t) by ring, show 3^h*3*t=3^h*(3*t) by ring]
    exact ih _ (by omega)

def Meets (d r i : ℕ) : Prop :=
  iter i (3^d*r-1) = iter i (r-1) ∧
  derivative i (3^d*r-1)*3^d = derivative i (r-1)

instance (d r i : ℕ) : Decidable (Meets d r i) := by unfold Meets; infer_instance

/-- A merger of the two crest progressions yields a drop of d levels. -/
theorem drop {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (h d t r i q : ℕ) (ht : 0 < t) (hr : 0 < r)
    (source : 3^h*t = r+2^i*q) (ok : Meets d r i) :
    P (2^(h+d)*t-1) ↔ P (2^h*t-1) := by
  obtain ⟨point,slope⟩ := ok
  have a : 3^(h+d)*t-1 = (3^d*r-1)+2^i*3^d*q := by
    rw [pow_add, show 3^h*3^d*t=3^d*(3^h*t) by ring,source,Nat.mul_add]
    have pos : 0 < 3^d*r := by positivity
    rw [show 3^d*(2^i*q)=2^i*3^d*q by ring]; omega
  have b : 3^h*t-1=(r-1)+2^i*1*q := by rw [source]; simp only [Nat.mul_one]; omega
  have meet : iter i (3^(h+d)*t-1)=iter i (3^h*t-1) := by
    rw [a,b,affine_iter,affine_iter,point,slope,Nat.mul_one]
  calc
    P (2^(h+d)*t-1) ↔ P (3^(h+d)*t-1) := crest hp (h+d) t ht
    _ ↔ P (iter i (3^(h+d)*t-1)) := label_iter hp i _
    _ ↔ P (iter i (3^h*t-1)) := by rw [meet]
    _ ↔ P (3^h*t-1) := (label_iter hp i _).symm
    _ ↔ P (2^h*t-1) := (crest hp h t ht).symm

theorem jump_three {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (h t q : ℕ) (ht : 0 < t) (y : 3^h*t=147+256*q) :
    P (2^(h+3)*t-1) ↔ P (2^h*t-1) :=
  drop hp h 3 t 147 8 q ht (by decide) y (by decide +kernel)

theorem jump_seven {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (h t q : ℕ) (ht : 0 < t) (y : 3^h*t=7971+262144*q) :
    P (2^(h+7)*t-1) ↔ P (2^h*t-1) :=
  drop hp h 7 t 7971 18 q ht (by decide) (by simpa using y) (by decide +kernel)

theorem row13 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ) :
    P (39+576*(1239+2048*j)) ↔ P (4+72*(1239+2048*j)) := by
  let t := 5+72*(1239+2048*j)
  have eq : 3^0*t=7293+2^14*(5+9*j) := by dsimp [t]; omega
  have H := drop hp 0 3 t 7293 14 (5+9*j) (by dsimp [t]; omega) (by decide) eq (by decide +kernel)
  have left : 2^(0+3)*t-1=39+576*(1239+2048*j) := by dsimp [t]; omega
  have right : 2^0*t-1=4+72*(1239+2048*j) := by dsimp [t]; omega
  simpa only [left,right] using H

#print axioms drop
#print axioms jump_three
#print axioms jump_seven
#print axioms row13
end CollatzConjecture.TriplingCrestDropSelectors
