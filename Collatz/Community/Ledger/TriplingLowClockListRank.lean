import Collatz.Community.Ledger.TriplingLowClockRank

/-! The low-clock interval checker and its natural-rank induction for a supplied
list of excluded congruences. The affine words, tower forks, and strict original
budgets are those of the accepted low-clock checker. -/
namespace CollatzConjecture.TriplingLowClockListRank
open TriplingAffineRoute TriplingTowerForkRoute
open private follow finish small small_sound finish_sound walk_label test_mod from Collatz.Community.Ledger.TriplingTowerForkRoute

abbrev Classes := List (ℕ × ℕ)

def Free (classes : Classes) (n : ℕ) : Prop := ∀ c ∈ classes, n % c.1 ≠ c.2
instance (classes : Classes) (n : ℕ) : Decidable (Free classes n) := by unfold Free; infer_instance

def rank (classes : Classes) (n : ℕ) : ℕ := if Free classes n then n else 152*n

def permit (classes : Classes) (x : Form) : Bool :=
  classes.all (fun c => TriplingIntervalChargedExcept.avoids x c.1 c.2)

def Prices (classes : Classes) (V : ℕ → ℕ) : Prop :=
  ∀ x k, permit classes x=true → V (value x k) ≤ value x k

theorem prices (classes : Classes) : Prices classes (rank classes) := by
  intro x k h
  have free : Free classes (value x k) := fun c hc =>
    TriplingIntervalChargedExcept.avoids_sound (List.all_eq_true.mp h c hc) k
  simp [rank,free]

def allowed (classes : Classes) (a s : ℕ) (x : Form) : Bool := permit classes x && small a s 1 x

/-- Cover trees whose leaves carry their words as lists of letters `0..5`. -/
inductive NCover where
  | word (w : List ℕ)
  | fork (p l r : List ℕ)
  | two (l r : NCover)
  | three (l m r : NCover)

def nPlain (classes : Classes) (a s F den : ℕ) (word : List ℕ) : Bool :=
  finish (F*a) (F*s) den (follow (allowed classes (F*a) (F*s)) (a,s) word)

def nFork (classes : Classes) (a s F den : ℕ) (pre left right : List ℕ) : Bool :=
  let fee := allowed classes (F*a) (F*s)
  let doneWord := fun x w => finish (F*a) (F*s) den (follow fee x w)
  match follow fee (a,s) pre with
  | none => false
  | some x => decide (x.1%2=1 ∧ x.2%2=0) &&
      doneWord ((x.1-1)/2,x.2/2) left && doneWord (2*x.1+1,2*x.2) right

/-- The cover test of `TriplingLowClockRank.lowSafe` on letter lists. -/
def nSafe (classes : Classes) (F den : ℕ) : NCover → ℕ → ℕ → Bool
  | .word w, a, s => nPlain classes a s F den w
  | .fork p l r, a, s => nFork classes a s F den p l r
  | .two l r, a, s => nSafe classes F den l a (2*s) && nSafe classes F den r (a+s) (2*s)
  | .three l m r, a, s =>
      nSafe classes F den l a (3*s) && nSafe classes F den m (a+s) (3*s) && nSafe classes F den r (a+2*s) (3*s)

private theorem n_label {classes : Classes} {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {V : ℕ → ℕ} (price : Prices classes V) {B Ab Sb k : ℕ}
    (budget : Ab+Sb*k ≤ V B) (below : TriplingAgreementBelowWith V P B)
    {x y : Form} {w : List ℕ} (h : follow (allowed classes Ab Sb) x w=some y) :
    P (value x k) ↔ P (value y k) := by
  apply walk_label hp _ w x y h
  intro c hc hm paid
  obtain ⟨ok,sz⟩ := Bool.and_eq_true_iff.mp paid
  have strict : 1*value c k < Ab+Sb*k := small_sound sz k
  rw [one_mul] at strict
  exact below _ hc hm ((price c k ok).trans_lt (strict.trans_le budget))

private theorem nPlain_sound {classes : Classes} {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {V : ℕ → ℕ} (price : Prices classes V) {B a s F den k : ℕ} {w : List ℕ}
    (h : nPlain classes a s F den w=true) (budget : F*(a+s*k) ≤ V B)
    (below : TriplingAgreementBelowWith V P B) :
    ∃ y, 0<y ∧ den*y<F*(a+s*k) ∧ (P (a+s*k) ↔ P y) := by
  rw [show F*(a+s*k)=F*a+F*s*k by ring] at budget ⊢
  obtain ⟨x,hx,pos,fee⟩ := finish_sound h k
  exact ⟨value x k,pos,fee,n_label hp price budget below hx⟩

private theorem nFork_sound {classes : Classes} {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {V : ℕ → ℕ} (price : Prices classes V) {B a s F den k : ℕ} {pre wa wb : List ℕ}
    (h : nFork classes a s F den pre wa wb=true) (budget : F*(a+s*k) ≤ V B)
    (below : TriplingAgreementBelowWith V P B) :
    ∃ y, 0<y ∧ den*y<F*(a+s*k) ∧ (P (a+s*k) ↔ P y) := by
  rw [show F*(a+s*k)=F*a+F*s*k by ring] at budget ⊢
  unfold nFork at h
  cases hx : follow (allowed classes (F*a) (F*s)) (a,s) pre with
  | none => simp [hx] at h
  | some x =>
    simp only [hx,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨odd,even⟩,fa⟩,fb⟩ := h
    have first : P (a+s*k) ↔ P (value x k) := n_label hp price budget below hx
    have vodd : value x k%2=1 := test_mod x.1 x.2 k 2 1 odd even
    obtain ⟨ya,hya,posa,feea⟩ := finish_sound fa k
    obtain ⟨yb,hyb,posb,feeb⟩ := finish_sound fb k
    have la := n_label hp price budget below hya
    have lb := n_label hp price budget below hyb
    have va : value ((x.1-1)/2,x.2/2) k=(value x k-1)/2 := by
      change (x.1-1)/2+x.2/2*k=(x.1+x.2*k-1)/2
      have hs : x.2*k=2*(x.2/2*k) := by
        rw [← Nat.mul_assoc, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero even)]
      rw [hs]; omega
    have vb : value (2*x.1+1,2*x.2) k=2*value x k+1 := by
      change 2*x.1+1+2*x.2*k=2*(x.1+x.2*k)+1
      ring
    rw [va] at la
    rw [vb] at lb
    rcases tower_fork hp vodd with t|t
    · exact ⟨value ya k,posa,feea,first.trans (t.trans la)⟩
    · exact ⟨value yb k,posb,feeb,first.trans (t.trans lb)⟩

/-- Every point of an accepted cover descends under the budget. -/
theorem nSafe_sound {classes : Classes} {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {V : ℕ → ℕ} (price : Prices classes V) {B F den : ℕ}
    (below : TriplingAgreementBelowWith V P B)
    (t : NCover) (a s k : ℕ) (h : nSafe classes F den t a s=true) (budget : F*(a+s*k) ≤ V B) :
    ∃ y, 0<y ∧ den*y<F*(a+s*k) ∧ (P (a+s*k) ↔ P y) := by
  induction t generalizing a s k with
  | word w =>
    simp only [nSafe] at h
    exact nPlain_sound hp price h budget below
  | fork p wa wb =>
    simp only [nSafe] at h
    exact nFork_sound hp price h budget below
  | two l r hl hr =>
    simp only [nSafe,Bool.and_eq_true] at h
    obtain ⟨j,e⟩ : ∃ j, k=2*j ∨ k=2*j+1 := ⟨k/2,by omega⟩
    rcases e with e|e
    · have eq : a+s*k=a+(2*s)*j := by rw [e]; ring
      rw [eq] at budget ⊢
      exact hl _ _ _ h.1 budget
    · have eq : a+s*k=a+s+(2*s)*j := by rw [e]; ring
      rw [eq] at budget ⊢
      exact hr _ _ _ h.2 budget
  | three l m r hl hm hr =>
    simp only [nSafe,Bool.and_eq_true] at h
    obtain ⟨j,e⟩ : ∃ j, k=3*j ∨ k=3*j+1 ∨ k=3*j+2 := ⟨k/3,by omega⟩
    rcases e with e|e|e
    · have eq : a+s*k=a+(3*s)*j := by rw [e]; ring
      rw [eq] at budget ⊢
      exact hl _ _ _ h.1.1 budget
    · have eq : a+s*k=a+s+(3*s)*j := by rw [e]; ring
      rw [eq] at budget ⊢
      exact hm _ _ _ h.1.2 budget
    · have eq : a+s*k=a+2*s+(3*s)*j := by rw [e]; ring
      rw [eq] at budget ⊢
      exact hr _ _ _ h.2 budget

/-- The 38-interval from an accepted cover of the integers from 2 on. -/
theorem interval_of {classes : Classes} {t : NCover} (ht : nSafe classes 38 38 t 2 1=true) {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (price : Prices classes V)
    {B n : ℕ} (below : TriplingAgreementBelowWith V P B)
    (pos : 0<n) (fee : 38*n<V B) : P n ↔ P 1 := by
  apply TriplingAffineRoute.initial_segment_of_integer_descent (N:=n) ?_ n pos le_rfl
  intro x hx bound
  have e : 2+1*(x-2)=x := by omega
  have budget : 38*(2+1*(x-2)) ≤ V B := by
    rw [e]
    exact ((Nat.mul_le_mul_left 38 bound).trans_lt fee).le
  obtain ⟨y,ypos,ylt,lab⟩ := nSafe_sound hp price below t 2 1 (x-2) ht budget
  rw [e] at ylt lab
  exact ⟨y,ypos,by omega,lab⟩

/-- With an accepted cover, the comparisons at the free parents give every comparison. -/
theorem agreement_of {classes : Classes} {t : NCover} (ht : nSafe classes 38 38 t 2 1=true) {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (callback : ∀ b, 0<b → b%9=1 → Free classes b →
      TriplingAgreementBelowWith (rank classes) P b → (P b ↔ P (9*b-1)))
    {b : ℕ} (pos : 0<b) (adm : b%9=1) : P b ↔ P (9*b-1) := by
  refine TriplingLowClockRank.agreement_of_rank_step (V:=rank classes) ?_ pos adm
  intro c pc ac below
  by_cases free : Free classes c
  · exact callback c pc ac free below
  · exact TriplingLowClockRank.charged hp pc (show 152*c≤rank classes c by simp [rank,free])
      (fun _ pn fee => interval_of ht hp (prices classes) below pn fee)

theorem collatz_of {classes : Classes} {t : NCover} (ht : nSafe classes 38 38 t 2 1=true)
    (callback : ∀ b, 0<b → b%9=1 → Free classes b →
      TriplingAgreementBelowWith (rank classes) ReachesOne b → (ReachesOne b ↔ ReachesOne (9*b-1)))
    (n : ℕ) (pos : 0<n) : ReachesOne n := by
  have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  exact collatz_of_shallow_weighted_tripling
    (fun b hb hb9 _ _ => agreement_of ht hp callback hb hb9) n pos

#print axioms interval_of
#print axioms collatz_of
end CollatzConjecture.TriplingLowClockListRank
