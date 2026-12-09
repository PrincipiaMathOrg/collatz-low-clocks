import Mathlib
import Collatz.Community.Ledger.TriplingLowClockTreeBase

/-! # Charging any list of residue classes: one rank, one cover test

For a list `bl` of residue classes `(modulus, residue)`:

* `Free bl n`: `n` lies in none of the classes; `rank bl n = n` for free `n` and `152 n` otherwise.
* `gSafe bl`: the cover test of `TriplingLowClockTree.nSafe`, with gates bought only at affine
  forms that avoid every class of `bl`.
* `interval_of`, `agreement_of`, `collatz_of`: an accepted cover of the integers from 2 on gives
  the 38-interval at `rank bl`, closes every admitted parent that is not free, and reduces
  `ReachesOne n` for all positive `n` to the tripling comparison at the free admitted parents,
  each with the induction hypothesis below its own rank.
* `dec`, `tree`: the postfix decoder of `TriplingLowClockTree` with the word table and the size
  of a word index as parameters.

`TriplingLowClockTree` is the case `bl = TriplingLowClockRank.banned`. -/

namespace CollatzConjecture.TriplingChargedClassRank
open TriplingAffineRoute TriplingTowerForkRoute
open TriplingLowClockTree (NCover)
open private follow finish small from Collatz.Community.Ledger.TriplingTowerForkRoute
open private small_sound finish_sound walk_label test_mod from Collatz.Community.Ledger.TriplingTowerForkRoute

/-- A number in none of the classes of `bl`. -/
def Free (bl : List (ℕ × ℕ)) (n : ℕ) : Prop := ∀ c ∈ bl, n % c.1 ≠ c.2

instance (bl : List (ℕ × ℕ)) (n : ℕ) : Decidable (Free bl n) := by unfold Free; infer_instance

/-- Free numbers cost themselves; every other number costs 152 times itself. -/
def rank (bl : List (ℕ × ℕ)) (n : ℕ) : ℕ := if Free bl n then n else 152*n

/-- An affine form all of whose values are free. -/
def permit (bl : List (ℕ × ℕ)) (x : Form) : Bool :=
  bl.all (fun c => TriplingIntervalChargedExcept.avoids x c.1 c.2)

theorem permit_free {bl : List (ℕ × ℕ)} {x : Form} (h : permit bl x=true) (k : ℕ) :
    Free bl (value x k) := by
  intro c hc
  exact TriplingIntervalChargedExcept.avoids_sound (List.all_eq_true.mp h c hc) k

/-- The only price the interval needs: a permitted form costs at most its value. -/
def Prices (bl : List (ℕ × ℕ)) (V : ℕ → ℕ) : Prop :=
  ∀ x k, permit bl x=true → V (value x k) ≤ value x k

theorem rank_free {bl : List (ℕ × ℕ)} {n : ℕ} (h : Free bl n) : rank bl n=n := by
  rw [rank,if_pos h]

theorem rank_charged {bl : List (ℕ × ℕ)} {n : ℕ} (h : ¬Free bl n) : rank bl n=152*n := by
  rw [rank,if_neg h]

theorem prices (bl : List (ℕ × ℕ)) : Prices bl (rank bl) :=
  fun _ k h => (rank_free (permit_free h k)).le

def pay (bl : List (ℕ × ℕ)) (A S : ℕ) (x : Form) : Bool := permit bl x && small A S 1 x

def gPlain (bl : List (ℕ × ℕ)) (a s F den : ℕ) (word : List ℕ) : Bool :=
  finish (F*a) (F*s) den (follow (pay bl (F*a) (F*s)) (a,s) word)

def gFork (bl : List (ℕ × ℕ)) (a s F den : ℕ) (pre left right : List ℕ) : Bool :=
  let fee := pay bl (F*a) (F*s)
  let doneWord := fun x w => finish (F*a) (F*s) den (follow fee x w)
  match follow fee (a,s) pre with
  | none => false
  | some x => decide (x.1%2=1 ∧ x.2%2=0) &&
      doneWord ((x.1-1)/2,x.2/2) left && doneWord (2*x.1+1,2*x.2) right

/-- The cover test with gates only at forms avoiding every class of `bl`. -/
def gSafe (bl : List (ℕ × ℕ)) (F den : ℕ) : NCover → ℕ → ℕ → Bool
  | .word w, a, s => gPlain bl a s F den w
  | .fork p l r, a, s => gFork bl a s F den p l r
  | .two l r, a, s => gSafe bl F den l a (2*s) && gSafe bl F den r (a+s) (2*s)
  | .three l m r, a, s =>
      gSafe bl F den l a (3*s) && gSafe bl F den m (a+s) (3*s) && gSafe bl F den r (a+2*s) (3*s)

private theorem g_label {bl : List (ℕ × ℕ)} {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {V : ℕ → ℕ} (price : Prices bl V) {B Ab Sb k : ℕ}
    (budget : Ab+Sb*k ≤ V B) (below : TriplingAgreementBelowWith V P B)
    {x y : Form} {w : List ℕ} (h : follow (pay bl Ab Sb) x w=some y) :
    P (value x k) ↔ P (value y k) := by
  apply walk_label hp _ w x y h
  intro c hc hm paid
  obtain ⟨ok,sz⟩ := Bool.and_eq_true_iff.mp paid
  have strict : 1*value c k < Ab+Sb*k := small_sound sz k
  rw [one_mul] at strict
  exact below _ hc hm ((price c k ok).trans_lt (strict.trans_le budget))

private theorem gPlain_sound {bl : List (ℕ × ℕ)} {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    {V : ℕ → ℕ} (price : Prices bl V) {B a s F den k : ℕ} {w : List ℕ}
    (h : gPlain bl a s F den w=true) (budget : F*(a+s*k) ≤ V B)
    (below : TriplingAgreementBelowWith V P B) :
    ∃ y, 0<y ∧ den*y<F*(a+s*k) ∧ (P (a+s*k) ↔ P y) := by
  rw [show F*(a+s*k)=F*a+F*s*k by ring] at budget ⊢
  obtain ⟨x,hx,pos,fee⟩ := finish_sound h k
  exact ⟨value x k,pos,fee,g_label hp price budget below hx⟩

private theorem gFork_sound {bl : List (ℕ × ℕ)} {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    {V : ℕ → ℕ} (price : Prices bl V) {B a s F den k : ℕ} {pre wa wb : List ℕ}
    (h : gFork bl a s F den pre wa wb=true) (budget : F*(a+s*k) ≤ V B)
    (below : TriplingAgreementBelowWith V P B) :
    ∃ y, 0<y ∧ den*y<F*(a+s*k) ∧ (P (a+s*k) ↔ P y) := by
  rw [show F*(a+s*k)=F*a+F*s*k by ring] at budget ⊢
  unfold gFork at h
  cases hx : follow (pay bl (F*a) (F*s)) (a,s) pre with
  | none => simp [hx] at h
  | some x =>
    simp only [hx,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨odd,even⟩,fa⟩,fb⟩ := h
    have first : P (a+s*k) ↔ P (value x k) := g_label hp price budget below hx
    have vodd : value x k%2=1 := test_mod x.1 x.2 k 2 1 odd even
    obtain ⟨ya,hya,posa,feea⟩ := finish_sound fa k
    obtain ⟨yb,hyb,posb,feeb⟩ := finish_sound fb k
    have la := g_label hp price budget below hya
    have lb := g_label hp price budget below hyb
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
theorem gSafe_sound {bl : List (ℕ × ℕ)} {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {V : ℕ → ℕ} (price : Prices bl V) {B F den : ℕ}
    (below : TriplingAgreementBelowWith V P B)
    (t : NCover) (a s k : ℕ) (h : gSafe bl F den t a s=true) (budget : F*(a+s*k) ≤ V B) :
    ∃ y, 0<y ∧ den*y<F*(a+s*k) ∧ (P (a+s*k) ↔ P y) := by
  induction t generalizing a s k with
  | word w =>
    simp only [gSafe] at h
    exact gPlain_sound hp price h budget below
  | fork p wa wb =>
    simp only [gSafe] at h
    exact gFork_sound hp price h budget below
  | two l r hl hr =>
    simp only [gSafe,Bool.and_eq_true] at h
    obtain ⟨j,e⟩ : ∃ j, k=2*j ∨ k=2*j+1 := ⟨k/2,by omega⟩
    rcases e with e|e
    · have eq : a+s*k=a+(2*s)*j := by rw [e]; ring
      rw [eq] at budget ⊢
      exact hl _ _ _ h.1 budget
    · have eq : a+s*k=a+s+(2*s)*j := by rw [e]; ring
      rw [eq] at budget ⊢
      exact hr _ _ _ h.2 budget
  | three l m r hl hm hr =>
    simp only [gSafe,Bool.and_eq_true] at h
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
theorem interval_of {bl : List (ℕ × ℕ)} {t : NCover} (ht : gSafe bl 38 38 t 2 1=true)
    {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (price : Prices bl V)
    {B n : ℕ} (below : TriplingAgreementBelowWith V P B)
    (pos : 0<n) (fee : 38*n<V B) : P n ↔ P 1 := by
  apply TriplingAffineRoute.initial_segment_of_integer_descent (N:=n) ?_ n pos le_rfl
  intro x hx bound
  have e : 2+1*(x-2)=x := by omega
  have budget : 38*(2+1*(x-2)) ≤ V B := by
    rw [e]
    exact ((Nat.mul_le_mul_left 38 bound).trans_lt fee).le
  obtain ⟨y,ypos,ylt,lab⟩ := gSafe_sound hp price below t 2 1 (x-2) ht budget
  rw [e] at ylt lab
  exact ⟨y,ypos,by omega,lab⟩

/-- With an accepted cover, the comparisons at the free parents give every comparison. -/
theorem agreement_of {bl : List (ℕ × ℕ)} {t : NCover} (ht : gSafe bl 38 38 t 2 1=true)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (callback : ∀ b, 0<b → b%9=1 → Free bl b →
      TriplingAgreementBelowWith (rank bl) P b → (P b ↔ P (9*b-1)))
    {b : ℕ} (pos : 0<b) (adm : b%9=1) : P b ↔ P (9*b-1) := by
  refine TriplingLowClockRank.agreement_of_rank_step (V:=rank bl) ?_ pos adm
  intro c pc ac below
  by_cases free : Free bl c
  · exact callback c pc ac free below
  · exact TriplingLowClockRank.charged hp pc (rank_charged free).ge
      (fun _ pn fee => interval_of ht hp (prices bl) below pn fee)

/-- With an accepted cover, the whole conjecture from the free admitted parents. -/
theorem collatz_of {bl : List (ℕ × ℕ)} {t : NCover} (ht : gSafe bl 38 38 t 2 1=true)
    (callback : ∀ b, 0<b → b%9=1 → Free bl b →
      TriplingAgreementBelowWith (rank bl) ReachesOne b →
        (ReachesOne b ↔ ReachesOne (9*b-1)))
    (n : ℕ) (pos : 0<n) : ReachesOne n := by
  have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  exact collatz_of_shallow_weighted_tripling
    (fun b hb hb9 _ _ => agreement_of ht hp callback hb hb9) n pos

/-- The postfix decoder of `TriplingLowClockTree.dec`, for any word table `look` and any size `W`
of a word index: a token `3 + 4 i` (`i < W`) pushes the word leaf `look i`; `1` and `2` join the
top two or three trees; `0` joins the top three word leaves into a fork leaf. -/
def dec (look : ℕ → List ℕ) (W : ℕ) : ℕ → ℕ → List NCover → List NCover
  | 0, _, st => st
  | _, 0, st => st
  | k+1, m+1, st =>
    if m=0 then st
    else if (m+1)%4=3 then dec look W k ((m+1)/(4*W)) (.word (look ((m+1)/4%W)) :: st)
    else if (m+1)%4=1 then
      (match st with
       | r :: l :: t => dec look W k ((m+1)/4) (.two l r :: t)
       | _ => st)
    else if (m+1)%4=2 then
      (match st with
       | r :: m' :: l :: t => dec look W k ((m+1)/4) (.three l m' r :: t)
       | _ => st)
    else
      (match st with
       | .word r :: .word m' :: .word l :: t => dec look W k ((m+1)/4) (.fork l m' r :: t)
       | _ => st)

def tree (look : ℕ → List ℕ) (W n : ℕ) : NCover := (dec look W 100000 n []).headD (.word [])

theorem two {bl : List (ℕ × ℕ)} {x y : NCover} {a s : ℕ} (l : gSafe bl 38 38 x a (2*s)=true)
    (r : gSafe bl 38 38 y (a+s) (2*s)=true) : gSafe bl 38 38 (.two x y) a s=true := by
  simp only [gSafe,Bool.and_eq_true]; exact ⟨l,r⟩

theorem three {bl : List (ℕ × ℕ)} {x y z : NCover} {a s : ℕ}
    (l : gSafe bl 38 38 x a (3*s)=true) (m : gSafe bl 38 38 y (a+s) (3*s)=true)
    (r : gSafe bl 38 38 z (a+2*s) (3*s)=true) : gSafe bl 38 38 (.three x y z) a s=true := by
  simp only [gSafe,Bool.and_eq_true]; exact ⟨⟨l,m⟩,r⟩

#print axioms gSafe_sound
#print axioms interval_of
#print axioms agreement_of
#print axioms collatz_of
end CollatzConjecture.TriplingChargedClassRank
