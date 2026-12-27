import Collatz.Ledger.PowerOddTargets

/-!
# Compare with every ancestor of every observed endpoint

Both clocks are finite. An ancestor may be larger than the target.
Before comparing indices we normalize it and apply the entire
previous route. The reduction can thus be iterated.
-/
namespace CollatzConjecture.PowerOddParents
open PowerSixRedirect (Route route)
open PowerOddRoute (Rule finish)
open PowerOddTargets (Includes)
open PowerOddExit (Same)
open PowerOddNormal (normal)
open PowerWindowCenter (moved)
open PowerHitMoment (pos)
set_option maxRecDepth 96000
set_option maxHeartbeats 135000000

variable {x y z w a i j k m : ℕ} {R : Route}

def Anc (z j y : ℕ) :=
  0<y ∧ ∃ k≤j, shortcutStep^[k] y=z

theorem here (p : 0<z) (j : ℕ) : Anc z j z := ⟨p,0,by omega,rfl⟩

theorem pred (q : shortcutStep w=z) :
    w=2*z ∨ (z%3=2 ∧ w=(2*z-1)/3) := by
  simp only [shortcutStep,Nat.even_iff] at q
  split at q <;> omega

theorem grow (q : shortcutStep w=z) (g : Anc w j y) : Anc z (j+1) y := by
  obtain ⟨a,k,l,e⟩:=g
  exact ⟨a,k+1,by omega,by rw [Function.iterate_succ_apply',e,q]⟩

theorem cases_up (g : Anc z (j+1) y) :
    y=z ∨ Anc (2*z) j y ∨ (z%3=2 ∧ Anc ((2*z-1)/3) j y) := by
  obtain ⟨a,k,l,e⟩:=g
  cases k with
  | zero => exact .inl e
  | succ k =>
    rw [Function.iterate_succ_apply'] at e
    rcases pred e with eq|⟨m,eq⟩
    · exact .inr (.inl ⟨a,k,by omega,eq⟩)
    exact .inr (.inr ⟨m,a,k,by omega,eq⟩)

def back (R : Route) (z : ℕ) : ℕ → ℕ
  | 0 => R.dest (normal z)
  | j+1 =>
    let a:=min (R.dest (normal z)) (back R (2*z) j)
    if z%3=2 then min a (back R ((2*z-1)/3) j) else a

def Seen (R : Route) (z j a : ℕ) :=
  ∃ y, Anc z j y ∧ a=R.dest (normal y)

theorem combine (f : Seen R z j a) (g : Seen R z j m) : Seen R z j (min a m) := by
  rcases le_total a m with t|t
  · rwa [min_eq_left t]
  rwa [min_eq_right t]

theorem inherit_seen (q : shortcutStep w=z) (h : Seen R w j a) : Seen R z (j+1) a := by
  obtain ⟨y,g,e⟩:=h
  exact ⟨y,grow q g,e⟩

theorem seen (p : 0<z) (R : Route) (j : ℕ) : Seen R z j (back R z j) := by
  induction j generalizing z with
  | zero => exact ⟨z,here p 0,rfl⟩
  | succ j ih =>
    have h : Seen R z (j+1) (R.dest (normal z)):=⟨z,here p _,rfl⟩
    have q : shortcutStep (2*z)=z := by simp [shortcutStep]
    have d:=combine h (inherit_seen q (ih (by omega)))
    rw [back]
    split
    · have b : shortcutStep ((2*z-1)/3)=z := by
        simp only [shortcutStep,Nat.even_iff]
        split <;> omega
      exact combine d (inherit_seen b (ih (by omega)))
    exact d

theorem best (g : Anc z j y) (R : Route) : back R z j ≤ R.dest (normal y) := by
  induction j generalizing z with
  | zero =>
    obtain ⟨_,k,b,h⟩:=g
    have q : k=0 := by omega
    subst k
    change y=z at h
    rw [h,back]
  | succ j ih =>
    rw [back]
    rcases cases_up g with h|h|⟨a,h⟩
    · rw [h]
      split
      · exact (min_le_left _ _).trans (min_le_left _ _)
      exact min_le_left _ _
    · split
      · exact (min_le_left _ _).trans ((min_le_right _ _).trans (ih h))
      exact (min_le_right _ _).trans (ih h)
    rw [ite_eq_left a]
    exact (min_le_right _ _).trans (ih h)

def offer (R : Route) (x i j : ℕ) := back R (shortcutStep^[i] (6*x+1)) j

theorem offer_spec (R : Route) (x i j : ℕ) :
    offer R x i j%2=1 ∧ Same x (offer R x i j) := by
  obtain ⟨y,⟨p,k,_,h⟩,q⟩:=seen (pos (by omega : 0<6*x+1) i) R j
  unfold offer
  rw [q]
  have a:=PowerOddNormal.odd p
  refine ⟨R.odd a,?_⟩
  intro P inv
  have w:=moved inv y k
  rw [h] at w
  exact (moved inv _ _).trans (w.symm.trans ((PowerOddNormal.same inv p).trans
    (R.same inv a).symm))

variable {H : ℕ → ℕ} {J : ℕ → ℕ → ℕ}

def sweep (R : Route) (J : ℕ → ℕ → ℕ) (x : ℕ) : ℕ → ℕ
  | 0 => min x (offer R x 0 (J x 0))
  | i+1 => min (sweep R J x i) (offer R x (i+1) (J x (i+1)))

theorem keep (a : y%2=1 ∧ y≤x ∧ Same x y) (b : z%2=1 ∧ Same x z) :
    min y z%2=1 ∧ min y z≤x ∧ Same x (min y z) := by
  rcases le_total y z with h|h
  · rwa [min_eq_left h]
  rw [min_eq_right h]
  exact ⟨b.1,h.trans a.2.1,b.2⟩

theorem sweep_spec (R : Route) (J : ℕ → ℕ → ℕ) (o : x%2=1) (k : ℕ) :
    sweep R J x k%2=1 ∧ sweep R J x k ≤ x ∧ Same x (sweep R J x k) := by
  induction k with
  | zero =>
    exact keep (y:=x) ⟨o,le_rfl,fun _ _ => Iff.rfl⟩ (offer_spec R _ _ _)
  | succ i ih => exact keep ih (offer_spec R _ _ _)

theorem sweep_le (R : Route) (J : ℕ → ℕ → ℕ) (x : ℕ) (l : i≤k) :
    sweep R J x k ≤ offer R x i (J x i) := by
  induction k with
  | zero =>
    rw [show i=0 by omega,sweep]
    exact min_le_right _ _
  | succ k ih =>
    rw [sweep]
    rcases l.eq_or_lt with h|h
    · rw [h]
      exact min_le_right _ _
    exact (min_le_left _ _).trans (ih (by omega))

def rule (R : Route) (H : ℕ → ℕ) (J : ℕ → ℕ → ℕ) : Rule where
  send x := sweep R J x (H x)
  step := by intro _ o; exact sweep_spec R J o _

def improve (R : Route) (H : ℕ → ℕ) (J : ℕ → ℕ → ℕ) := (rule R H J).extend R

theorem through (H : ℕ → ℕ) (J : ℕ → ℕ → ℕ) (o : x%2=1) :
    (improve R H J).dest (R.dest x)=(improve R H J).dest x :=
  (rule R H J).through R o

theorem includes (d : Includes R) (H : ℕ → ℕ) (J : ℕ → ℕ → ℕ) :
    Includes (improve R H J) := by
  intro x o
  rw [←through H J (route.odd o),d o,through H J o]

theorem preserve (f : (improve R H J).Fixed x) : R.Fixed x :=
  (((rule R H J).exact_fixed R).mp f).1

theorem contact (f : (improve R H J).Fixed x) (p : 0<y)
    (l : i≤H x) (q : j≤J x i) (w : shortcutStep^[j] y=shortcutStep^[i] (6*x+1)) :
    x≤R.dest (normal y) := by
  have a:=(((rule R H J).exact_fixed R).mp f).2
  change sweep R J x (H x)=x at a
  exact a.ge.trans ((sweep_le R J x l).trans (best ⟨p,j,q,w⟩ R))

theorem floor (f : (improve R H J).Fixed x) (a : 1<x) (p : 0<y)
    (l : i≤H x) (q : j≤J x i) (w : shortcutStep^[j] y=shortcutStep^[i] (6*x+1)) :
    3*x≤y ∧ (y%3=1 → 6*x+1≤y) ∧ (y%3=2 → 9*x+1≤2*y) := by
  have z:=(contact f p l q w).trans (R.down (PowerOddNormal.odd p))
  by_contra! bad
  exact z.not_gt (PowerOddNormal.small a p (by omega))

theorem parallel (f : (improve R H J).Fixed x) (o : y%2=1)
    (l : i≤H x) (q : j≤J x i) (w : shortcutStep^[j] (6*y+1)=shortcutStep^[i] (6*x+1)) :
    x≤R.dest y := by
  have d:=contact f (by omega) l q w
  rwa [PowerOddNormal.fixed o] at d


#print axioms here
#print axioms pred
#print axioms grow
#print axioms cases_up
#print axioms combine
#print axioms inherit_seen
#print axioms seen
#print axioms best
#print axioms offer_spec
#print axioms keep
#print axioms sweep_spec
#print axioms sweep_le
#print axioms through
#print axioms includes
#print axioms preserve
#print axioms contact
#print axioms floor
#print axioms parallel
end CollatzConjecture.PowerOddParents
