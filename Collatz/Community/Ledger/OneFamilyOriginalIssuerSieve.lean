import Collatz.Community.Ledger.OneFamilySparseFiniteSurvivors

namespace CollatzConjecture.OneFamilyOriginalIssuerSieve
open TriplingOneFamilySparseRequests TriplingMersenneSupport OneFamilyChainEndToEnd
open OneFamilySparseDeadCylinder (rawCheck sound)
open private outside from Collatz.Community.Ledger.OneFamilySparseFiniteSurvivors

/-- Each internal node gives a single congruence necessary for all its named members. -/
inductive Book
  | leaf (f : RequestRay)
  | fork (base step : ℕ) (left right : Book)

def hosts (f : RequestRay) : Book → Bool
  | .leaf g => decide (f=g)
  | .fork b d l r => decide (f.parentBase%d=b%d ∧ d ∣ f.parentStride) && (hosts f l || hosts f r)

def apart (b d : ℕ) (r : RequestRay) :=
  let g := Nat.gcd d r.parentStride
  decide (b%g ≠ r.parentBase%g)

def same (f r : RequestRay) := decide (0 < r.parentStride ∧
  r.sourceBase*r.parentStride+r.sourceStride*f.parentBase =
    f.sourceBase*r.parentStride+r.sourceStride*r.parentBase ∧
  r.sourceStride*f.parentStride=f.sourceStride*r.parentStride)

def accepts (r : RequestRay) : Book → Bool
  | .leaf f => same f r || rawCheck f.parentBase f.parentStride r
  | .fork b d l h => apart b d r || (accepts r l && accepts r h)

private theorem at_mod (a b k d : ℕ) (dv : d ∣ b) : (a+b*k)%d=a%d := by
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left dv k),Nat.add_zero,Nat.mod_mod]

private theorem apart_false {b d : ℕ} {r f : RequestRay} {j t : ℕ}
    (inside : f.parentBase%d=b%d ∧ d ∣ f.parentStride)
    (eqn : parent r t=parent f j) : apart b d r=false := by
  let g := Nat.gcd d r.parentStride
  have congr : f.parentBase%g=b%g := by
    calc f.parentBase%g=(f.parentBase%d)%g := (Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left ..)).symm
         _ = b%g := by rw [inside.1,Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left ..)]
  have h := congrArg (·%g) eqn
  change (r.parentBase+r.parentStride*t)%g=(f.parentBase+f.parentStride*j)%g at h
  rw [at_mod _ _ _ _ (Nat.gcd_dvd_right ..),
      at_mod _ _ _ _ (dvd_trans (Nat.gcd_dvd_left ..) inside.2),congr] at h
  exact decide_eq_false (fun bad => bad h.symm)

private theorem equal_source {f r : RequestRay} {j t : ℕ}
    (tested : same f r=true) (eqn : parent r t=parent f j) : source r t=source f j := by
  obtain ⟨pos,base,step⟩ := of_decide_eq_true tested
  have h : r.parentStride*source r t+r.sourceStride*r.parentBase =
      r.parentStride*source f j+r.sourceStride*r.parentBase := by
    calc _ = r.sourceBase*r.parentStride+r.sourceStride*parent r t := by unfold source parent;ring
         _ = r.sourceBase*r.parentStride+r.sourceStride*f.parentBase+
             (r.sourceStride*f.parentStride)*j := by rw [eqn];unfold parent;ring
         _ = _ := by rw [base,step];unfold source;ring
  exact Nat.eq_of_mul_eq_mul_left pos (Nat.add_right_cancel h)

theorem witness (book : Book) {r f : RequestRay} {j t : ℕ} (accepted : accepts r book=true)
    (member : hosts f book=true) (eqn : parent r t=parent f j)
    (live : drops (source r t) (Nat.size (source r t)) (source r t)=false) :
    source r t=source f j := by
  induction book with
  | leaf g =>
    have hs : f=g := of_decide_eq_true member
    subst g
    rcases (Bool.or_eq_true _ _).mp accepted with h|h
    · exact equal_source h eqn
    · have die := sound h eqn
      rw [live] at die
      contradiction
  | fork b d l h il ih =>
    obtain ⟨ins,wherein⟩ := Bool.and_eq_true_iff.mp member
    have no := apart_false (of_decide_eq_true ins) eqn
    simp only [accepts,no,Bool.false_or,Bool.and_eq_true] at accepted
    rcases (Bool.or_eq_true _ _).mp wherein with left|right
    · exact il accepted.1 left
    · exact ih accepted.2 right

theorem retained {book : Book} (checked : paperRequests.all (fun r => accepts r book)=true)
    {f : RequestRay} (listed : hosts f book=true) (k : ℕ) (issued : S (parent f k)) :
    drops (source f k) (Nat.size (source f k)) (source f k)=false := by
  obtain ⟨r,mem,t,_,eqn,_,live⟩ := sparse_iff.mp issued
  have eqs := witness book (List.all_eq_true.mp checked r mem) listed eqn live
  simpa only [eqs] using live

theorem original {book : Book} (checked : paperRequests.all (fun r => accepts r book)=true)
    {f : RequestRay} (listed : hosts f book=true) (k : ℕ) (pos : 0 < parent f k)
    {P : ℕ → Prop} (inv : ∀ z,P z ↔ P (shortcutStep z))
    (below : TriplingAgreementBelowWith V P (parent f k))
    (funded : drops (source f k) (Nat.size (source f k)) (source f k)=false → Q P (parent f k)) :
    Q P (parent f k) := by
  by_cases issued : S (parent f k)
  · exact funded (retained checked listed k issued)
  · exact outside pos inv below issued

#print axioms witness
#print axioms retained
#print axioms original
end CollatzConjecture.OneFamilyOriginalIssuerSieve
