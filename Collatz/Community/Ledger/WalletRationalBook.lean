import Collatz.Community.Ledger.WalletRationalClockBridge
import Collatz.Community.Ledger.WalletPersistentCut
namespace CollatzConjecture.WalletRationalBook
open AffineMergeChecker (Aff)
open WalletOnlyClockOffset (normal height normal_at)
open WalletSeparateRationalGerm (On At Compatible)
open WalletRationalClockBridge (port)
open RaySynchronousPivot (probe returns)
open WalletPersistentCut (Path)
variable {V : Type*}

private theorem liftPath {P F G : V→V→Prop} (up : ∀ x y,F x y→G x y) {x y : V} (h : Path P F x y) :
    Path P G x y :=by
  induction h with
  | rel i j e=>exact .rel _ _ (e.imp_right (up i j))
  | refl i=>exact .refl _
  | symm i j _ ih=>exact .symm _ _ ih
  | trans i j k _ _ ih jh=>exact .trans _ _ _ ih jh

private theorem divide (f : Aff) (n : ℕ) : 2^(height f+n) ∣ f.s*2^n :=by
  obtain ⟨v,h⟩:=Nat.ordProj_dvd f.s 2
  refine ⟨v,?_⟩
  change f.s*2^n=2^(f.s.factorization 2+n)*v
  calc f.s*2^n=(2^(f.s.factorization 2)*v)*2^n:=congrArg (·*2^n) h
       _=_:=by ring

theorem at_horizon {D Z : ℤ} (odd : D%2=1) (f g : Aff) (n r : ℕ) (ctr : Compatible D Z n r) :
    probe n (port (normal f)) D Z=probe n (port (normal g)) D Z ↔
      On n r (height f+n) (height g+n) f g :=by
  rw [←WalletRationalClockBridge.probe_iff,←WalletSeparateRationalGerm.fixed odd ctr f g (divide f n) (divide g n)]
  unfold At
  rw [normal_at odd,normal_at odd,Nat.add_comm (height f) n,Nat.add_comm (height g) n,
    Function.iterate_add_apply,Function.iterate_add_apply]

def physical (paid : V→V→Prop) (f : V→Aff) (d r : ℕ) (x y : V) :=
  Path paid (fun a b=>∃ i j,On d r i j (f a) (f b)) x y
def fibers (paid : V→V→Prop) (f : V→Aff) (D Z : ℤ) (n : ℕ) (x y : V) :=
  Path paid (fun a b=>probe n (port (normal (f a))) D Z=probe n (port (normal (f b))) D Z) x y

/-- A periodic signed-pivot census decides the complete original finite
paid-edge question, allowing all separate clocks and either orientation.
Every surviving path works on the SAME complete ordinary cylinder. -/
theorem criterion {D Z : ℤ} (odd : D%2=1) (paid : V→V→Prop) (f : V→Aff)
    (pos : ∀ v,0<(f v).s) (k n : ℕ)
    (periodic : ∀ v,returns D k (probe n (port (normal (f v))) D Z)) (x y : V) :
    (∃ d r,Compatible D Z d r ∧ physical paid f d r x y) ↔ fibers paid f D Z n x y :=by
  constructor
  · rintro ⟨d,r,ctr,path⟩
    apply liftPath (P:=paid) (F:=fun a b=>∃ i j,On d r i j (f a) (f b)) _ path
    rintro a b ⟨i,j,ok⟩
    exact (WalletRationalClockBridge.finite odd (f a) (f b) (pos a) (pos b) k n (periodic a) (periodic b)).mp ⟨i,j,d,r,ctr,ok⟩
  · intro graph
    obtain ⟨r,_,ctr⟩:=WalletSeparateRationalGerm.residue odd Z n
    refine ⟨n,r,ctr,?_⟩
    apply liftPath (P:=paid) (F:=fun a b=>probe n (port (normal (f a))) D Z=probe n (port (normal (f b))) D Z) _ graph
    exact fun a b eq=>⟨height (f a)+n,height (f b)+n,(at_horizon odd (f a) (f b) n r ctr).mp eq⟩

/-- A finite ordinary dyadic cover of every natural parameter must pass each
periodic signed checkpoint, even if edges, orientations, and clocks vary
between its charts. -/
theorem mandatory {D Z : ℤ} (odd : D%2=1) (paid : V→V→Prop) (f : V→Aff)
    (pos : ∀ v,0<(f v).s) (k n : ℕ)
    (periodic : ∀ v,returns D k (probe n (port (normal (f v))) D Z)) (x y : V)
    (charts : List (ℕ×ℕ))
    (cover : ∀ t : ℕ,∃ c∈charts,∃ w : ℕ,t=c.2+2^c.1*w)
    (wins : ∀ c∈charts,physical paid f c.1 c.2 x y) : fibers paid f D Z n x y :=by
  let largest:=(charts.map Prod.fst).sum
  obtain ⟨r,_,q,eq⟩:=WalletSeparateRationalGerm.residue odd Z largest
  obtain ⟨c,mem,w,repr⟩:=cover r
  have each (xs : List (ℕ×ℕ)) (a : ℕ×ℕ) (member : a∈xs) : a.1≤(xs.map Prod.fst).sum :=by
    induction xs with
    | nil=>simp at member
    | cons f xs ih=>
      simp only [List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp member with rfl | found
      · omega
      · exact (ih found).trans (Nat.le_add_left ..)
  have deep:c.1≤largest:=each charts c mem
  obtain ⟨extra,len⟩:=Nat.exists_eq_add_of_le deep
  apply (criterion odd paid f pos k n periodic x y).mp
  refine ⟨c.1,c.2,⟨D*w+2^extra*q,?_⟩,wins c mem⟩
  rw [eq,repr,len];push_cast;ring

#print axioms mandatory
#print axioms at_horizon
#print axioms criterion
end CollatzConjecture.WalletRationalBook
