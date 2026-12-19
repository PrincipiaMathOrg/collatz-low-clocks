import Collatz.Ledger.PowerRayDirected

/-!
# A directed tower comparison yields an eventual common period

The bound for the small input-dependent clock is chosen before
the input itself. The other direction can use arbitrarily large
clocks and turns a positive tower back into the original argument.
-/
namespace CollatzConjecture.PowerRayOneWay
open PowerPairTransfer (Inv)
open PowerRayUniversal (Period)
open PowerRayDirected (Up A move binary)
open PowerRayUnit (Fits powers shift positive)
open PowerRayLift (F)
open PowerBoundaryQuartet (halves)
open Row314TowerZero (minus_line)
set_option maxRecDepth 80000
set_option maxHeartbeats 14200000

variable {P : ℕ → Prop} {x y s k n i j d a b : ℕ}

theorem affine (h : Up P s) (p : 0 < y) (c : y ≡ 1 [MOD 3^s]) :
    P y → P (3*y-2) := by
  have r : 3^s ∣ y-1 := (Nat.modEq_iff_dvd' p).mp c.symm
  obtain ⟨n,u⟩:=r
  have t:=h n
  unfold A at t
  rw [show 1+3^s*n=y by omega,
      show 1+3^(s+1)*n=3*y-2 by rw [pow_succ',Nat.mul_assoc];omega] at t
  exact t

theorem lower (inv : Inv P) (h : Up P s) (p : 0 < x)
    (b : 0 < a) (c : 2^a*x ≡ 1 [MOD 3^s]) : P x → P (3^a*x-1) := by
  intro m
  have l:=affine h (by positivity : 0 < 2^a*x) c ((powers inv a x).mpr m)
  obtain ⟨i,rfl⟩:=Nat.exists_eq_succ_of_ne_zero b.ne'
  have u : 0 < 2^i*x := by positivity
  have t:=minus_line inv i (3*x) (by omega)
  rw [show 3^i*(3*x)=3^(i+1)*x by ring] at t
  rw [show 2^(i+1)*x=2*(2^i*x) by ring,
      show 3*(2*(2^i*x))-2=2*(2^i*(3*x)-1) by
        rw [show 2^i*(3*x)=3*(2^i*x) by ring];omega] at l
  exact t.mp ((halves inv _).mp l)

theorem upper (inv : Inv P) (h : Up P s) (o : x%2=1) (u : x%3≠0)
    (l : s ≤ i) (e : A P i x) : P x := by
  obtain ⟨a,b,c⟩:=WalletTernaryPower.scaled (s+1) 1 x (2*(i+8)+2)
    (Or.inr (by decide)) (by omega)
  have p : 0 < x := by omega
  have g : 0 < 2^a*x := by positivity
  have t : 3^(s+1) ∣ 2^a*x-1 := (Nat.modEq_iff_dvd' g).mp c.symm
  obtain ⟨n,v⟩:=t
  let z:=2^(a-2)*x
  have r : 2^a*x=4*z := by
    unfold z
    calc
      _ = 2^(2+(a-2))*x := by rw [show 2+(a-2)=a by omega]
      _ = _ := by rw [pow_add];ring
  rw [r,pow_succ',Nat.mul_assoc] at v
  have yes : P (1+z) := binary inv h o l e (by omega : 2*(i+8) ≤ a-2)
  have y : A P s n := by
    have q:=PowerSixShort.turn inv (x:=(1+3^s*n)/2) (y:=1+z) (by omega) (by omega)
    have f:=(halves inv _).mpr (q.mpr yes)
    rwa [show 2*((1+3^s*n)/2)=1+3^s*n by omega] at f
  have f:=h n y
  unfold A at f
  rw [show 1+3^(s+1)*n=2^a*x by rw [pow_succ',Nat.mul_assoc];omega] at f
  exact (powers inv _ _).mp f

theorem bounded (s : ℕ) : ∃ M, ∀ x, x%3≠0 →
    ∃ a, s+1 ≤ a ∧ a ≤ M ∧ 2^a*x ≡ 1 [MOD 3^s] := by
  have g : ∀ r : ℕ, ∃ a, s+1 ≤ a ∧
      (r%3≠0 → 2^a*r ≡ 1 [MOD 3^(s+1)]) := by
    intro r
    by_cases u : r%3≠0
    · obtain ⟨i,p,q⟩:=WalletTernaryPower.scaled (s+1) 1 r (s+1)
        (Or.inr (by decide)) (by omega)
      exact ⟨i,p,fun _=>q⟩
    exact ⟨s+1,le_rfl,fun v=>(u v).elim⟩
  choose f hf using g
  refine ⟨(Finset.range (3^(s+1))).sup f,?_⟩
  intro x u
  let r:=x%3^(s+1)
  have j : r%3≠0 := by
    unfold r
    rwa [Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega : s+1≠0))]
  have m : r ∈ Finset.range (3^(s+1)):=Finset.mem_range.mpr (Nat.mod_lt _ (by positivity))
  refine ⟨f r,(hf r).1,Finset.le_sup (f:=f) m,?_⟩
  have z : x ≡ r [MOD 3^(s+1)] := by unfold r Nat.ModEq;simp
  exact ((z.mul_left _).trans ((hf r).2 j)).of_dvd (pow_dvd_pow _ (by omega))

theorem chooseClock (s : ℕ) : ∃ M, ∀ x, x%2=1 → x%3≠0 →
    ∃ a, s+1 ≤ a ∧ a ≤ M ∧ 2^a*x ≡ 1 [MOD 3^s] ∧ Fits (3^a*x) := by
  obtain ⟨B,p⟩:=bounded s
  obtain ⟨d,v,w⟩:=shift s
  refine ⟨B+d,?_⟩
  intro x o u
  obtain ⟨a,l,m,q⟩:=p x u
  rcases PowerRayUnit.cases (PowerRayUnit.odd x a o) w with z|z
  · exact ⟨a,l,by omega,q,z⟩
  have e : 2^(d+a)*x ≡ 1 [MOD 3^s] := by
    rw [pow_add,Nat.mul_assoc]
    simpa only [one_mul] using v.mul q
  rw [←Nat.mul_assoc,←pow_add] at z
  exact ⟨d+a,by omega,by omega,e,z⟩

theorem hit (inv : Inv P) (z : Fits x) : ∃ j ≤ 2, P (x-1) ↔ F P (3^j*x) := by
  rcases z with z|z|z|z
  · exact ⟨0,by decide,PowerRayUnit.gate (j:=4) (r:=9) inv (by decide) (by decide +kernel) z⟩
  · exact ⟨1,by decide,PowerRayUnit.gate (j:=4) (r:=3) inv (by decide) (by decide +kernel) z⟩
  · exact ⟨1,by decide,PowerRayUnit.gate (j:=3) (r:=5) inv (by decide) (by decide +kernel) z⟩
  exact ⟨2,by decide,PowerRayUnit.gate (j:=3) (r:=7) inv (by decide) (by decide +kernel) z⟩

def OddLine (P : ℕ → Prop) (B : ℕ) := ∀ k, B ≤ k → ∀ x, x%2=1 → x%3≠0 →
   (A P k x ↔ P x)

theorem recover (inv : Inv P) (h : Up P s) : ∃ B, s ≤ B ∧ OddLine P B := by
  obtain ⟨M,m⟩:=chooseClock s
  refine ⟨s+M+2,by omega,?_⟩
  intro i b x o u
  refine ⟨upper inv h o u (by omega),?_⟩
  intro yes
  obtain ⟨a,l,z,t,f⟩:=m x o u
  obtain ⟨j,c,r⟩:=hit inv f
  rw [←Nat.mul_assoc,←pow_add] at r
  have v:=r.mp (lower inv h (by omega) (by omega) t yes)
  exact move h (by omega : s ≤ j+a) (by omega) x v

theorem twice (inv : Inv P) (h : Up P s) (f : s ≤ b) (g : OddLine P b)
    (o : x%2=1) (u : x%3≠0) (l : b+8 ≤ i) : A P i (2*x) ↔ P (2*x) := by
  rw [halves inv]
  constructor
  · intro m
    exact (g (i+8) (by omega) x o u).mp
      ((PowerRayDirected.switch inv h o (by omega : s ≤ i)).2 m)
  intro m
  exact move h (by omega : s ≤ b+8) l _
    ((PowerRayDirected.switch inv h o f).1 ((g b le_rfl x o u).mpr m))

theorem allUnits (inv : Inv P) (h : Up P s) (f : s ≤ b) (g : OddLine P b)
    (u : x%3≠0) (l : b+8 ≤ i) : A P i x ↔ P x := by
  induction x using Nat.strong_induction_on generalizing i with
  | ind x ih =>
    by_cases o : x%2=1
    · exact g i (by omega) x o u
    by_cases q : x%4=0
    · have a : A P i x ↔ A P (i+1) (x/4) := by
        unfold A
        rw [show 3^i*x=4*(3^i*(x/4)) by
          rw [show 4*(3^i*(x/4))=3^i*(4*(x/4)) by ring, show 4*(x/4)=x by omega],
          PowerRayUniversal.two inv,show 3*(3^i*(x/4))=3^(i+1)*(x/4) by ring]
      have e:=powers inv 2 (x/4)
      rw [show 2^2*(x/4)=x by omega] at e
      exact a.trans ((ih (x/4) (by omega) (i:=i+1) (by omega) (by omega)).trans e.symm)
    have t:=twice inv h f g (x:=x/2) (by omega) (by omega) l
    rwa [show 2*(x/2)=x by omega] at t

theorem iff_up (inv : Inv P) : (∃ s, Period P s) ↔ ∃ s, Up P s := by
  constructor
  · rintro ⟨s,h⟩
    exact ⟨s,fun x=>(PowerRayCollapse.one_period inv h x).mpr⟩
  rintro ⟨s,h⟩
  obtain ⟨b,f,g⟩:=recover inv h
  refine ⟨b+8,(PowerRayTernary.recover_iff inv _).mpr ?_⟩
  exact fun _ l _ u => allUnits inv h f g u l

def Down (P : ℕ → Prop) (s : ℕ) := ∀ x, A P (s+1) x → A P s x

theorem iff_down (inv : Inv P) : (∃ s, Period P s) ↔ ∃ s, Down P s := by
  constructor
  · rintro ⟨s,h⟩
    exact ⟨s,fun x=>(PowerRayCollapse.one_period inv h x).mp⟩
  rintro ⟨s,h⟩
  have r : PowerPairTransfer.Inv (fun x=>¬P x) := fun x=>not_congr (inv x)
  have t : Up (fun x=>¬P x) s := fun x=>mt (h x)
  obtain ⟨i,z⟩:=(iff_up r).mpr ⟨s,t⟩
  refine ⟨i,fun x=>?_⟩
  exact not_iff_not.mp (z x)

#print axioms affine
#print axioms lower
#print axioms upper
#print axioms bounded
#print axioms chooseClock
#print axioms hit
#print axioms recover
#print axioms twice
#print axioms allUnits
#print axioms iff_up
#print axioms iff_down
end CollatzConjecture.PowerRayOneWay
