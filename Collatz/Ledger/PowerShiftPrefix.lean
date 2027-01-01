import Collatz.Ledger.PowerShiftData
import Collatz.Community.Ledger.WalletBottomFork

/-!
# A consecutive prefix of the moving tower

Write 27x+1 as 2^h r. With P(9x) and only earlier trit rules
we recover every positive 3^a r-1 for a+9 ≤ h. The two odd
shifts suffice to interpolate the intermediate even shifts.
-/
namespace CollatzConjecture.PowerShiftPrefix
open PowerShiftData
open PowerShiftWalk (Ready)
open PowerTritFirst (Prior interval)
open PowerShortTree (val)
open PowerPairTransfer (Inv)
open PowerRayTernary (oddStep)
open Row314TowerZero (zero_line minus_line)
open WalletBottomFork (adjacent shift fork)
set_option maxHeartbeats 6200000
set_option maxRecDepth 65000

structure Start (P : ℕ → Prop) (x : ℕ) : Prop where
  inv : Inv P
  one : P 1
  prior : Prior P x
  odd : x%2=1
  seed : P (9*x)

variable {P : ℕ → Prop} {x q A B j t a h r u : ℕ}

theorem Start.peel (s : Start P x) (e : 2^j*t=27*x+1) : P t := by
  have l:=(oddStep s.inv (x:=9*x) (by have := s.odd;omega)).mp s.seed
  apply (zero_line s.inv j t).mp
  rwa [e,show 27*x+1=1+3*(9*x) by omega]

theorem Start.use_row (s : Start P x) (g : Ready q A B) (e : q*t=27*x+1)
    (k : q=2^j) (u : ℕ) (v : t=A*u+B+1) : P (t-1) := by
  have p:=s.peel (j:=j) (t:=t) (by rw [←k,e])
  subst t
  rw [Nat.add_sub_cancel]
  exact g u x e P s.inv s.one s.prior p

theorem residue (c : ℕ) (p : c<27) (v : (c*q)%27=1)
    (e : q*t=27*x+1) : t%27=c := by
  have w : (c*q)*t%27=c := by
    rw [Nat.mul_assoc,e, Nat.mul_add, mul_one,
      show c*(27*x)=27*(c*x) by ring,Nat.add_comm,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt p]
  rwa [Nat.mul_mod,v,one_mul,Nat.mod_mod] at w

theorem Start.nine (s : Start P x) (e : 512*t=27*x+1) : P (t-1) := by
  have z:=residue (q:=512) 26 (by decide) (by decide) e
  obtain ⟨n,p⟩ : ∃ n, t=27*n+26 := ⟨t/27,by clear e;omega⟩
  clear z
  by_cases b : n%2=1
  · exact s.use_row Row9_52.all e (j:=9) rfl (n/2) (by clear e;omega)
  by_cases d : n%4=2
  · exact s.use_row Row9_79.all e (j:=9) rfl (n/4) (by clear e;omega)
  exact s.use_row Row9_25.all e (j:=9) rfl (n/4) (by clear e;omega)

theorem Start.eleven (s : Start P x) (e : 2048*t=27*x+1) : P (t-1) := by
  have z:=residue (q:=2048) 20 (by decide) (by decide) e
  obtain ⟨n,p⟩ : ∃ n, t=27*n+20 := ⟨t/27,by clear e;omega⟩
  clear z
  by_cases b : n%2=1
  · exact s.use_row Row11_46.all e (j:=11) rfl (n/2) (by clear e;omega)
  by_cases d : n%4=0
  · exact s.use_row Row11_19.all e (j:=11) rfl (n/4) (by clear e;omega)
  exact s.use_row Row11_73.all e (j:=11) rfl (n/4) (by clear e;omega)

theorem interpolate (i : Inv P) (p : 0 < t) (l : P (t-1)) (g : P (4*t-1)) :
    P (2*t-1) := by
  apply (shift i p).mpr
  rcases fork i p with f|f
  · exact f.mpr l
  apply f.mpr
  rw [show 9*t=3*(3*t) by omega]
  apply (shift i (w:=3*t) (by omega)).mp
  rw [show 2*(3*t)=3*(2*t) by omega]
  apply (shift i (w:=2*t) (by omega)).mp
  rwa [show 2*(2*t)=4*t by omega]

theorem Start.ten (s : Start P x) (e : 1024*t=27*x+1) : P (t-1) := by
  have k:=residue (q:=1024) 13 (by decide) (by decide) e
  have f:=s.nine (t:=2*t) (by clear k;omega)
  have hi : 1 < t := by clear e;omega
  by_cases a : t%2=0
  · obtain ⟨u,g⟩:∃ u, t=2*u := ⟨t/2,by clear k e;omega⟩
    subst t
    clear k a
    exact interpolate s.inv (t:=u) (by omega) (s.eleven (t:=u) (by omega))
      (by rwa [show 4*u=2*(2*u) by omega])
  by_cases b : t%4=3
  · exact (adjacent s.inv b).mpr ((shift s.inv (w:=t) (by clear k e;omega)).mp f)
  by_cases c : t%8=5
  · obtain ⟨n,p⟩ : ∃ n, t=27*n+13 := ⟨t/27,by clear e a b c;omega⟩
    exact s.use_row Row10_12.all e (j:=10) rfl (n/8) (by clear e a b k;omega)
  clear k
  obtain ⟨u,g⟩:∃ u, t-1=2^3*u := ⟨(t-1)/8,by clear e;omega⟩
  clear a b c
  rw [g,zero_line s.inv]
  exact interval s.inv s.one s.prior (by clear e;omega) (by omega)

theorem Start.far (s : Start P x) (m : 13 ≤ j) (e : 2^j*t=27*x+1)
    (p : 1 < t) : P (t-1) := by
  have w:=Nat.mul_le_mul_right t (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) m)
  rw [e] at w
  exact interval s.inv s.one s.prior (by omega) (by omega)

theorem Start.twelve (s : Start P x) (e : 4096*t=27*x+1) (p : 1 < t) :
    P (t-1) := by
  have k:=residue (q:=4096) 10 (by decide) (by decide) e
  by_cases a : t%2=0
  · obtain ⟨u,g⟩:∃ u, t=2*u := ⟨t/2,by clear k e;omega⟩
    subst t
    clear a
    have z : 1 < u := by clear e;omega
    clear k
    exact interpolate s.inv (t:=u) (by omega)
      (s.far (t:=u) (j:=13) le_rfl (by omega) z)
      (s.eleven (by omega))
  clear k
  obtain ⟨u,g⟩:∃ u, t-1=2^1*u := ⟨(t-1)/2,by clear e;omega⟩
  clear a
  rw [g,zero_line s.inv]
  exact interval s.inv s.one s.prior (by omega) (by omega)

theorem Start.all (s : Start P x) (m : 9 ≤ j) (e : 2^j*t=27*x+1) (p : 1 < t) :
    P (t-1) := by
  rcases (show j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ 13 ≤ j by omega) with rfl|rfl|rfl|rfl|k
  · exact s.nine e
  · exact s.ten e
  · exact s.eleven e
  · exact s.twelve e p
  exact s.far k e p

theorem Start.tower (s : Start P x) (e : 2^h*r=27*x+1)
    (p : 0 < r) (m : a+9 ≤ h) (u : 1 < 2^a*r) : P (3^a*r-1) := by
  apply (minus_line s.inv a r p).mp
  refine s.all (j:=h-a) (by omega) ?_ u
  rw [←mul_assoc,←pow_add,Nat.sub_add_cancel (by omega : a ≤ h),e]

#print axioms Start.peel
#print axioms Start.use_row
#print axioms residue
#print axioms Start.nine
#print axioms Start.eleven
#print axioms interpolate
#print axioms Start.ten
#print axioms Start.far
#print axioms Start.twelve
#print axioms Start.all
#print axioms Start.tower
end CollatzConjecture.PowerShiftPrefix
