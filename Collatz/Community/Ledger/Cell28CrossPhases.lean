import Collatz.Community.Ledger.Cell28CrossRays
import Collatz.Community.Ledger.Cell28LoopRays
import Collatz.Community.Ledger.Cell28AllTicketMergers
namespace CollatzConjecture.Cell28CrossPhases
open Function
open Cell28CrossRays (spacing scale period)
open private start from Collatz.Community.Ledger.Cell28CrossRays
set_option maxHeartbeats 2300000
set_option maxRecDepth 18000

private theorem onto (w rate d r : ℕ) (cop : Nat.Coprime rate 2) :
    ∃ a,(w+rate*a) % 2^d=r % 2^d := by
  let n:=2^d
  have hn : 0<n := Nat.two_pow_pos d
  have le : w≤n*w := Nat.le_mul_of_pos_left w hn
  obtain ⟨a,_,hit⟩:=Nat.exists_mul_mod_eq_of_coprime (n*w-w+r) (cop.pow_right d) (Nat.ne_of_gt hn)
  have v : rate*a ≡ n*w-w+r [MOD n] := hit
  have h := (Nat.ModEq.refl w).add v
  rw [show w+(n*w-w+r)=r+n*w by omega] at h
  change (w+rate*a)%n=(r+n*w)%n at h
  rw [Nat.add_mul_mod_self_left] at h
  exact ⟨a,h⟩

/-- Every binary address of the helper coordinate occurs on a full progression at every loop depth. -/
theorem address (j d r : ℕ) : ∃ t,∀ z,∃ m w,
    Cell28Triangle.x (t+period j*2^d*z)=11+spacing j*m ∧
    scale j*m=4065589829+2147483648*w ∧ w%2^d=r%2^d := by
  obtain ⟨t,m,w,x,p⟩:=start j
  let s:=12157665459056928801
  have cop : Nat.Coprime (scale j*s) 2 :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide : Nat.Coprime 27 2)
      ((by decide : Nat.Coprime 3 2).pow_left j)) (by decide)
  obtain ⟨a,h⟩:=onto w (scale j*s) d r cop
  use t+period j*a
  intro z
  let q:=a+2^d*z
  use m+s*(2147483648*q),w+(scale j*s)*q
  constructor
  · rw [show t+period j*a+period j*2^d*z=t+period j*q by dsimp [q];ring]
    unfold Cell28Triangle.x at x ⊢
    unfold period
    rw [Nat.mul_add,←Nat.add_assoc,x]
    dsimp [s]
    ring
  constructor
  · rw [Nat.mul_add,p]
    ring
  · rw [show w+scale j*s*q=(w+scale j*s*a)+2^d*(scale j*s*z) by dsimp [q];ring,
        Nat.add_mul_mod_self_left,h]

theorem merged_each (j : ℕ) : ∃ t,∀ z,let b:=TwoHelperCatalog.B 4 (t+period j*4*z)
    shortcutStep^[27+(61+2*j)] b=shortcutStep^[27+(61+2*j)] (9*b-1) := by
  obtain ⟨t,all⟩:=address j 2 3
  refine ⟨t,fun z=>?_⟩
  let v:=t+period j*4*z
  obtain ⟨m,w,x,p,modw⟩:=all z
  change Cell28Triangle.x v=11+spacing j*m at x
  unfold spacing at x
  unfold scale at p
  rw [Nat.mul_assoc] at x p
  have sc:=Cell28CrossLoop.contacts v j m w x p
  have wmod : w%4=3 := modw
  have addr : Cell28CrossLoop.helper w=Cell28AllTicketMergers.start (Cell28AllTicketMergers.selected 1)+
      Cell28AllTicketMergers.step (Cell28AllTicketMergers.selected 1)*(w/4) := by
    change 571723570+301989888*w=1477693234+1207959552*(w/4)
    omega
  exact Cell28AllTicketMergers.reached 1 _ (61+2*j) addr sc

private theorem odd_input (k m w : ℕ) (h : k*m=4065589829+2147483648*w) : ¬2∣m := by
  intro d
  have e:=dvd_mul_of_dvd_right d k
  rw [h] at e
  omega

theorem opposite_disjoint {j k t : ℕ} (ordinary : Cell28LoopRays.onRay t j)
    (crossed : Cell28CrossRays.onRay t k) : False := by
  obtain ⟨m,w,x,p⟩:=ordinary
  obtain ⟨n,y,z,f⟩:=crossed
  have left:=odd_input _ m w p
  have right:=odd_input _ n y f
  by_cases le : j≤k
  · have factor : spacing k=Cell28LoopRays.spacing j*(2*4^(k-j)) := by
      unfold spacing Cell28LoopRays.spacing
      conv_lhs => rw [show k=j+(k-j) by omega,pow_add]
      ring
    rw [factor] at z
    have eq : Cell28LoopRays.spacing j*m=Cell28LoopRays.spacing j*((2*4^(k-j))*n) := by rw [←Nat.mul_assoc];omega
    have pos : 0<Cell28LoopRays.spacing j := by unfold Cell28LoopRays.spacing;positivity
    have mm:=Nat.eq_of_mul_eq_mul_left pos eq
    apply left
    exact ⟨4^(k-j)*n,by rw [mm];ring⟩
  have factor : Cell28LoopRays.spacing j=spacing k*(2*4^(j-(k+1))) := by
    unfold spacing Cell28LoopRays.spacing
    conv_lhs => rw [show j=k+1+(j-(k+1)) by omega,pow_add,pow_succ]
    ring
  rw [factor] at x
  have eq : spacing k*n=spacing k*((2*4^(j-(k+1)))*m) := by rw [←Nat.mul_assoc];omega
  have pos : 0<spacing k := by unfold spacing;positivity
  have nn:=Nat.eq_of_mul_eq_mul_left pos eq
  apply right
  exact ⟨4^(j-(k+1))*m,by rw [nn];ring⟩

#print axioms opposite_disjoint
#print axioms address
#print axioms merged_each
end CollatzConjecture.Cell28CrossPhases
