import Collatz.Community.Ledger.WalletCriticalDualPorts
namespace CollatzConjecture.WalletBoundedDonorClocks
local notation "T" => shortcutStep
structure Port where
  base:ℕ
  slope:ℕ
def val (p:Port) (t:ℕ):ℕ:=p.base+p.slope*t
def input (p:Port) (q t:ℕ):ℕ:=p.base+2^q*p.slope*t
def Edge (p z:Port) (q j t:ℕ):Prop:=T^[j] (input p q t)=val z t
def Full (p z:Port) (q j:ℕ):Prop:=∀t,Edge p z q j t
def residual (p z:Port) (q j t:ℕ):Prop:=Edge p z q j t ∧ ¬ Full p z q j
private theorem cut (p:Port) (q j r i:ℕ):
    T^[j] (input p q (r+2^(j-q)*i))=T^[j] (input p q r)+
      2^(q-j)*(3^(shortcutOddCount j (input p q r))*p.slope)*i:=by
  have eq:2^q*2^(j-q)=(2^j*2^(q-j):ℕ):=by
    rw [←pow_add,←pow_add];congr 1;omega
  have arg:input p q (r+2^(j-q)*i)=input p q r+2^j*(2^(q-j)*p.slope*i):=by
    unfold input
    calc
      _=p.base+2^q*p.slope*r+((2^q*2^(j-q))*p.slope*i):=by ring
      _=_:=by rw [eq];ring
  rw [arg,shortcutIterate_add_pow,shortcutSlope_eq_three_pow];ring
private theorem base_slope {x y a b i k:ℕ} (lt:i<k)
    (e:x+a*i=y+b*i) (f:x+a*k=y+b*k):x=y ∧ a=b:=by
  have de:k=i+(k-i):=by omega
  rw [de,Nat.mul_add,Nat.mul_add] at f
  have ab:a*(k-i)=b*(k-i):=by omega
  have same:=Nat.eq_of_mul_eq_mul_right (show 0<k-i by omega) ab
  rw [same] at e
  exact ⟨by omega,same⟩
private theorem valuation (a:ℕ) {v:ℕ} (odd:Odd v):(2^a*v).factorization 2=a:=by
  rw [Nat.factorization_mul (by positivity) odd.pos.ne',Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd odd.not_two_dvd_nat]
  simp [Nat.factorization_pow,Nat.Prime.factorization_self Nat.prime_two]
theorem rigidity {p z:Port} (sp:Odd p.slope) (sz:Odd z.slope) {q j r i k:ℕ} (short:r<2^(j-q)) (lt:i<k)
    (a:Edge p z q j (r+2^(j-q)*i)) (b:Edge p z q j (r+2^(j-q)*k)):
    j=q ∧ Full p z q j:=by
  have chart (n:ℕ) (hit:Edge p z q j (r+2^(j-q)*n)):
      T^[j] (input p q r)+2^(q-j)*(3^(shortcutOddCount j (input p q r))*p.slope)*n
      =val z r+(2^(j-q)*z.slope)*n:=by
    unfold Edge at hit;rw [cut] at hit;unfold val at hit ⊢;rw [hit];ring
  obtain ⟨base,step⟩:=base_slope lt (chart i a) (chart k b)
  have eq:=congrArg (fun m:ℕ=>m.factorization 2) step
  rw [valuation _ ((show Odd (3^(shortcutOddCount j (input p q r))) from (by decide:Odd 3).pow).mul sp),valuation _ sz] at eq
  have clk:j=q:=by omega
  subst j
  simp only [Nat.sub_self,pow_zero,one_mul] at short base step
  have zero:r=0:=by omega
  subst r
  refine ⟨rfl,fun n=>?_⟩
  have aff:=cut p q q 0 n
  simp only [Nat.sub_self,pow_zero,one_mul,Nat.zero_add] at aff
  unfold Edge
  rw [aff,base,step]
  simp [val]
theorem exceptional {p z:Port} (sp:Odd p.slope) (sz:Odd z.slope) (q j:ℕ) (times:Finset ℕ)
    (h:∀t∈times,residual p z q j t):times.card≤2^(j-q):=by
  classical
  rw [←Finset.card_range (2^(j-q))]
  apply Finset.card_le_card_of_injOn (fun t=>t%2^(j-q))
  · intro t _;exact Finset.mem_range.mpr (Nat.mod_lt _ (by positivity))
  · intro t ht v hv modEq
    by_contra ne
    let m:ℕ:=2^(j-q)
    have sm:t%m < m :=Nat.mod_lt _ (by dsimp [m];positivity)
    have st:t%m+m*(t/m)=t:=Nat.mod_add_div _ _
    have sv:t%m+m*(v/m)=v:=by rw [show t%m=v%m from modEq];exact Nat.mod_add_div _ _
    have a:Edge p z q j (t%m+2^(j-q)*(t/m)):=by change Edge p z q j (t%m+m*(t/m));rw [st];exact (h t ht).1
    have b:Edge p z q j (t%m+2^(j-q)*(v/m)):=by change Edge p z q j (t%m+m*(v/m));rw [sv];exact (h v hv).1
    have dv:t/m≠v/m:=by intro eq;rw [eq] at st;exact ne (st.symm.trans sv)
    rcases lt_or_gt_of_ne dv with lt|gt
    · exact (h t ht).2 (rigidity sp sz sm lt a b).2
    · exact (h t ht).2 (rigidity sp sz sm gt b a).2
#print axioms exceptional
end CollatzConjecture.WalletBoundedDonorClocks

namespace CollatzConjecture.WalletWholeClockBudget
open WalletBoundedDonorClocks (Port Edge Full residual exceptional)
noncomputable section
open scoped Classical
def mass (q H:ℕ):=∑j∈Finset.range (H+1),2^(j-q)
def reach (p z:Port) (q H:ℕ) (A:Finset ℕ):=A.filter fun t=>∃j≤H,residual p z q j t
theorem scalar (p z:Port) (sp:Odd p.slope) (sz:Odd z.slope) (q H:ℕ) (A:Finset ℕ):
    (reach p z q H A).card ≤ mass q H:=by
  let f (j:ℕ):=A.filter (residual p z q j)
  have inc:reach p z q H A⊆(Finset.range (H+1)).biUnion f:=by
    intro t hit
    obtain ⟨ha,j,le,mem⟩:=Finset.mem_filter.mp hit
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr (by omega),Finset.mem_filter.mpr ⟨ha,mem⟩⟩
  apply (Finset.card_le_card inc).trans (Finset.card_biUnion_le.trans _)
  exact Finset.sum_le_sum (fun j _=>exceptional sp sz q j _ (fun _ m=>(Finset.mem_filter.mp m).2))
def Linked (p z:Bool→Port) (q H t:ℕ):Prop:=∃b i j,i≤H ∧ j≤H ∧ Edge (p false) (z b) q i t ∧ Edge (p true) (z (!b)) q j t
theorem pair (p z:Bool→Port) (sp:∀b,Odd (p b).slope) (sz:∀b,Odd (z b).slope) (q H:ℕ)
    (noBook:∀b i j,¬(Full (p false) (z b) q i ∧ Full (p true) (z (!b)) q j))
    (A:Finset ℕ):(A.filter (Linked p z q H)).card≤4*mass q H:=by
  let f (b c:Bool):=reach (p b) (z c) q H A
  let pool:=(Finset.univ:Finset Bool).biUnion fun b=>(Finset.univ:Finset Bool).biUnion fun c=>f b c
  have inc:A.filter (Linked p z q H)⊆pool:=by
    intro t mem
    obtain ⟨ha,b,i,j,li,lj,hi,hj⟩:=Finset.mem_filter.mp mem
    have ex:residual (p false) (z b) q i t ∨ residual (p true) (z (!b)) q j t:=by
      by_cases a:Full (p false) (z b) q i
      · exact Or.inr ⟨hj,fun c=>noBook b i j ⟨a,c⟩⟩
      · exact Or.inl ⟨hi,a⟩
    rcases ex with x|x
    · exact Finset.mem_biUnion.mpr ⟨false,Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ _,Finset.mem_filter.mpr ⟨ha,i,li,x⟩⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨true,Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨!b,Finset.mem_univ _,Finset.mem_filter.mpr ⟨ha,j,lj,x⟩⟩⟩
  apply (Finset.card_le_card inc).trans (Finset.card_biUnion_le.trans _)
  calc
    _≤∑b:Bool,∑c:Bool,mass q H:=by
      apply Finset.sum_le_sum;intro b _
      exact Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun c _=>scalar _ _ (sp b) (sz c) q H A))
    _=_:=by simp;omega
#print axioms scalar
#print axioms pair
end
end CollatzConjecture.WalletWholeClockBudget
