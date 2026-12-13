import Collatz.Community.Ledger.NativeUpperProfileData
namespace CollatzConjecture.NativeUpperProfileSieve
open NativeUpperProfileData (buyers Covered)
open HeavyLockOwnerCover (apart apart_sound)
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
def charts : ℕ→List (ℕ×ℕ)
  | 16=>[(1713966178934098,6847565144260608),(2474806750518610,20542695432781824),(3262650918149458,4874877920083968),(3996487893687634,6847565144260608),(4448979991436626,6847565144260608),(6731501706190162,6847565144260608),(9716909339614546,164341563462254592),(15803633912290642,54780521154084864),(18904950851542354,20542695432781824),(52323981348347218,54780521154084864),(53478636174482770,184884258895036416),(62325636844264786,184884258895036416),(781346143773695314,1663958330055327744),(2690968141973986642,2958148142320582656)]
  | 17=>[(1713966178934098,6847565144260608),(2474806750518610,20542695432781824),(3996487893687634,6847565144260608),(8137528838233426,9749755840167936),(53478636174482770,184884258895036416),(781346143773695314,1663958330055327744),(2690968141973986642,2958148142320582656)]
  | 18=>[(1713966178934098,6847565144260608),(2474806750518610,20542695432781824),(3996487893687634,6847565144260608),(17887284678401362,19499511680335872),(53478636174482770,184884258895036416),(781346143773695314,1663958330055327744),(2690968141973986642,2958148142320582656)]
  | 19=>[(37386796358737234,38999023360671744),(53478636174482770,184884258895036416),(781346143773695314,1663958330055327744),(2690968141973986642,2958148142320582656)]
  | 20=>[(37386796358737234,77998046721343488),(53478636174482770,184884258895036416),(2690968141973986642,2958148142320582656)]
  | 21=>[(53478636174482770,184884258895036416),(115384843080080722,155996093442686976)]
  | 22=>[(53478636174482770,184884258895036416),(115384843080080722,311992186885373952)]
  | 23=>[(53478636174482770,184884258895036416),(115384843080080722,623984373770747904)]
  | 24=>[(53478636174482770,184884258895036416),(115384843080080722,1247968747541495808)]
  | 25=>[(1363353590621576530,2495937495082991616)]
  | _=>[]
def digits : ℕ→List (ℕ×ℕ)
  | 16=>[(0,1)]
  | 17=>[(0,1),(1,2)]
  | 18=>[(0,1),(3,4)]
  | 19=>[(0,1),(7,8)]
  | 20=>[(0,1),(7,16)]
  | 21=>[(0,1),(23,32)]
  | 22=>[(0,1),(23,64)]
  | 23=>[(0,1),(23,128)]
  | 24=>[(0,1),(23,256)]
  | 25=>[(279,512)]
  | _=>[]
def E (b : ℕ) := 940+6561*(b/576)
def slope (f : ℕ×ℕ) := 6561*(f.2/576)
def Covers (H b : ℕ) := ∃ f∈charts H,∃ z,b=f.1+f.2*z
def valid (H : ℕ) (f : ℕ×ℕ) := apart (E f.1) (slope f) 0 (2^H) || (digits H).any (fun v=>decide
  (v.1<v.2 ∧ v.2=2^H/(2^H).gcd (slope f) ∧ (E f.1+slope f*v.1)%2^H=0 ∧ (f.1+f.2*v.1,f.2*v.2)∈charts H))
theorem audited {H : ℕ} (low : 16≤H) (high : H≤25) : buyers.all (valid H)=true :=by
  interval_cases H <;> decide +kernel
private theorem grade {f : ℕ×ℕ} (mem : f∈buyers) (k : ℕ) : E (f.1+f.2*k)=E f.1+slope f*k :=by
  have flag : buyers.all (fun f=>decide (f.2%576=0))=true :=by decide +kernel
  have div:=of_decide_eq_true (List.all_eq_true.mp flag f mem)
  have mul : f.2=576*(f.2/576) :=by have co:=Nat.mod_add_div f.2 576; omega
  have quo : (f.1+f.2*k)/576=f.1/576+(f.2/576)*k :=by
    calc (f.1+f.2*k)/576 = (f.1+576*((f.2/576)*k))/576 := by nth_rewrite 1 [mul];rw [Nat.mul_assoc]
         _ = _ := Nat.add_mul_div_left _ _ (by decide : 0<576)
  unfold E slope
  rw [quo];ring

theorem sift {b H : ℕ} (src : Covered b) (lo : 16≤H) (hi : H≤25) (lock : 2^H∣E b) :
    Covers H b :=by
  obtain ⟨f,mem,k,rfl⟩:=src
  have checked:=List.all_eq_true.mp (audited lo hi) f mem
  rw [grade mem] at lock
  have phase:=Nat.mod_eq_zero_of_dvd lock
  rcases Bool.or_eq_true_iff.mp checked with away|yes
  · have natp : (E f.1+slope f*k)%slope f=E f.1%slope f :=by simp [Nat.add_mod]
    have locked : (E f.1+slope f*k)%2^H=0%2^H :=by simpa using phase
    rw [apart_sound natp locked] at away
    contradiction
  obtain ⟨v,_,ok⟩:=List.any_eq_true.mp yes
  obtain ⟨bound,period,start,entry⟩:=of_decide_eq_true ok
  have eqv : Nat.ModEq (2^H) (E f.1+slope f*k) (E f.1+slope f*v.1) :=phase.trans start.symm
  have addr : k%v.2=v.1 :=by
    rw [←Nat.mod_eq_of_lt bound,period]
    exact (eqv.add_left_cancel' (E f.1)).cancel_left_div_gcd (by positivity)
  have rebase : k=v.1+v.2*(k/v.2) :=by rw [←addr];exact (Nat.mod_add_div ..).symm
  refine ⟨_,entry,k/v.2,?_⟩
  change f.1+f.2*k=(f.1+f.2*v.1)+(f.2*v.2)*(k/v.2)
  nth_rewrite 1 [rebase];ring

theorem counts : ((List.range 10).map (fun z=>(charts (16+z)).length))=[14,7,7,4,3,2,2,2,2,1] :=by decide +kernel
theorem two {b : ℕ} (hit : Covers 21 b) :
    (∃ z,b=115384843080080722+155996093442686976*z) ∨ (∃ z,b=53478636174482770+184884258895036416*z) :=by
  obtain ⟨f,mem,k,eq⟩:=hit
  simp only [charts,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact .inr ⟨k,eq⟩
  · exact .inl ⟨k,eq⟩
#print axioms sift
#print axioms counts
#print axioms two
end CollatzConjecture.NativeUpperProfileSieve
