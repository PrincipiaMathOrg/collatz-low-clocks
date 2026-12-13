import Collatz.Community.Ledger.WalletSoleLockPurchases
namespace CollatzConjecture.WalletWholeCalledExit
open private short combine from Collatz.Community.Ledger.WalletSoleLockPurchases
local notation "T" => shortcutStep
set_option maxRecDepth 14000
set_option maxHeartbeats 1500000
def B (v : ℕ) :=31006714834+32614907904*v
def O (v : ℕ) :=139530216754+146767085568*v
def Y (v : ℕ) :=2416530168341+2541865828329*v
private theorem buyerUpper (k : ℕ) : T^[27] (279060433505+293534171136*k)=Y k :=by
  have p8:=short (a:=279060433505) (s:=293534171136) (j:=8) (b:=264889395868) (z:=278628139008) (by decide +kernel)
  have p16:=short (a:=264889395868) (s:=278628139008) (j:=8) (b:=251437981238) (z:=264479053824) (by decide +kernel)
  have p24:=short (a:=251437981238) (s:=264479053824) (j:=8) (b:=716008938767) (z:=753145430616) (by decide +kernel)
  have p27:=short (a:=716008938767) (s:=753145430616) (j:=3) (b:=2416530168341) (z:=2541865828329) (by decide +kernel)
  exact ((combine (combine (combine p8 p16) p24) p27) k).trans (by unfold Y;ring)
private theorem ownerUpper (k : ℕ) : T^[26] (1255771950785+1320903770112*k)=Y k :=by
  have p8:=short (a:=1255771950785) (s:=1320903770112) (j:=8) (b:=397334093804) (z:=417942208512) (by decide +kernel)
  have p16:=short (a:=397334093804) (s:=417942208512) (j:=8) (b:=125718990619) (z:=132239526912) (by decide +kernel)
  have p24:=short (a:=125718990619) (s:=132239526912) (j:=8) (b:=1074013408151) (z:=1129718145924) (by decide +kernel)
  have p26:=short (a:=1074013408151) (s:=1129718145924) (j:=2) (b:=2416530168341) (z:=2541865828329) (by decide +kernel)
  exact ((combine (combine (combine p8 p16) p24) p26) k).trans (by unfold Y;ring)
theorem common (v : ℕ) : T^[27] (9*B v-1)=Y v ∧ T^[26] (9*O v-1)=Y v :=by
  have a:9*B v-1=279060433505+293534171136*v :=by unfold B;omega
  have b:9*O v-1=1255771950785+1320903770112*v :=by unfold O;omega
  rw [a,b];exact ⟨buyerUpper v,ownerUpper v⟩
private theorem cashword0 (k : ℕ) : T^[19] (383135310968370182+1332669751402954752*k)=129454175819614178+450283905890997363*k :=by
  have p8:=short (a:=383135310968370182) (s:=1332669751402954752) (j:=8) (b:=40408802328695293) (z:=140555012843280384) (by decide +kernel)
  have p16:=short (a:=40408802328695293) (s:=140555012843280384) (j:=8) (b:=115070378506323713) (z:=400252360791997656) (by decide +kernel)
  have p19:=short (a:=115070378506323713) (s:=400252360791997656) (j:=3) (b:=129454175819614178) (z:=450283905890997363) (by decide +kernel)
  exact (combine (combine p8 p16) p19) k
private theorem donorword0 (k : ℕ) : T^[23] (8409005453352431+29249267520503808*k)=129454175819614178+450283905890997363*k :=by
  have p8:=short (a:=8409005453352431) (s:=29249267520503808) (j:=8) (b:=71837870806569410) (z:=249875578388054016) (by decide +kernel)
  have p16:=short (a:=71837870806569410) (s:=249875578388054016) (j:=8) (b:=68189853929673311) (z:=237186584173035648) (by decide +kernel)
  have p23:=short (a:=68189853929673311) (s:=237186584173035648) (j:=7) (b:=129454175819614178) (z:=450283905890997363) (by decide +kernel)
  exact (combine (combine p8 p16) p23) k
private theorem leaf0 (k : ℕ) : ∃ n j : ℕ,0<n ∧ n≤2*B (150729+524288*k) ∧ T^[j] n=T^[19] (Y (150729+524288*k)) :=by
  refine ⟨8409005453352431+29249267520503808*k,23,by omega,by unfold B;omega,?_⟩
  have eq : Y (150729+524288*k)=383135310968370182+1332669751402954752*k :=by unfold Y;ring
  rw [eq]
  exact (donorword0 k).trans (cashword0 k).symm
private theorem cashword1 (k : ℕ) : T^[19] (1049470186669847558+1332669751402954752*k)=118198709588370953+150094635296999121*k :=by
  have p8:=short (a:=1049470186669847558) (s:=1332669751402954752) (j:=8) (b:=110686308750335485) (z:=140555012843280384) (by decide +kernel)
  have p16:=short (a:=110686308750335485) (s:=140555012843280384) (j:=8) (b:=315196558902322541) (z:=400252360791997656) (by decide +kernel)
  have p19:=short (a:=315196558902322541) (s:=400252360791997656) (j:=3) (b:=118198709588370953) (z:=150094635296999121) (by decide +kernel)
  exact (combine (combine p8 p16) p19) k
private theorem donorword1 (k : ℕ) : T^[7] (20753682890687903+26354064908115072*k)=118198709588370953+150094635296999121*k :=by
  have p7:=short (a:=20753682890687903) (s:=26354064908115072) (j:=7) (b:=118198709588370953) (z:=150094635296999121) (by decide +kernel)
  exact p7 k
private theorem leaf1 (k : ℕ) : ∃ n j : ℕ,0<n ∧ n≤2*B (412873+524288*k) ∧ T^[j] n=T^[19] (Y (412873+524288*k)) :=by
  refine ⟨20753682890687903+26354064908115072*k,7,by omega,by unfold B;omega,?_⟩
  have eq : Y (412873+524288*k)=1049470186669847558+1332669751402954752*k :=by unfold Y;ring
  rw [eq]
  exact (donorword1 k).trans (cashword1 k).symm
theorem whole (k : ℕ) : ∃ n j : ℕ,0<n ∧ n≤2*B (150729+262144*k) ∧
    T^[j] n=T^[19] (Y (150729+262144*k)) :=by
  by_cases h : k%2=0
  · rw [show 150729+262144*k=150729+524288*(k/2) by omega];exact leaf0 (k/2)
  · rw [show 150729+262144*k=412873+524288*(k/2) by omega];exact leaf1 (k/2)

private theorem invariant (x : ℕ) : ReachesOne x↔ReachesOne (T x) :=
  (reachesOne_iff_shortcut x).trans ((shortcutReachesOne_step_iff x).symm.trans (reachesOne_iff_shortcut _).symm)
private theorem iter (j x : ℕ) : ReachesOne x↔ReachesOne (T^[j] x) :=by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply'];exact ih.trans (invariant _)

theorem discharges (k : ℕ) (below : ∀ n,0<n → n≤2*B (150729+262144*k) → ReachesOne n) :
    ReachesOne (9*B (150729+262144*k)-1) ∧ ReachesOne (9*O (150729+262144*k)-1) :=by
  let v:=150729+262144*k
  obtain ⟨n,j,pos,sm,eq⟩:=whole k
  have good:=(iter j n).mp (below n pos sm)
  rw [eq] at good
  have target : ReachesOne (Y v) :=(iter 19 (Y v)).mpr good
  exact ⟨(iter 27 _).mpr ((common v).1.symm ▸ target),(iter 26 _).mpr ((common v).2.symm ▸ target)⟩
#print axioms whole
#print axioms discharges
end CollatzConjecture.WalletWholeCalledExit
