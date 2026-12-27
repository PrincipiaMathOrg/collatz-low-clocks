import Collatz.Community.Ledger.WalletSoleLockPurchases
import Collatz.Community.Ledger.WalletJointTermination
namespace CollatzConjecture.WalletSoleFixedPorts
open WalletSoleLockPurchases (O)
open WalletPairedWords (Arm val)
open private combine short from Collatz.Community.Ledger.WalletSoleLockPurchases
local notation "T" =>shortcutStep
local notation "D" =>WalletSoleLockPurchases.ordinary.D
local notation "E" =>WalletSoleLockPurchases.crossed.D
set_option maxRecDepth 30000
set_option maxHeartbeats 1000000
theorem lower (u : ℕ) : T^[30] (O u)=112492388+10460353203*u :=by
  have e : O u=227283517234+21134460321792*u :=by unfold O;omega
  rw [e]
  have p8 :=short (a:=227283517234) (s:=21134460321792) (j:=8) (b:=71913925376) (z:=6687075336192) (by decide +kernel)
  have p16 :=short (a:=71913925376) (s:=6687075336192) (j:=8) (b:=280913771) (z:=26121388032) (by decide +kernel)
  have p24 :=short (a:=280913771) (s:=26121388032) (j:=8) (b:=266648620) (z:=24794911296) (by decide +kernel)
  have p30 :=short (a:=266648620) (s:=24794911296) (j:=6) (b:=112492388) (z:=10460353203) (by decide +kernel)
  exact (combine (combine (combine p8 p16) p24) p30) u
theorem aligned (u : ℕ) : T^[89] (D u)=14527285058777147+1350851717672992089*u :=by
  have e : D u=59908563023544834089091634+5570730176784211237046059008*u :=by unfold WalletSoleLockPurchases.ordinary.D;omega
  rw [e]
  have p8 :=short (a:=59908563023544834089091634) (s:=5570730176784211237046059008) (j:=8) (b:=18955443769168482661001651) (z:=1762613844998129336721604608) (by decide +kernel)
  have p16 :=short (a:=18955443769168482661001651) (s:=1762613844998129336721604608) (j:=8) (b:=1999206960029488405652518) (z:=185900678964646453482356736) (by decide +kernel)
  have p24 :=short (a:=1999206960029488405652518) (s:=185900678964646453482356736) (j:=8) (b:=632561577196830315850993) (z:=58820136703657666922151936) (by decide +kernel)
  have p32 :=short (a:=632561577196830315850993) (s:=58820136703657666922151936) (j:=8) (b:=66715478844978197374910) (z:=6203686292963894558195712) (by decide +kernel)
  have p40 :=short (a:=66715478844978197374910) (s:=6203686292963894558195712) (j:=8) (b:=63327583434881648289467) (z:=5888655348399321787662336) (by decide +kernel)
  have p48 :=short (a:=63327583434881648289467) (s:=5888655348399321787662336) (j:=8) (b:=60111729588579064587269) (z:=5589622068988418728132608) (by decide +kernel)
  have p56 :=short (a:=60111729588579064587269) (s:=5589622068988418728132608) (j:=8) (b:=6339908980045448218189) (z:=589530452588622287732736) (by decide +kernel)
  have p64 :=short (a:=6339908980045448218189) (s:=589530452588622287732736) (j:=8) (b:=2005986825717505100288) (z:=186531119764368770727936) (by decide +kernel)
  have p72 :=short (a:=2005986825717505100288) (s:=186531119764368770727936) (j:=8) (b:=7835886037959004298) (z:=728637186579565510656) (by decide +kernel)
  have p80 :=short (a:=7835886037959004298) (s:=728637186579565510656) (j:=8) (b:=275480368521996245) (z:=25616151090687849984) (by decide +kernel)
  have p88 :=short (a:=275480368521996245) (s:=25616151090687849984) (j:=8) (b:=9684856705851431) (z:=900567811781994726) (by decide +kernel)
  have p89 :=short (a:=9684856705851431) (s:=900567811781994726) (j:=1) (b:=14527285058777147) (z:=1350851717672992089) (by decide +kernel)
  exact (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine p8 p16) p24) p32) p40) p48) p56) p64) p72) p80) p88) p89) u
theorem crossed (u : ℕ) : T^[67] (9*E u-1)=179349198256637+16677181699666569*u :=by
  have e : 9*E u-1=10412536250160919946177+968232702940866945220608*u :=by unfold WalletSoleLockPurchases.crossed.D;omega
  rw [e]
  have p8 :=short (a:=10412536250160919946177) (s:=968232702940866945220608) (j:=8) (b:=3294591547902478576721) (z:=306354878664883681886208) (by decide +kernel)
  have p16 :=short (a:=3294591547902478576721) (s:=306354878664883681886208) (j:=8) (b:=3127288070860555836500) (z:=290797794982682557415424) (by decide +kernel)
  have p24 :=short (a:=3127288070860555836500) (s:=290797794982682557415424) (j:=8) (b:=36647907080397138709) (z:=3407786659953311219712) (by decide +kernel)
  have p32 :=short (a:=36647907080397138709) (s:=3407786659953311219712) (j:=8) (b:=1288402983295211908) (z:=119804999763983597568) (by decide +kernel)
  have p40 :=short (a:=1288402983295211908) (s:=119804999763983597568) (j:=8) (b:=407658756433250645) (z:=37907050706572935168) (by decide +kernel)
  have p48 :=short (a:=407658756433250645) (s:=37907050706572935168) (j:=8) (b:=4777251051952156) (z:=444223250467651584) (by decide +kernel)
  have p56 :=short (a:=4777251051952156) (s:=444223250467651584) (j:=8) (b:=1511552090656738) (z:=140555012843280384) (by decide +kernel)
  have p64 :=short (a:=1511552090656738) (s:=140555012843280384) (j:=8) (b:=53140503187151) (z:=4941387170271576) (by decide +kernel)
  have p67 :=short (a:=53140503187151) (s:=4941387170271576) (j:=3) (b:=179349198256637) (z:=16677181699666569) (by decide +kernel)
  exact (combine (combine (combine (combine (combine (combine (combine (combine p8 p16) p24) p32) p40) p48) p56) p64) p67) u
private def p : Arm:=⟨112492388,3^21,(by decide +kernel)⟩
private def q : Arm:=⟨14527285058777147,3^38,(by decide +kernel)⟩
private def r : Arm:=⟨179349198256637,3^34,(by decide +kernel)⟩
private def s : Arm:=⟨738062544266,3^29,(by decide +kernel)⟩
private theorem compat (v : Arm) (mem : v ∈ [q,r,s]) : WalletPairedAll.Compatible p v :=by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact ⟨17,0,by decide +kernel⟩
  · exact ⟨13,0,by decide +kernel⟩
  · exact ⟨8,0,by decide +kernel⟩

def All (u j : ℕ) :=T^[j+30] (O u)=T^[j+30] (9*O u-1) ∧
  T^[j+30] (O u)=T^[j+89] (D u) ∧ T^[j+30] (O u)=T^[j+89] (9*D u-1) ∧
  T^[j+30] (O u)=T^[j+67] (E u) ∧ T^[j+30] (O u)=T^[j+67] (9*E u-1)

private theorem join {u j : ℕ} (common : ∀ v∈[q,r,s],T^[j] (val p u)=T^[j] (val v u)) : All u j :=by
  obtain hq:=common q (by simp)
  obtain hr:=common r (by simp)
  obtain hs:=common s (by simp)
  unfold All
  simp only [Function.iterate_add_apply,lower,aligned,crossed,WalletSoleLockPurchases.upper,
    WalletSoleLockPurchases.ordinary.contact,WalletSoleLockPurchases.crossed.contact]
  exact ⟨hs,hq,hs,hs,hr⟩

theorem every (d R : ℕ) : ∃ k r j : ℕ,r<2^k ∧ ∀t,All (R+2^d*(r+2^k*t)) j :=by
  obtain ⟨k,b,hb,all⟩:=WalletJointTermination.common p [q,r,s] compat d R
  exact ⟨k,b,d+k,hb,fun t=>join (fun v mem=>all v mem t)⟩

theorem terminated (d R H : ℕ) : ∃ t≥H,∃ j,All (R+2^d*t) j ∧ T^[j+30] (O (R+2^d*t))=1 :=by
  obtain ⟨t,ht,j,lo,rest⟩:=WalletJointTermination.cofinal p 21 rfl [q,r,s] compat d R H
  refine ⟨t,ht,j,join (fun v mem=>lo.trans (rest v mem).symm),?_⟩
  rw [Function.iterate_add_apply,lower]
  exact lo
#print axioms every
#print axioms terminated
end CollatzConjecture.WalletSoleFixedPorts
