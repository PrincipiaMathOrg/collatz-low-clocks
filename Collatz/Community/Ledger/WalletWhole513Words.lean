import Collatz.Community.Ledger.WalletWholeCalledExit
namespace CollatzConjecture.WalletWhole513Words
open WalletWholeCalledExit (Y B O common)
open private short combine cancel from Collatz.Community.Ledger.WalletSoleLockPurchases
open private iter from Collatz.Community.Ledger.WalletWholeCalledExit
local notation "T" =>shortcutStep
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
def N (v : ℕ) :=59667411559+62762119218*v
theorem value (v : ℕ) : 81*N v+403=2*Y v ∧ 0<N v ∧ N v≤2*B v :=by
  unfold N Y B;omega
private theorem wordy (k : ℕ) : T^[49] (820896445541500694061645311+1430943249661035194401947648*k)=100077160487551565491294130+174449211009120179071170507*k :=by
  have p8:=short (a:=820896445541500694061645311) (s:=1430943249661035194401947648) (j:=8) (b:=21038678043741351772415839421) (z:=36673510394633015275278041088) (by decide +kernel)
  have p16:=short (a:=21038678043741351772415839421) (s:=36673510394633015275278041088) (j:=8) (b:=19970307674332611252722847578) (z:=34811183694905557468330328064) (by decide +kernel)
  have p24:=short (a:=19970307674332611252722847578) (s:=34811183694905557468330328064) (j:=8) (b:=2106243387527267593060612831) (z:=3671492030322070514237964288) (by decide +kernel)
  have p32:=short (a:=2106243387527267593060612831) (s:=3671492030322070514237964288) (j:=8) (b:=5997857146513195606801510760) (z:=10455147226971833612810452992) (by decide +kernel)
  have p40:=short (a:=5997857146513195606801510760) (s:=10455147226971833612810452992) (j:=8) (b:=210862165307104533051615613) (z:=367563769698228525450367488) (by decide +kernel)
  have p48:=short (a:=210862165307104533051615613) (s:=367563769698228525450367488) (j:=8) (b:=200154320975103130982588260) (z:=348898422018240358142341014) (by decide +kernel)
  have p49:=short (a:=200154320975103130982588260) (s:=348898422018240358142341014) (j:=1) (b:=100077160487551565491294130) (z:=174449211009120179071170507) (by decide +kernel)
  exact (combine (combine (combine (combine (combine (combine p8 p16) p24) p32) p40) p48) p49) k
private theorem wordn (k : ℕ) : T^[50] (20269048038061745532386299+35331932090395930725974016*k)=100077160487551565491294130+174449211009120179071170507*k :=by
  have p8:=short (a:=20269048038061745532386299) (s:=35331932090395930725974016) (j:=8) (b:=57719281327136767551209426) (z:=100613197241791537106386944) (by decide +kernel)
  have p16:=short (a:=57719281327136767551209426) (s:=100613197241791537106386944) (j:=8) (b:=54788224072243103573999575) (z:=95503933319356810612703232) (by decide +kernel)
  have p24:=short (a:=54788224072243103573999575) (s:=95503933319356810612703232) (j:=8) (b:=52006009568574508470632411) (z:=90654124205483222573776896) (by decide +kernel)
  have p32:=short (a:=52006009568574508470632411) (s:=90654124205483222573776896) (j:=8) (b:=49365079395170334212358110) (z:=86050594460673527677452288) (by decide +kernel)
  have p40:=short (a:=49365079395170334212358110) (s:=86050594460673527677452288) (j:=8) (b:=140574776871403022034410405) (z:=245042513132152350300244992) (by decide +kernel)
  have p48:=short (a:=140574776871403022034410405) (s:=245042513132152350300244992) (j:=8) (b:=133436213983402087321725506) (z:=232598948012160238761560676) (by decide +kernel)
  have p50:=short (a:=133436213983402087321725506) (s:=232598948012160238761560676) (j:=2) (b:=100077160487551565491294130) (z:=174449211009120179071170507) (by decide +kernel)
  exact (combine (combine (combine (combine (combine (combine p8 p16) p24) p32) p40) p48) p50) k

theorem progression (v : ℕ) (lock : 2^49∣Y v+513) : ∃ k,v=322950344739930+562949953421312*k :=by
  have eq:Y v+513=2416530168854+2541865828329*v :=by unfold Y;ring
  rw [eq] at lock
  have rem:Nat.ModEq 562949953421312 v 322950344739930 :=
    cancel (M:=562949953421312) (a:=2416530168854) (s:=2541865828329)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (Nat.mod_eq_zero_of_dvd lock)
  have reduced:v%562949953421312=322950344739930 :=by
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt (show 322950344739930<562949953421312 by decide)] using rem
  refine ⟨v/562949953421312,?_⟩
  rw [←reduced,Nat.mod_add_div]

theorem receipt (v : ℕ) (lock : 2^49∣Y v+513) : T^[50] (N v)=T^[49] (Y v) :=by
  obtain ⟨k,eq⟩:=progression v lock
  rw [eq]
  have n:N (322950344739930+562949953421312*k)=N 322950344739930+62762119218*562949953421312*k :=by unfold N;ring
  have y:Y (322950344739930+562949953421312*k)=Y 322950344739930+2541865828329*562949953421312*k :=by unfold Y;ring
  rw [n,y];exact (wordn k).trans (wordy k).symm

theorem original (v : ℕ) (lock : 2^49∣Y v+513) :
    T^[76] (9*B v-1)=T^[50] (N v) ∧ T^[75] (9*O v-1)=T^[50] (N v) :=by
  have pair:=receipt v lock
  exact ⟨(Function.iterate_add_apply T 49 27 _).trans ((congrArg (T^[49]) (common v).1).trans pair.symm),
    (Function.iterate_add_apply T 49 26 _).trans ((congrArg (T^[49]) (common v).2).trans pair.symm)⟩

theorem discharge (v : ℕ) (lock : 2^49∣Y v+513) (small : ∀ n,0<n → n≤2*B v → ReachesOne n) :
    ReachesOne (9*B v-1) ∧ ReachesOne (9*O v-1) :=by
  have good:=(iter 50 (N v)).mp (small _ (value v).2.1 (value v).2.2)
  have ow:=original _ lock
  exact ⟨(iter 76 _).mpr (ow.1.symm ▸ good),(iter 75 _).mpr (ow.2.symm ▸ good)⟩

#print axioms receipt
#print axioms original
#print axioms discharge
end CollatzConjecture.WalletWhole513Words
