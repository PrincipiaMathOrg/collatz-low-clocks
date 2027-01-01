import Collatz.Community.Ledger.WalletPumpedWords
namespace CollatzConjecture.WalletPumpedPhysical
open WalletCriticalSampleCheck (Row axis A S)
open WalletPumpedContacts (clock suffix gain target w stride input port value)
open WalletPumpedWords (odds bias shift first)
open WalletPumpedLetters (Linked total swap arm)
local notation "T" => shortcutStep
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
def seed (u:ℕ):ℕ:=4616115714183+3^27*u
def outer (z:Row) (R:ℕ):ℕ:=2^(shift z)*(first z+2^(suffix z)*R)
theorem orient (b:Bool) (u:ℕ):port b u=arm (!b) (seed u):=by
  cases b <;> simp [port,WalletPumpedContacts.base,WalletPumpedContacts.slope,arm,seed] <;> omega
theorem middle (z:Row) (bs:List Bool) (same:swap bs=false) {R u:ℕ}
    (path:Linked bs (seed u) (outer z R)) (b:Bool):
    T^[37+total bs+shift z+suffix z] (value b (input u))=T^[clock z] (value b (axis z R)):=by
  have a:0<seed u:=by unfold seed;omega
  have mid:=WalletPumpedLetters.word bs a path (!b)
  rw [same,Bool.false_xor] at mid
  have endcap:3^(shift z)*(arm (!b) (outer z R)+1)=2^(shift z)*(target z b R+1):=by
    cases z <;> cases b <;> norm_num [shift,first,gain,suffix,w,stride,arm,outer,target] <;> omega
  rw [show 37+total bs+shift z+suffix z=suffix z+(shift z+(total bs+37)) by omega,
    Function.iterate_add_apply,Function.iterate_add_apply,Function.iterate_add_apply,
    WalletPumpedContacts.entry,orient,mid,WalletPumpedContacts.jump endcap,WalletPumpedContacts.exit_arm]
theorem physical (z:Row) (bs:List Bool) (same:swap bs=false):∃u r:ℕ,∀t:ℕ,∀b:Bool,
    T^[37+total bs+shift z+suffix z] (value b (input (u+2^(total bs+shift z+suffix z)*t)))=
    T^[clock z] (value b (axis z (r+3^(odds bs+27)*t))):=by
  obtain ⟨u,r,h⟩:=WalletPumpedWords.chart z bs
  exact ⟨u,r,fun t b=>middle z bs same (h t) b⟩
def lengthFor (g:ℕ):ℕ:=12*(g/7+1)
theorem replicate (m:ℕ):total (List.replicate m false)=m ∧ odds (List.replicate m false)=m ∧
    swap (List.replicate m false)=false:=by
  induction m with
  | zero=>decide
  | succ m ih=>simp [List.replicate_succ,total,WalletPumpedLetters.length,odds,swap,ih,Nat.add_comm]
theorem margin (g:ℕ):2^g*2^(lengthFor g)≤3^(lengthFor g):=by
  let k:=g/7+1
  have le:g≤7*k:=by dsimp [k];omega
  calc
    _≤2^(7*k)*2^(12*k):=Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) le)
    _=(2^7*2^12)^k:=by rw [pow_mul,pow_mul,mul_pow]
    _≤(3^12)^k:=Nat.pow_le_pow_left (by decide) _
    _=3^(lengthFor g):=by rw [←pow_mul];rfl
theorem baseRate (z:Row):61917364224*2^17*2^(shift z+suffix z)<2^30*S z*3^27:=by
  cases z <;> decide +kernel
theorem priceSlope (z:Row) (g:ℕ):2^g*(61917364224*2^17*2^(lengthFor g+shift z+suffix z))<
    2^30*S z*3^(lengthFor g+27):=by
  calc
    _=(2^g*2^(lengthFor g))*(61917364224*2^17*2^(shift z+suffix z)):=by simp only [pow_add];ring
    _≤3^(lengthFor g)*(61917364224*2^17*2^(shift z+suffix z)):=Nat.mul_le_mul_right _ (margin g)
    _<3^(lengthFor g)*(2^30*S z*3^27):=Nat.mul_lt_mul_of_pos_left (baseRate z) (by positivity)
    _=_:=by rw [pow_add];ring
private theorem strip {a b c d:ℕ} (h:b<d) (t:ℕ):a+b*(a+1+t)<c+d*(a+1+t):=by
  have step:=Nat.mul_le_mul_right (a+1+t) (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at step;omega
def location : Row→ℕ→Prop
  | .r29,R=>R%243=133
  | .r40,R=>R%81=65
  | .k24,_=>True
private theorem power {x y:ℕ} (m:ℕ) (h:Linked (List.replicate m false) x y):2^m*y=3^m*x:=by
  induction m generalizing x with
  | zero=>simpa [Linked] using h.symm
  | succ m ih=>
    rw [List.replicate_succ] at h
    obtain ⟨z,step,rest⟩:=h
    change 2*z=3*x+0 at step
    have h':=ih rest
    simp only [pow_succ]
    linear_combination 2*h'+3^m*step
theorem locate (z:Row) {m u R:ℕ} (large:5 ≤ m)
    (h:Linked (List.replicate m false) (seed u) (outer z R)):location z R:=by
  have e:=power m h
  have dv:3^5∣3^m*seed u:=dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 large) _
  rw [←e] at dv
  have cop:Nat.Coprime (3^5) (2^m):=((by decide:Nat.Coprime 3 2).pow_left _).pow_right _
  have d:=cop.dvd_of_dvd_mul_left dv
  have finite (i:Fin 243):outer z i%243=0 → location z i:=by revert i;cases z <;> unfold location <;> decide +kernel
  have phase:outer z (R%243)≡outer z R [MOD 243]:=by
    exact ((Nat.ModEq.add_left (first z) ((Nat.mod_modEq ..).mul_left (2^(suffix z)))).mul_left (2^(shift z)))
  change outer z (R%243)%243=outer z R%243 at phase
  have ready:outer z (R%243)%243=0:=phase.trans (Nat.mod_eq_zero_of_dvd d)
  have hit:=finite ⟨R%243,Nat.mod_lt _ (by decide)⟩ ready
  change location z (R%243) at hit
  cases z with
  | r29=>simpa [location] using hit
  | r40=>simpa [location,Nat.mod_mod_of_dvd _ (by decide : 81∣243)] using hit
  | k24=>trivial
theorem affordable_at (z:Row) (g:ℕ):∃u r:ℕ,∀t:ℕ,
    let v:=u+2^(lengthFor g+shift z+suffix z)*t
    let R:=r+3^(lengthFor g+27)*t
    location z R ∧ 2^g*input v<2^30*axis z R ∧ ∀b:Bool,T^[37+lengthFor g+shift z+suffix z] (value b (input v))=
      T^[clock z] (value b (axis z R)):=by
  let m:=lengthFor g
  obtain ⟨lt,od,sw⟩:=replicate m
  obtain ⟨u,r,links⟩:=WalletPumpedWords.chart z (List.replicate m false)
  rw [lt,od] at links
  have positive:5 ≤ m:=by dsimp [m,lengthFor];omega
  let step:=2^(m+shift z+suffix z)
  let modR:=3^(m+27)
  let start:=2^g*input u+1
  refine ⟨u+step*start,r+modR*start,fun t=>?_⟩
  dsimp only
  have v:u+step*start+2^(lengthFor g+shift z+suffix z)*t=u+step*(start+t):=by dsimp only [step,m];ring
  have R:r+modR*start+3^(lengthFor g+27)*t=r+modR*(start+t):=by dsimp only [modR,m];ring
  rw [v,R]
  have path:=links (start+t)
  refine ⟨locate z positive path,?_,?_⟩
  swap
  · intro b
    have dyn:=middle z _ sw path b
    rw [lt] at dyn
    exact dyn
  have lower:2^g*input (u+step*(start+t))=2^g*input u+
      (2^g*(61917364224*2^17*step))*(start+t):=by unfold input WalletLadderWords.C;ring
  have upper:2^30*axis z (r+modR*(start+t))=2^30*axis z r+(2^30*S z*modR)*(start+t):=by unfold axis;ring
  rw [lower,upper]
  exact strip (priceSlope z g) t
theorem affordable (z:Row) (g:ℕ):∃u r:ℕ,∀t:ℕ,
    let v:=u+2^(lengthFor g+shift z+suffix z)*t
    let R:=r+3^(lengthFor g+27)*t
    2^g*input v<2^30*axis z R ∧ ∀b:Bool,T^[37+lengthFor g+shift z+suffix z] (value b (input v))=
      T^[clock z] (value b (axis z R)):=by
  obtain ⟨u,r,h⟩:=affordable_at z g
  exact ⟨u,r,fun t=>(h t).2⟩
#print axioms locate
#print axioms affordable_at
#print axioms physical
#print axioms affordable
end CollatzConjecture.WalletPumpedPhysical
