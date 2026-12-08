import Collatz.Community.Ledger.TriplingLowerFirstDepthZeroFrontier
import Collatz.Community.Ledger.TriplingTiedSixExit
import Collatz.Community.Ledger.TriplingTiedDeepBridge

namespace CollatzConjecture.TriplingLowerFirstOddE4
open Function
open private minusEightFundedPair from Collatz.Community.Ledger.TriplingTiedSixExit
private noncomputable abbrev W := shallowAdaptiveTriplingWeight
private abbrev Below (P : ℕ → Prop) := TriplingAgreementBelowWith W P
private abbrev Stable (P : ℕ → Prop) := ∀ x, P x ↔ P (shortcutStep x)
private theorem rank (B : ℕ) : B ≤ W B :=
  (extendedTriplingWeight_ge B).trans (shallowAdaptiveTriplingWeight_compatible.1 B)
private theorem paid {P : ℕ → Prop} (hp : Stable P) {B n : ℕ} (below : Below P B)
    (pos : 0<n) (fee : 38*n<B) : P n ↔ P 1 :=
  TriplingInitialInterval38.initial_interval hp shallowAdaptiveTriplingWeight_compatible below pos (fee.trans_le (rank B))
private theorem orbit {P : ℕ → Prop} (hp : Stable P) (d x : ℕ) : P x ↔ P (shortcutStep^[d] x) := by
  induction d generalizing x with
  | zero => rfl
  | succ d h => rw [iterate_succ_apply]; exact (hp x).trans (h _)
private theorem join {P : ℕ → Prop} (hp : Stable P) (a b c d h k : ℕ)
    (hd : 2^h*(b/2^h)=b ∧ 2^k*(d/2^k)=d)
    (both : shortcutStep^[h] a=shortcutStep^[k] c ∧ shortcutSlope h a*(b/2^h)=shortcutSlope k c*(d/2^k))
    (r : ℕ) : P (a+b*r) ↔ P (c+d*r) := by
  have meet : shortcutStep^[h] (a+b*r)=shortcutStep^[k] (c+d*r) := by
    rw [show a+b*r=a+2^h*((b/2^h)*r) by rw [← Nat.mul_assoc,hd.1],
      show c+d*r=c+2^k*((d/2^k)*r) by rw [← Nat.mul_assoc,hd.2],
      shortcutIterate_add_pow,shortcutIterate_add_pow,both.1,←Nat.mul_assoc,←Nat.mul_assoc,both.2]
  exact (orbit hp h _).trans (meet ▸ (orbit hp k _).symm)
private theorem avoid {x m n a : ℕ} (hd : n ∣ m) (hr : x%n ≠ a%n) : x%m ≠ a := by
  intro h
  apply hr
  rw [← Nat.mod_mod_of_dvd x hd,h]
private theorem raw {x : ℕ} (hfree : ¬TriplingFreePhaseBase x)
    (deep : ¬274877906944 ∣ 3*x+1)
    (h1 : x%4782969≠1) (h17 : x%4782969≠4782952)
    (b1 : x%16≠1) (b9 : x%16≠9) (b2031 : x%8192≠2031)
    (b194543 : x%262144≠194543) (b0 : x%1099511627776≠0)
    (bm1 : x%1099511627776≠1099511627775) (bm8 : x%1099511627776≠1099511627768)
    (bm17 : x%1099511627776≠1099511627759) : W x ≤ x := by
  simp [W,shallowAdaptiveTriplingWeight,deepAdaptiveTriplingWeight,adaptiveTriplingWeight,extendedTriplingWeight,
    hfree,deep,h1,h17,b1,b9,b2031,b194543,b0,bm1,bm8,bm17]
private theorem uniquePart {u Z : ℕ} (hu : Odd u) (hz : Odd Z) (g e : ℕ)
    (he : 2^g*u=2^e*Z) : g=e ∧ u=Z := by
  rcases hu with ⟨i,hi⟩; rcases hz with ⟨j,hj⟩
  induction g generalizing e with
  | zero => cases e with
            | zero => simpa using he
            | succ e => rw [pow_succ,show 2^e*2*Z=2*(2^e*Z) by ring] at he; simp only [pow_zero,one_mul] at he; omega
  | succ g ih => cases e with
                 | zero => rw [pow_succ,show 2^g*2*u=2*(2^g*u) by ring] at he; simp only [pow_zero,one_mul] at he; omega
                 | succ e =>
                   rw [pow_succ,pow_succ,show 2^g*2*u=2*(2^g*u) by ring,show 2^e*2*Z=2*(2^e*Z) by ring] at he
                   obtain ⟨a,b⟩ := ih e (by omega)
                   exact ⟨congrArg Nat.succ a,b⟩
private theorem exFree {c e Z : ℕ} (fact : 3*c+1=4*(2^e*Z)) (odd : Odd Z)
    (phase : (3^e*Z)%4≠1) : ¬TriplingFreePhaseBase c := by
  rintro ⟨g,u,hs,hu,hp⟩
  have eq : 2^g*u=2^e*Z := by omega
  obtain ⟨ge,uz⟩ := uniquePart hu odd g e eq
  subst g; subst u; exact phase hp
private theorem useGate {P : ℕ → Prop} {B c : ℕ} (below : Below P B) (pos : 0<c)
    (adm : c%9=1) (light : W c ≤ c) (cost : c<B) : P c ↔ P (9*c-1) :=
  below c pos adm (light.trans_lt (cost.trans_le (rank _)))

private abbrev sep (a d m r : ℕ) := a%(d.gcd m) ≠ r%(d.gcd m)
private theorem outside (a d t : ℕ) {m r : ℕ} (h : sep a d m r) : (a+d*t)%m≠r := by
  apply avoid (Nat.gcd_dvd_right d m)
  have hd : (d*t)%(d.gcd m)=0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left d m) t)
  rw [Nat.add_mod,hd,Nat.add_zero,Nat.mod_mod]
  exact h
private abbrev binSafe (a d : ℕ) :=
  sep a d 16 1 ∧ sep a d 16 9 ∧ sep a d 8192 2031 ∧ sep a d 262144 194543 ∧
  sep a d 1099511627776 0 ∧ sep a d 1099511627776 1099511627775 ∧
  sep a d 1099511627776 1099511627768 ∧ sep a d 1099511627776 1099511627759
private theorem rawAffine (a d t : ℕ) (bin : binSafe a d) (noFree : ¬TriplingFreePhaseBase (a+d*t))
    (deep : ¬274877906944∣3*(a+d*t)+1) (one : (a+d*t)%4782969≠1) (far : (a+d*t)%4782969≠4782952) :
    W (a+d*t)≤a+d*t := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩:=bin
  exact raw noFree deep one far (outside _ _ _ h1) (outside _ _ _ h2)
    (outside _ _ _ h3) (outside _ _ _ h4) (outside _ _ _ h5)
    (outside _ _ _ h6) (outside _ _ _ h7) (outside _ _ _ h8)
private theorem tritK {P : ℕ → Prop} (hp : Stable P) (r : ℕ) {B : ℕ}
    (below : Below P B) (budget : (153055040+306110016*r)≤B)  :
    P (9565939+19131876*r) ↔ P 1 := by
  have g0 : P (136048915+272097792*r) ↔ P (1224440234+2448880128*r) := by
    rw [show (1224440234+2448880128*r)=9*(136048915+272097792*r)-1 by omega]
    apply useGate below (by omega) (by omega) _ (by omega)
    apply rawAffine 136048915 272097792 r (by decide)
    · rintro ⟨g,u,hu,_,_⟩; omega
    · intro ⟨q,hq⟩; omega
    · exact outside _ _ _ (by decide)
    · exact outside _ _ _ (by decide)
  have g1 : P (71663626+143327232*r) ↔ P (644972633+1289945088*r) := by
    rw [show (644972633+1289945088*r)=9*(71663626+143327232*r)-1 by omega]
    apply useGate below (by omega) (by omega) _ (by omega)
    apply rawAffine 71663626 143327232 r (by decide)
    · rintro ⟨g,u,hu,_,_⟩; omega
    · intro ⟨q,hq⟩; omega
    · exact outside _ _ _ (by decide)
    · exact outside _ _ _ (by decide)
  exact (join hp 9565939 19131876 1224440234 2448880128 1 8 (by decide) (by decide) r).trans (g0.symm.trans ((join hp 136048915 272097792 644972633 1289945088 0 7 (by decide) (by decide) r).trans (g1.symm.trans ((join hp 71663626 143327232 3779137 7558272 9 0 (by decide) (by decide) r).trans ((paid hp below (n:=(3779137+7558272*r)) (by omega) (by omega)))))))

private theorem plus {P : ℕ → Prop} (hp : Stable P) (r : ℕ) {B : ℕ}
    (below : Below P B) (budget : (27667+36864*r)≤B) (c0 : (10378+13824*r)%4782969≠4782952) :
    P (6567+8748*r) ↔ P 1 := by
  have g0 : P (10378+13824*r) ↔ P (93401+124416*r) := by
    rw [show (93401+124416*r)=9*(10378+13824*r)-1 by omega]
    apply useGate below (by omega) (by omega) _ (by omega)
    apply rawAffine 10378 13824 r (by decide)
    · rintro ⟨g,u,hu,_,_⟩; omega
    · intro ⟨q,hq⟩; omega
    · exact outside _ _ _ (by decide)
    · exact c0
  exact (join hp 6567 8748 93401 124416 1 8 (by decide) (by decide) r).trans (g0.symm.trans ((join hp 10378 13824 365 486 8 0 (by decide) (by decide) r).trans ((paid hp below (n:=(365+486*r)) (by omega) (by omega)))))

private theorem plusRepair {P : ℕ → Prop} (hp : Stable P) (r : ℕ) {B : ℕ}
    (below : Below P B) (budget : (5548243987+6530347008*r)≤B)  :
    P (658312153+774840978*r) ↔ P 1 := by
  have g0 : P (3698829325+4353564672*r) ↔ P (33289463924+39182082048*r) := by
    rw [show (33289463924+39182082048*r)=9*(3698829325+4353564672*r)-1 by omega]
    apply useGate below (by omega) (by omega) _ (by omega)
    apply rawAffine 3698829325 4353564672 r (by decide)
    · exact exFree (e:=1) (Z:=(1387060997+1632586752*r)) (by omega) (Nat.odd_iff.mpr (by omega)) (by norm_num; omega)
    · intro ⟨q,hq⟩; omega
    · exact outside _ _ _ (by decide)
    · exact outside _ _ _ (by decide)
  exact (join hp 658312153 774840978 33289463924 39182082048 0 12 (by decide) (by decide) r).trans (g0.symm.trans ((join hp 3698829325 4353564672 73145795 86093442 12 0 (by decide) (by decide) r).trans ((paid hp below (n:=(73145795+86093442*r)) (by omega) (by omega)))))

private theorem highMinus {P : ℕ → Prop} (hp : Stable P) (r : ℕ) {B : ℕ}
    (below : Below P B) (budget : (101395+4718592*r)≤B)  :
    P (6015+279936*r) ↔ P 1 := by
  have g0 : P (64162+2985984*r) ↔ P (577457+26873856*r) := by
    rw [show (577457+26873856*r)=9*(64162+2985984*r)-1 by omega]
    apply useGate below (by omega) (by omega) _ (by omega)
    apply rawAffine 64162 2985984 r (by decide)
    · rintro ⟨g,u,hu,_,_⟩; omega
    · intro ⟨q,hq⟩; omega
    · exact outside _ _ _ (by decide)
    · exact outside _ _ _ (by decide)
  exact (join hp 6015 279936 64162 2985984 1 6 (by decide) (by decide) r).trans (g0.trans ((join hp 577457 26873856 2255 104976 11 3 (by decide) (by decide) r).trans ((paid hp below (n:=(2255+104976*r)) (by omega) (by omega)))))

private theorem threeMinus {P : ℕ → Prop} (hp : Stable P) (r : ℕ) {B : ℕ}
    (below : Below P B) (budget : (248851+589824*r)≤B)  :
    P (14763+34992*r) ↔ P 1 := by
  have g0 : P (44290+104976*r) ↔ P (398609+944784*r) := by
    rw [show (398609+944784*r)=9*(44290+104976*r)-1 by omega]
    apply useGate below (by omega) (by omega) _ (by omega)
    apply rawAffine 44290 104976 r (by decide)
    · rintro ⟨g,u,hu,_,_⟩; omega
    · intro ⟨q,hq⟩; omega
    · exact outside _ _ _ (by decide)
    · exact outside _ _ _ (by decide)
  have g1 : P (139978+331776*r) ↔ P (1259801+2985984*r) := by
    rw [show (1259801+2985984*r)=9*(139978+331776*r)-1 by omega]
    apply useGate below (by omega) (by omega) _ (by omega)
    apply rawAffine 139978 331776 r (by decide)
    · rintro ⟨g,u,hu,_,_⟩; omega
    · intro ⟨q,hq⟩; omega
    · exact outside _ _ _ (by decide)
    · exact outside _ _ _ (by decide)
  exact (join hp 14763 34992 44290 104976 1 1 (by decide) (by decide) r).trans (g0.trans ((join hp 398609 944784 1259801 2985984 3 11 (by decide) (by decide) r).trans (g1.symm.trans ((join hp 139978 331776 3691 8748 10 0 (by decide) (by decide) r).trans ((paid hp below (n:=(3691+8748*r)) (by omega) (by omega)))))))

private theorem minus4 {P : ℕ → Prop} (hp : Stable P) (r : ℕ) {B : ℕ}
    (below : Below P B) (budget : (986131+1179648*r)≤B)  :
    P (58503+69984*r) ↔ P 1 := by
  have g0 : P (14626+17496*r) ↔ P (131633+157464*r) := by
    rw [show (131633+157464*r)=9*(14626+17496*r)-1 by omega]
    apply useGate below (by omega) (by omega) _ (by omega)
    apply rawAffine 14626 17496 r (by decide)
    · rintro ⟨g,u,hu,_,_⟩; omega
    · intro ⟨q,hq⟩; omega
    · exact outside _ _ _ (by decide)
    · exact outside _ _ _ (by decide)
  exact (join hp 58503 69984 131633 157464 2 0 (by decide) (by decide) r).trans (g0.symm.trans ((paid hp below (n:=(14626+17496*r)) (by omega) (by omega))))

private theorem minus5 {P : ℕ → Prop} (hp : Stable P) (r : ℕ) {B : ℕ}
    (below : Below P B) (budget : (691219+2359296*r)≤B)  :
    P (41007+139968*r) ↔ P 1 := by
  have g0 : P (10252+34992*r) ↔ P (92267+314928*r) := by
    rw [show (92267+314928*r)=9*(10252+34992*r)-1 by omega]
    apply useGate below (by omega) (by omega) _ (by omega)
    apply rawAffine 10252 34992 r (by decide)
    · rintro ⟨g,u,hu,_,_⟩; omega
    · intro ⟨q,hq⟩; omega
    · exact outside _ _ _ (by decide)
    · exact outside _ _ _ (by decide)
  exact (join hp 41007 139968 92267 314928 2 0 (by decide) (by decide) r).trans (g0.symm.trans ((paid hp below (n:=(10252+34992*r)) (by omega) (by omega))))

private theorem minus6 {P : ℕ → Prop} (hp : Stable P) (r : ℕ) {B : ℕ}
    (below : Below P B) (budget : (3640339+4718592*r)≤B)  :
    P (215967+279936*r) ↔ P 1 := by
  have g0 : P (53992+69984*r) ↔ P (485927+629856*r) := by
    rw [show (485927+629856*r)=9*(53992+69984*r)-1 by omega]
    apply useGate below (by omega) (by omega) _ (by omega)
    apply rawAffine 53992 69984 r (by decide)
    · rintro ⟨g,u,hu,_,_⟩; omega
    · intro ⟨q,hq⟩; omega
    · exact outside _ _ _ (by decide)
    · exact outside _ _ _ (by decide)
  exact (join hp 215967 279936 485927 629856 2 0 (by decide) (by decide) r).trans (g0.symm.trans ((paid hp below (n:=(53992+69984*r)) (by omega) (by omega))))

private theorem minus7 {P : ℕ → Prop} (hp : Stable P) (r : ℕ) {B : ℕ}
    (below : Below P B) (budget : (7179283+9437184*r)≤B)  :
    P (425919+559872*r) ↔ P 1 := by
  have g0 : P (106480+139968*r) ↔ P (958319+1259712*r) := by
    rw [show (958319+1259712*r)=9*(106480+139968*r)-1 by omega]
    apply useGate below (by omega) (by omega) _ (by omega)
    apply rawAffine 106480 139968 r (by decide)
    · rintro ⟨g,u,hu,_,_⟩; omega
    · intro ⟨q,hq⟩; omega
    · exact outside _ _ _ (by decide)
    · exact outside _ _ _ (by decide)
  exact (join hp 425919 559872 958319 1259712 2 0 (by decide) (by decide) r).trans (g0.symm.trans ((paid hp below (n:=(106480+139968*r)) (by omega) (by omega))))

private theorem lowerOne {P : ℕ → Prop} (hp : Stable P) (r : ℕ) {B : ℕ}
    (below : Below P B) (budget : (64531+73728*r)≤B) (c0 : (1702+1944*r)%4782969≠1) :
    P (7658+8748*r) ↔ P 1 := by
  have g0 : P (1702+1944*r) ↔ P (15317+17496*r) := by
    rw [show (15317+17496*r)=9*(1702+1944*r)-1 by omega]
    apply useGate below (by omega) (by omega) _ (by omega)
    apply rawAffine 1702 1944 r (by decide)
    · rintro ⟨g,u,hu,_,_⟩; omega
    · intro ⟨q,hq⟩; omega
    · exact c0
    · exact outside _ _ _ (by decide)
  exact (join hp 7658 8748 15317 17496 2 3 (by decide) (by decide) r).trans (g0.symm.trans ((join hp 1702 1944 851 972 1 0 (by decide) (by decide) r).trans ((paid hp below (n:=(851+972*r)) (by omega) (by omega)))))

private theorem lowerRepair {P : ℕ → Prop} (hp : Stable P) (r : ℕ) {B : ℕ}
    (below : Below P B) (budget : (906992659+1451188224*r)≤B)  :
    P (107616806+172186884*r) ↔ P 1 := by
  have g0 : P (510183379+816293376*r) ↔ P (4591650410+7346640384*r) := by
    rw [show (4591650410+7346640384*r)=9*(510183379+816293376*r)-1 by omega]
    apply useGate below (by omega) (by omega) _ (by omega)
    apply rawAffine 510183379 816293376 r (by decide)
    · rintro ⟨g,u,hu,_,_⟩; omega
    · intro ⟨q,hq⟩; omega
    · exact outside _ _ _ (by decide)
    · exact outside _ _ _ (by decide)
  have g1 : P (268738570+429981696*r) ↔ P (2418647129+3869835264*r) := by
    rw [show (2418647129+3869835264*r)=9*(268738570+429981696*r)-1 by omega]
    apply useGate below (by omega) (by omega) _ (by omega)
    apply rawAffine 268738570 429981696 r (by decide)
    · rintro ⟨g,u,hu,_,_⟩; omega
    · intro ⟨q,hq⟩; omega
    · exact outside _ _ _ (by decide)
    · exact outside _ _ _ (by decide)
  exact (join hp 107616806 172186884 4591650410 7346640384 2 9 (by decide) (by decide) r).trans (g0.symm.trans ((join hp 510183379 816293376 2418647129 3869835264 0 7 (by decide) (by decide) r).trans (g1.symm.trans ((join hp 268738570 429981696 18895681 30233088 7 0 (by decide) (by decide) r).trans ((paid hp below (n:=(18895681+30233088*r)) (by omega) (by omega)))))))

private theorem upperTwo {P : ℕ → Prop} (hp : Stable P) (r : ℕ) {B : ℕ}
    (below : Below P B) (budget : (27667+294912*r)≤B) (c0 : (1459+15552*r)%4782969≠1) :
    P (3283+34992*r) ↔ P 1 := by
  have g0 : P (1459+15552*r) ↔ P (13130+139968*r) := by
    rw [show (13130+139968*r)=9*(1459+15552*r)-1 by omega]
    apply useGate below (by omega) (by omega) _ (by omega)
    apply rawAffine 1459 15552 r (by decide)
    · rintro ⟨g,u,hu,_,_⟩; omega
    · intro ⟨q,hq⟩; omega
    · exact c0
    · exact outside _ _ _ (by decide)
  exact (join hp 3283 34992 13130 139968 4 6 (by decide) (by decide) r).trans (g0.symm.trans ((join hp 1459 15552 547 5832 4 1 (by decide) (by decide) r).trans ((paid hp below (n:=(547+5832*r)) (by omega) (by omega)))))

private theorem upperTwoRepair {P : ℕ → Prop} (hp : Stable P) (r : ℕ) {B : ℕ}
    (below : Below P B) (budget : (181398547+5804752896*r)≤B)  :
    P (21523363+688747536*r) ↔ P 1 := by
  have g0 : P (80621578+2579890176*r) ↔ P (725594201+23219011584*r) := by
    rw [show (725594201+23219011584*r)=9*(80621578+2579890176*r)-1 by omega]
    apply useGate below (by omega) (by omega) _ (by omega)
    apply rawAffine 80621578 2579890176 r (by decide)
    · rintro ⟨g,u,hu,_,_⟩; omega
    · intro ⟨q,hq⟩; omega
    · exact outside _ _ _ (by decide)
    · exact outside _ _ _ (by decide)
  exact (join hp 21523363 688747536 725594201 23219011584 1 14 (by decide) (by decide) r).trans (g0.symm.trans ((join hp 80621578 2579890176 4251529 136048896 9 0 (by decide) (by decide) r).trans ((paid hp below (n:=(4251529+136048896*r)) (by omega) (by omega)))))

private theorem upperOne {P : ℕ → Prop} (hp : Stable P) (r : ℕ) {B : ℕ}
    (below : Below P B) (budget : (138259+147456*r)≤B) (c0 : (69130+73728*r)%4782969≠1) (c1 : (69130+73728*r)%4782969≠4782952) :
    P (16405+17496*r) ↔ P 1 := by
  have g0 : P (65620+69984*r) ↔ P (590579+629856*r) := by
    rw [show (590579+629856*r)=9*(65620+69984*r)-1 by omega]
    apply useGate below (by omega) (by omega) _ (by omega)
    apply rawAffine 65620 69984 r (by decide)
    · rintro ⟨g,u,hu,_,_⟩; omega
    · intro ⟨q,hq⟩; omega
    · exact outside _ _ _ (by decide)
    · exact outside _ _ _ (by decide)
  have g1 : P (69130+73728*r) ↔ P (622169+663552*r) := by
    rw [show (622169+663552*r)=9*(69130+73728*r)-1 by omega]
    apply useGate below (by omega) (by omega) _ (by omega)
    apply rawAffine 69130 73728 r (by decide)
    · rintro ⟨g,u,hu,_,_⟩; omega
    · intro ⟨q,hq⟩; omega
    · exact c0
    · exact c1
  exact (join hp 16405 17496 65620 69984 0 2 (by decide) (by decide) r).trans (g0.trans ((join hp 590579 629856 622169 663552 4 12 (by decide) (by decide) r).trans (g1.symm.trans ((join hp 69130 73728 1823 1944 10 0 (by decide) (by decide) r).trans ((paid hp below (n:=(1823+1944*r)) (by omega) (by omega)))))))

private theorem upperOneRepair {P : ℕ → Prop} (hp : Stable P) (r : ℕ) {B : ℕ}
    (below : Below P B) (budget : (46691343379+78364164096*r)≤B) (c0 : (31127562253+52242776064*r)%4782969≠1) :
    P (5540037325+9298091736*r) ↔ P 1 := by
  have g0 : P (31127562253+52242776064*r) ↔ P (280148060276+470184984576*r) := by
    rw [show (280148060276+470184984576*r)=9*(31127562253+52242776064*r)-1 by omega]
    apply useGate below (by omega) (by omega) _ (by omega)
    apply rawAffine 31127562253 52242776064 r (by decide)
    · exact exFree (e:=1) (Z:=(11672835845+19591041024*r)) (by omega) (Nat.odd_iff.mpr (by omega)) (by norm_num; omega)
    · intro ⟨q,hq⟩; omega
    · exact c0
    · exact outside _ _ _ (by decide)
  exact (join hp 5540037325 9298091736 280148060276 470184984576 0 12 (by decide) (by decide) r).trans (g0.symm.trans ((join hp 31127562253 52242776064 615559703 1033121304 12 0 (by decide) (by decide) r).trans ((paid hp below (n:=(615559703+1033121304*r)) (by omega) (by omega)))))

private theorem enda0 {P : ℕ → Prop} (hp : Stable P) (r : ℕ) {B : ℕ}
    (below : Below P B) (budget : (46691343379+470184984576*r)≤B)  :
    P (5540037325+55788550416*r) ↔ P 1 := by
  have g0 : P (14773432870+148769467776*r) ↔ P (132960895829+1338925209984*r) := by
    rw [show (132960895829+1338925209984*r)=9*(14773432870+148769467776*r)-1 by omega]
    apply useGate below (by omega) (by omega) _ (by omega)
    apply rawAffine 14773432870 148769467776 r (by decide)
    · rintro ⟨g,u,hu,_,_⟩; omega
    · intro ⟨q,hq⟩; omega
    · exact outside _ _ _ (by decide)
    · exact outside _ _ _ (by decide)
  have g1 : P (1231119406+12397455648*r) ↔ P (11080074653+111577100832*r) := by
    rw [show (11080074653+111577100832*r)=9*(1231119406+12397455648*r)-1 by omega]
    apply useGate below (by omega) (by omega) _ (by omega)
    apply rawAffine 1231119406 12397455648 r (by decide)
    · rintro ⟨g,u,hu,_,_⟩; omega
    · intro ⟨q,hq⟩; omega
    · exact outside _ _ _ (by decide)
    · exact outside _ _ _ (by decide)
  exact (join hp 5540037325 55788550416 132960895829 1338925209984 4 7 (by decide) (by decide) r).trans (g0.symm.trans ((join hp 14773432870 148769467776 11080074653 111577100832 2 0 (by decide) (by decide) r).trans (g1.symm.trans ((join hp 1231119406 12397455648 615559703 6198727824 1 0 (by decide) (by decide) r).trans ((paid hp below (n:=(615559703+6198727824*r)) (by omega) (by omega)))))))

private theorem enda1 {P : ℕ → Prop} (hp : Stable P) (r : ℕ) {B : ℕ}
    (below : Below P B) (budget : (281783835667+470184984576*r)≤B)  :
    P (33434312533+55788550416*r) ↔ P 1 := by
  exact (join hp 33434312533 55788550416 6268933600 10460353203 4 0 (by decide) (by decide) r).trans ((paid hp below (n:=(6268933600+10460353203*r)) (by omega) (by omega)))

private theorem endb0 {P : ℕ → Prop} (hp : Stable P) (r : ℕ) {B : ℕ}
    (below : Below P B) (budget : (71505386515+156728328192*r)≤B)  :
    P (8484281701+18596183472*r) ↔ P 1 := by
  exact (join hp 8484281701 18596183472 1590802819 3486784401 4 0 (by decide) (by decide) r).trans ((paid hp below (n:=(1590802819+3486784401*r)) (by omega) (by omega)))

private theorem endb1 {P : ℕ → Prop} (hp : Stable P) (r : ℕ) {B : ℕ}
    (below : Below P B) (budget : (149869550611+156728328192*r)≤B)  :
    P (17782373437+18596183472*r) ↔ P 1 := by
  have g0 : P (47419662502+49589822592*r) ↔ P (426776962517+446308403328*r) := by
    rw [show (426776962517+446308403328*r)=9*(47419662502+49589822592*r)-1 by omega]
    apply useGate below (by omega) (by omega) _ (by omega)
    apply rawAffine 47419662502 49589822592 r (by decide)
    · rintro ⟨g,u,hu,_,_⟩; omega
    · intro ⟨q,hq⟩; omega
    · exact outside _ _ _ (by decide)
    · exact outside _ _ _ (by decide)
  have g1 : P (3951638542+4132485216*r) ↔ P (35564746877+37192366944*r) := by
    rw [show (35564746877+37192366944*r)=9*(3951638542+4132485216*r)-1 by omega]
    apply useGate below (by omega) (by omega) _ (by omega)
    apply rawAffine 3951638542 4132485216 r (by decide)
    · rintro ⟨g,u,hu,_,_⟩; omega
    · intro ⟨q,hq⟩; omega
    · exact outside _ _ _ (by decide)
    · exact outside _ _ _ (by decide)
  exact (join hp 17782373437 18596183472 426776962517 446308403328 4 7 (by decide) (by decide) r).trans (g0.symm.trans ((join hp 47419662502 49589822592 35564746877 37192366944 2 0 (by decide) (by decide) r).trans (g1.symm.trans ((join hp 3951638542 4132485216 1975819271 2066242608 1 0 (by decide) (by decide) r).trans ((paid hp below (n:=(1975819271+2066242608*r)) (by omega) (by omega)))))))
private theorem plusParam0 (r : ℕ) (hit : (10378+13824*r)%4782969=4782952) :
    ∃s : ℕ,r=150505+177147*s := by
  let q:ℕ:=(10378+13824*r)/4782969
  have eq : (10378:ℤ)+13824*(r:ℤ)=4782952+4782969*(q:ℤ) := by
    have h : 4782952+4782969*q=(10378+13824*r) := hit ▸ Nat.mod_add_div (10378+13824*r) 4782969
    exact_mod_cast h.symm
  let z : ℤ := (-205)*((r:ℤ)-150505)+70928*((q:ℤ)-434)
  have hz : (r:ℤ)=150505+177147*z := by dsimp [z];linarith only [eq]
  clear eq hit
  exact ⟨z.toNat, by omega⟩

private theorem lowerOneParam0 (r : ℕ) (hit : (1702+1944*r)%4782969=1) :
    ∃s : ℕ,r=12301+19683*s := by
  let q:ℕ:=(1702+1944*r)/4782969
  have eq : (1702:ℤ)+1944*(r:ℤ)=1+4782969*(q:ℤ) := by
    have h : 1+4782969*q=(1702+1944*r) := hit ▸ Nat.mod_add_div (1702+1944*r) 4782969
    exact_mod_cast h.symm
  let z : ℤ := (-5)*((r:ℤ)-12301)+12302*((q:ℤ)-5)
  have hz : (r:ℤ)=12301+19683*z := by dsimp [z];linarith only [eq]
  clear eq hit
  exact ⟨z.toNat, by omega⟩

private theorem upperTwoParam0 (r : ℕ) (hit : (1459+15552*r)%4782969=1) :
    ∃s : ℕ,r=615+19683*s := by
  let q:ℕ:=(1459+15552*r)/4782969
  have eq : (1459:ℤ)+15552*(r:ℤ)=1+4782969*(q:ℤ) := by
    have h : 1+4782969*q=(1459+15552*r) := hit ▸ Nat.mod_add_div (1459+15552*r) 4782969
    exact_mod_cast h.symm
  let z : ℤ := (-53)*((r:ℤ)-615)+16300*((q:ℤ)-2)
  have hz : (r:ℤ)=615+19683*z := by dsimp [z];linarith only [eq]
  clear eq hit
  exact ⟨z.toNat, by omega⟩

private theorem upperOneParam0 (r : ℕ) (hit : (69130+73728*r)%4782969=1) :
    ∃s : ℕ,r=316645+531441*s := by
  let q:ℕ:=(69130+73728*r)/4782969
  have eq : (69130:ℤ)+73728*(r:ℤ)=1+4782969*(q:ℤ) := by
    have h : 1+4782969*q=(69130+73728*r) := hit ▸ Nat.mod_add_div (69130+73728*r) 4782969
    exact_mod_cast h.symm
  let z : ℤ := (-2799)*((r:ℤ)-316645)+181580*((q:ℤ)-4881)
  have hz : (r:ℤ)=316645+531441*z := by dsimp [z];linarith only [eq]
  clear eq hit
  exact ⟨z.toNat, by omega⟩

private theorem upperOneParam1 (r : ℕ) (hit : (69130+73728*r)%4782969=4782952) :
    ∃s : ℕ,r=484926+531441*s := by
  let q:ℕ:=(69130+73728*r)/4782969
  have eq : (69130:ℤ)+73728*(r:ℤ)=4782952+4782969*(q:ℤ) := by
    have h : 4782952+4782969*q=(69130+73728*r) := hit ▸ Nat.mod_add_div (69130+73728*r) 4782969
    exact_mod_cast h.symm
  let z : ℤ := (-2799)*((r:ℤ)-484926)+181580*((q:ℤ)-7474)
  have hz : (r:ℤ)=484926+531441*z := by dsimp [z];linarith only [eq]
  clear eq hit
  exact ⟨z.toNat, by omega⟩

private theorem upperOneRepairParam0 (r : ℕ) (hit : (31127562253+52242776064*r)%4782969=1) :
    ∃s : ℕ,r=0+3*s := by
  let q:ℕ:=(31127562253+52242776064*r)/4782969
  have eq : (31127562253:ℤ)+52242776064*(r:ℤ)=1+4782969*(q:ℤ) := by
    have h : 1+4782969*q=(31127562253+52242776064*r) := hit ▸ Nat.mod_add_div (31127562253+52242776064*r) 4782969
    exact_mod_cast h.symm
  let z : ℤ := (-21845)*((r:ℤ)-0)+2*((q:ℤ)-6508)
  have hz : (r:ℤ)=0+3*z := by dsimp [z];linarith only [eq]
  clear eq hit
  exact ⟨z.toNat, by omega⟩

private theorem plusAll {P : ℕ → Prop} (hp : Stable P) (r : ℕ) {B : ℕ} (below : Below P B)
    (bd : (27667+36864*r)≤B) (twin : P (3283+4374*r) ↔ P (6567+8748*r)) : P (3283+4374*r) ↔ P 1 := by
  by_cases bad10 : (10378+13824*r)%4782969=4782952
  · obtain ⟨s10,eq10⟩ := plusParam0 r bad10
    clear bad10
    have visit := plusRepair hp s10 below (by clear * - bd eq10;omega) 
    rwa [show (658312153+774840978*s10)=(3283+4374*r) by clear * - eq10;omega] at visit
  have visit := plus hp r below (by clear * - bd ;omega) bad10
  apply twin.trans
  exact visit

private theorem lowerOneAll {P : ℕ → Prop} (hp : Stable P) (r : ℕ) {B : ℕ} (below : Below P B)
    (bd : (64531+73728*r)≤B) : P (7658+8748*r) ↔ P 1 := by
  by_cases bad10 : (1702+1944*r)%4782969=1
  · obtain ⟨s10,eq10⟩ := lowerOneParam0 r bad10
    clear bad10
    have visit := lowerRepair hp s10 below (by clear * - bd eq10;omega) 
    rwa [show (107616806+172186884*s10)=(7658+8748*r) by clear * - eq10;omega] at visit
  have visit := lowerOne hp r below (by clear * - bd ;omega) bad10
  exact visit

private theorem upperTwoAll {P : ℕ → Prop} (hp : Stable P) (r : ℕ) {B : ℕ} (below : Below P B)
    (bd : (27667+294912*r)≤B) : P (3283+34992*r) ↔ P 1 := by
  by_cases bad10 : (1459+15552*r)%4782969=1
  · obtain ⟨s10,eq10⟩ := upperTwoParam0 r bad10
    clear bad10
    have visit := upperTwoRepair hp s10 below (by clear * - bd eq10;omega) 
    rwa [show (21523363+688747536*s10)=(3283+34992*r) by clear * - eq10;omega] at visit
  have visit := upperTwo hp r below (by clear * - bd ;omega) bad10
  exact visit

private theorem upperOneAll {P : ℕ → Prop} (hp : Stable P) (r : ℕ) {B : ℕ} (below : Below P B)
    (bd : (138259+147456*r)≤B) : P (16405+17496*r) ↔ P 1 := by
  by_cases bad10 : (69130+73728*r)%4782969=1
  · obtain ⟨s10,eq10⟩ := upperOneParam0 r bad10
    clear bad10
    by_cases bad20 : (31127562253+52242776064*s10)%4782969=1
    · obtain ⟨s20,eq20⟩ := upperOneRepairParam0 s10 bad20
      clear bad20
      by_cases even : s20%2=0
      · obtain ⟨n, nn⟩ : ∃ n : ℕ,s20=0+2*n := ⟨s20/2,by omega⟩
        have visit := enda0 hp n below (by clear * - bd eq10 eq20 nn;omega) 
        rwa [show (5540037325+55788550416*n)=(16405+17496*r) by clear * - eq10 eq20 nn;omega] at visit
      · obtain ⟨n, nn⟩ : ∃ n : ℕ,s20=1+2*n := ⟨s20/2,by omega⟩
        have visit := enda1 hp n below (by clear * - bd eq10 eq20 nn;omega) 
        rwa [show (33434312533+55788550416*n)=(16405+17496*r) by clear * - eq10 eq20 nn;omega] at visit
    have visit := upperOneRepair hp s10 below (by clear * - bd eq10;omega) bad20
    rwa [show (5540037325+9298091736*s10)=(16405+17496*r) by clear * - eq10;omega] at visit
  by_cases bad11 : (69130+73728*r)%4782969=4782952
  · obtain ⟨s11,eq11⟩ := upperOneParam1 r bad11
    clear bad11
    by_cases even : s11%2=0
    · obtain ⟨n, nn⟩ : ∃ n : ℕ,s11=0+2*n := ⟨s11/2,by omega⟩
      have visit := endb0 hp n below (by clear * - bd eq11 nn;omega) 
      rwa [show (8484281701+18596183472*n)=(16405+17496*r) by clear * - eq11 nn;omega] at visit
    · obtain ⟨n, nn⟩ : ∃ n : ℕ,s11=1+2*n := ⟨s11/2,by omega⟩
      have visit := endb1 hp n below (by clear * - bd eq11 nn;omega) 
      rwa [show (17782373437+18596183472*n)=(16405+17496*r) by clear * - eq11 nn;omega] at visit
  have visit := upperOne hp r below (by clear * - bd ;omega) bad10 bad11
  exact visit
private theorem native {P : ℕ → Prop} (hp : Stable P) (h u : ℕ) (hu : 0<u) :
    P (2^h*u-1) ↔ P (3^h*u-1) := by
  induction h generalizing u with
  | zero => rfl
  | succ h ih =>
    let n := 2^h*u
    have hn : 0<n := Nat.mul_pos (by positivity) hu
    have turn : shortcutStep (2*n-1)=3*n-1 := by
      simp only [shortcutStep,Nat.even_iff]; split_ifs <;> omega
    have step := (turn ▸ hp (2*n-1))
    have tail := ih (3*u) (by omega)
    rw [show 2^h*(3*u)=3*n by dsimp [n];ring] at tail
    rw [show 2^(h+1)*u=2*n by dsimp [n];rw [pow_succ];ring,
      show 3^(h+1)*u=3^h*(3*u) by rw [pow_succ];ring]
    exact step.trans tail

private theorem plusTwin {P : ℕ → Prop} (hp : Stable P) {Y h u : ℕ}
    (shape : Y=2^h*u) (hu : 0<u) (phase : (3^h*u)%4=3) :
    P (Y-1) ↔ P (2*Y-1) := by
  have f := adaptive_free_phase hp phase
  have a := native hp h u hu
  have b := native hp h (3*u) (by omega)
  rw [show 3^h*(3*u)=3*(3^h*u) by ring,
    show 2^h*(3*u)=3*Y by rw [shape];ring] at b
  have ty : 0<Y := shape ▸ Nat.mul_pos (by positivity) hu
  have s : shortcutStep (2*Y-1)=3*Y-1 := by simp only [shortcutStep,Nat.even_iff];split_ifs <;> omega
  rw [←shape] at a
  exact a.trans (f.trans (b.symm.trans (s ▸ hp (2*Y-1)).symm))

private theorem oneTrit {P : ℕ → Prop} (hp : Stable P) {B Y : ℕ}
    (ev : Y%2=0) (tr : Y%4782969=1) (bd : 32*Y≤B) (below : Below P B) :
    P (2*Y-1) ↔ P 1 := by
  let q:=Y/4782969
  have hs : 1+4782969*q=Y := tr ▸ Nat.mod_add_div Y 4782969
  have h2 := congrArg (fun x : ℕ => x%2) hs
  change (1+4782969*q)%2=Y%2 at h2
  rw [Nat.add_mod,Nat.mul_mod,ev] at h2
  norm_num at h2
  have hq : q%2=1 := by clear * - h2; omega
  let r:=q/2
  have qr : 1+2*r=q := hq ▸ Nat.mod_add_div q 2
  have eq : Y=4782970+9565938*r := by clear * - hs qr; omega
  have out := tritK hp r below (by clear * - eq bd;omega)
  simpa only [show 2*Y-1=9565939+19131876*r by clear * - eq;omega] using out

set_option maxHeartbeats 1400000 in
private theorem pricedUpper {P : ℕ → Prop} (hp : Stable P) {B Y h u : ℕ}
    (ev : Y%2=0) (adm : Y%243=1) (ys : Y=2^h*u) (hu : 0<u)
    (phase : (3^h*u)%4=1) (bd : 32*Y≤B) (below : Below P B) :
    P (3*Y-1) ↔ P 1 := by
  let hw := shallowAdaptiveTriplingWeight_compatible
  have hy : 1<Y := by clear * - ev adm; omega
  have turn : shortcutStep (2*Y-1)=3*Y-1 := by simp only [shortcutStep,Nat.even_iff]; split_ifs <;> omega
  have link : P (3*Y-1) ↔ P (2*Y-1) := (turn ▸ hp (2*Y-1)).symm
  by_cases deep : 128∣Y
  · let n := (Y-1)/3
    have Yeq : 1+3*n=Y := by clear * - adm; dsimp [n];omega
    have hcap : 81∣n := by clear * - adm; dsimp [n];omega
    have f := TriplingTiedDeepBridge.fundedPair hp hw (B:=B) hcap (Yeq.symm ▸ deep)
      (by dsimp [n];omega) below
    rw [Yeq] at f; exact link.trans f.2
  by_cases ex : 16384∣Y+8
  · exact link.trans (minusEightFundedPair hp hw (by rw [← Nat.mod_mod_of_dvd Y (by decide : 3∣243),adm] : Y%3=1)
      ex (by clear * - hy bd;omega) below).2
  by_cases one : Y%4782969=1
  · exact link.trans (oneTrit hp ev one bd below)
  have w : W Y ≤ Y := by
    apply hw.2.2
    · unfold extendedTriplingWeight
      have minus : Y%4782969≠4782952 := avoid (by decide : 243∣4782969) (by rw [adm];decide)
      have h0 : Y%1099511627776≠0 := avoid (by decide : 128∣1099511627776) (by change Y%128≠0; exact fun h => deep (Nat.dvd_of_mod_eq_zero h))
      have h8 : Y%1099511627776≠1099511627768 := avoid (by decide : 16384∣1099511627776) (by change Y%16384≠16376;intro h;apply ex;exact ⟨Y/16384+1,by have e:=Nat.mod_add_div Y 16384; omega⟩)
      have notOdd (m a : ℕ) (hm : 2∣m) (ha : a%2=1) : Y%m≠a := avoid hm (by rw [ev,ha];decide)
      simp only [one,minus,h0,h8,notOdd 8192 2031 (by decide) (by decide),notOdd 16 1 (by decide) (by decide),
        notOdd 1099511627776 1099511627775 (by decide) (by decide),notOdd 1099511627776 1099511627759 (by decide) (by decide),ite_false,one_mul]
    · exact Or.inl (by omega)
    · omega
  have feed := useGate below (by omega) (by rw [← Nat.mod_mod_of_dvd Y (by decide : 9∣243),adm] : Y%9=1) w (by omega)
  have ypaid : P Y ↔ P 1 := by
    have s : shortcutStep Y=Y/2 := by simp [shortcutStep,Nat.even_iff,ev]
    exact (s ▸ hp Y).trans (paid hp below (by omega) (by omega))
  have m : (3^h*(3*u))%4=3 := by rw [show 3^h*(3*u)=3*(3^h*u) by ring]; omega
  have twin := plusTwin hp (show 3*Y=2^h*(3*u) by rw [ys]; ring) (by omega) m
  have s : shortcutStep (2*(3*Y)-1)=9*Y-1 := by simp only [shortcutStep,Nat.even_iff];split_ifs <;> omega
  exact twin.trans ((s ▸ hp (2*(3*Y)-1)).trans (feed.symm.trans ypaid))
private theorem firstPhase {P : ℕ → Prop} (hp : Stable P) {B t : ℕ}
    (ht : t%4=1) (bd : 19+9216*t≤B) (below : Below P B) :
    P (2+729*t) ↔ P (5+2187*t) := by
  let K:=1+243*t
  let S:=K/4
  have eq : K=4*S := by dsimp [K,S];omega
  have ps : 0<S := by dsimp [K,S];omega
  obtain ⟨h,u,hu,shape⟩:=Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt ps)
  have up:=hu.pos
  let q:=3^h*u
  have qodd : Odd q := (Odd.pow (by decide : Odd 3)).mul hu
  have v3 : P (3*K-1) ↔ P (27*q-1) := by
    have v:=native hp (h+2) (3*u) (by omega)
    rw [show 2^(h+2)*(3*u)=3*K by rw [eq,shape,pow_add];ring,
      show 3^(h+2)*(3*u)=27*q by dsimp [q];rw [pow_add];ring] at v
    exact v
  have v9 : P (9*K-4) ↔ P (9*q-1) := by
    have v:=native hp h (9*u) (by omega)
    rw [show 2^h*(9*u)=9*S by rw [shape];ring,show 3^h*(9*u)=9*q by dsimp[q];ring] at v
    have s : shortcutStep^[2] (9*K-4)=9*S-1 := by
      rw [show 9*K-4=2^2*(9*S-1) by omega]; exact shortcutFork_halvings 2 _
    exact (s ▸ orbit hp 2 _).trans v
  change P (2+729*t) ↔ P (5+2187*t)
  rw [show 2+729*t=3*K-1 by dsimp[K];omega,show 5+2187*t=9*K-4 by dsimp[K];omega]
  by_cases three : q%4=3
  · have free := adaptive_free_phase hp (show (9*q)%4=3 by omega)
    rw [show 3*(9*q)=27*q by ring] at free
    exact v3.trans (free.symm.trans v9.symm)
  have one : q%4=1 := by have := Nat.odd_iff.mp qodd; omega
  have kphase : (3^(h+2)*u)%4=1 := by
    rw [show 3^(h+2)*u=9*q by dsimp [q];rw [pow_add];ring]; omega
  have kshape : K=2^(h+2)*u := by rw [eq,shape,pow_add];ring
  have left := pricedUpper hp (Y:=K) (by clear * - eq;omega) (by dsimp[K];omega) kshape up kphase
    (by dsimp [K];clear * - ht bd;omega) below
  have v2 := native hp (h+1) u up
  rw [show 2^(h+1)*u=2*S by rw [shape,pow_succ];ring,
    show 3^(h+1)*u=3*q by dsimp[q];rw [pow_succ];ring] at v2
  have free := adaptive_free_phase hp (show (3*q)%4=3 by omega)
  rw [show 3*(3*q)=9*q by ring] at free
  have p := paid hp below (n:=2*S-1) (by omega) (by dsimp [S,K];clear * - ht bd;omega)
  exact left.trans ((v9.trans (free.symm.trans (v2.symm.trans p))).symm)
private theorem binParam1 (t u : ℕ) (phase : u%4=3) (eq : 7+2187*t=4*u) : ∃r : ℕ,t=15+16*r := by
  let q := u/4
  have qq : 3+4*q=u := phase ▸ Nat.mod_add_div u 4
  have he : (7:ℤ)+2187*(t:ℤ)=12+16*(q:ℤ) := by
    have hh : 7+2187*t=12+16*q := by rw [eq,←qq];ring
    exact_mod_cast hh
  let z : ℤ := (-410)*((t:ℤ)-15)+3*((q:ℤ)-2050)
  have hz : (t:ℤ)=15+16*z := by dsimp[z];linarith only [he]
  clear * - hz
  exact ⟨z.toNat,by omega⟩

private theorem binParam2 (t u : ℕ) (phase : u%4=1) (eq : 7+2187*t=8*u) : ∃r : ℕ,t=3+32*r := by
  let q := u/4
  have qq : 1+4*q=u := phase ▸ Nat.mod_add_div u 4
  have he : (7:ℤ)+2187*(t:ℤ)=8+32*(q:ℤ) := by
    have hh : 7+2187*t=8+32*q := by rw [eq,←qq];ring
    exact_mod_cast hh
  let z : ℤ := (-205)*((t:ℤ)-3)+3*((q:ℤ)-205)
  have hz : (t:ℤ)=3+32*z := by dsimp[z];linarith only [he]
  clear * - hz
  exact ⟨z.toNat,by omega⟩

private theorem binParam3 (t u : ℕ) (phase : u%4=3) (eq : 7+2187*t=16*u) : ∃r : ℕ,t=27+64*r := by
  let q := u/4
  have qq : 3+4*q=u := phase ▸ Nat.mod_add_div u 4
  have he : (7:ℤ)+2187*(t:ℤ)=48+64*(q:ℤ) := by
    have hh : 7+2187*t=48+64*q := by rw [eq,←qq];ring
    exact_mod_cast hh
  let z : ℤ := (-1196)*((t:ℤ)-27)+35*((q:ℤ)-922)
  have hz : (t:ℤ)=27+64*z := by dsimp[z];linarith only [he]
  clear * - hz
  exact ⟨z.toNat,by omega⟩

private theorem binParam4 (t u : ℕ) (phase : u%4=1) (eq : 7+2187*t=32*u) : ∃r : ℕ,t=107+128*r := by
  let q := u/4
  have qq : 1+4*q=u := phase ▸ Nat.mod_add_div u 4
  have he : (7:ℤ)+2187*(t:ℤ)=32+128*(q:ℤ) := by
    have hh : 7+2187*t=32+128*q := by rw [eq,←qq];ring
    exact_mod_cast hh
  let z : ℤ := (-598)*((t:ℤ)-107)+35*((q:ℤ)-1828)
  have hz : (t:ℤ)=107+128*z := by dsimp[z];linarith only [he]
  clear * - hz
  exact ⟨z.toNat,by omega⟩

private theorem binParam5 (t u : ℕ) (phase : u%4=3) (eq : 7+2187*t=64*u) : ∃r : ℕ,t=75+256*r := by
  let q := u/4
  have qq : 3+4*q=u := phase ▸ Nat.mod_add_div u 4
  have he : (7:ℤ)+2187*(t:ℤ)=192+256*(q:ℤ) := by
    have hh : 7+2187*t=192+256*q := by rw [eq,←qq];ring
    exact_mod_cast hh
  let z : ℤ := (-299)*((t:ℤ)-75)+35*((q:ℤ)-640)
  have hz : (t:ℤ)=75+256*z := by dsimp[z];linarith only [he]
  clear * - hz
  exact ⟨z.toNat,by omega⟩

private theorem binParam6 (t u : ℕ) (phase : u%4=1) (eq : 7+2187*t=128*u) : ∃r : ℕ,t=395+512*r := by
  let q := u/4
  have qq : 1+4*q=u := phase ▸ Nat.mod_add_div u 4
  have he : (7:ℤ)+2187*(t:ℤ)=128+512*(q:ℤ) := by
    have hh : 7+2187*t=128+512*q := by rw [eq,←qq];ring
    exact_mod_cast hh
  let z : ℤ := (-1243)*((t:ℤ)-395)+291*((q:ℤ)-1687)
  have hz : (t:ℤ)=395+512*z := by dsimp[z];linarith only [he]
  clear * - hz
  exact ⟨z.toNat,by omega⟩

private theorem binParam7 (t u : ℕ) (phase : u%4=3) (eq : 7+2187*t=256*u) : ∃r : ℕ,t=779+1024*r := by
  let q := u/4
  have qq : 3+4*q=u := phase ▸ Nat.mod_add_div u 4
  have he : (7:ℤ)+2187*(t:ℤ)=768+1024*(q:ℤ) := by
    have hh : 7+2187*t=768+1024*q := by rw [eq,←qq];ring
    exact_mod_cast hh
  let z : ℤ := (-1715)*((t:ℤ)-779)+803*((q:ℤ)-1663)
  have hz : (t:ℤ)=779+1024*z := by dsimp[z];linarith only [he]
  clear * - hz
  exact ⟨z.toNat,by omega⟩

private theorem binParam8 (t u : ℕ) (eq : 7+2187*t=512*u) : ∃r : ℕ,t=11+512*r := by
  let q := u
  have he : (7:ℤ)+2187*(t:ℤ)=0+512*(q:ℤ) := by
    simp only [zero_add];exact_mod_cast eq
  let z : ℤ := (-1243)*((t:ℤ)-11)+291*((q:ℤ)-47)
  have hz : (t:ℤ)=11+512*z := by dsimp[z];linarith only [he]
  clear * - hz
  exact ⟨z.toNat,by omega⟩

private theorem reconstructSub (m t V r T D a d : ℕ) (pos : 0 < m)
    (hV : m*V=7+2187*t) (ht : t=T+D*r)
    (seed : m*(a+1)=7+2187*T) (stride : m*d=2187*D) : V-1=a+d*r := by
  have mult : m*V=m*(a+d*r+1) := calc
    m*V=7+2187*t := hV
    _=(7+2187*T)+(2187*D)*r := by rw [ht]; ring
    _=m*(a+d*r+1) := by rw [←seed,←stride]; ring
  have e := Nat.eq_of_mul_eq_mul_left pos mult
  rw [e,Nat.add_sub_cancel]

set_option maxHeartbeats 2200000 in
private theorem secondPhase {P : ℕ → Prop} (hp : Stable P) {B t : ℕ}
    (ht : t%4=3) (bd : 19+9216*t≤B) (below : Below P B) :
    P (2+729*t) ↔ P (5+2187*t) := by
  generalize defA : (7+2187*t)/2=A
  have hA : 2*A=7+2187*t := by clear * - defA ht;omega
  clear defA
  have apos : 8≤A := by clear * - hA ht;omega
  have pe : A%2=0 := by clear * - hA ht;omega
  have pa : P A ↔ P 1 := by
    by_cases low : t%8=7
    · let r:=t/8
      have te : 7+8*r=t := low ▸ Nat.mod_add_div t 8
      have hc:=lowerOneAll hp r below (by clear * - bd te;omega)
      rwa [show 7658+8748*r=A by clear * - te hA;omega] at hc
    · have tr : t%8=3 := by clear * - ht low;omega
      let r:=t/8
      have te : 3+8*r=t := tr ▸ Nat.mod_add_div t 8
      have v:=join hp 3284 8748 547 1458 2 1 (by decide) (by decide) r
      have fee:=paid hp below (n:=547+1458*r) (by omega) (by clear * - te bd;omega)
      rw [show 3284+8748*r=A by clear * - hA te;omega] at v
      exact v.trans fee
  have down : P (A-1) ↔ P 1 := by
    let S:=A/2
    have eqS : A=2*S := by dsimp[S];clear * - pe;omega
    obtain ⟨h,u,hu,hs⟩:=Nat.exists_eq_two_pow_mul_odd (show S≠0 by omega)
    have up:=hu.pos
    have ashp : A=2^(h+1)*u := by rw [eqS,hs,pow_succ];ring
    let q:=3^(h+1)*u
    have oq : Odd q := (Odd.pow (by decide : Odd 3)).mul hu
    by_cases three : q%4=3
    · have twin:=plusTwin hp ashp up three
      let r:=t/4
      have te : 3+4*r=t := ht ▸ Nat.mod_add_div t 4
      have aa : A-1=3283+4374*r := by clear * - te hA;omega
      have ee : 2*A-1=6567+8748*r := by clear * - te hA;omega
      rw [aa,ee] at twin
      exact aa.symm ▸ plusAll hp r below (by clear * - te bd;omega) twin
    have one : q%4=1 := by have ho:=Nat.odd_iff.mp oq;clear * - ho three;omega
    have triple : q=3*(3^h*u) := by dsimp[q];rw [pow_succ];ring
    have pre : (3^h*u)%4=3 := by rw [triple] at one;clear * - one;omega
    have hS : 4*S=7+2187*t := by rw [←hA,eqS];ring
    have twin := (plusTwin hp hs up pre).symm
    rw [←eqS] at twin
    by_cases high : 7≤h
    · let v:=2^(h-7)*u
      have pu : 2^(h+1)*u=256*v := by
        rw [show h+1=8+(h-7) by omega,pow_add]
        dsimp[v];ring
      obtain ⟨r,te⟩:=binParam8 t v (by clear * - pu ashp hA;omega)
      have hc:=highMinus hp r below (by clear * - te bd;omega)
      apply twin.trans
      exact (reconstructSub 4 t S r 11 512 6015 279936 (by decide) hS te (by decide) (by decide)).symm ▸ hc
    have bound : h≤6 := by omega
    change (3^(h+1)*u)%4=1 at one
    interval_cases h
    · have eu : u%4=3 := by clear * - one; rw [Nat.mul_mod] at one; norm_num at one; omega
      obtain ⟨r,te⟩:=binParam1 t u eu (by rw [←hA,ashp];ring)
      have hc:=upperOneAll hp r below (by clear * - te bd;omega)
      exact (reconstructSub 2 t A r 15 16 16405 17496 (by decide) hA te (by decide) (by decide)).symm ▸ hc
    · have eu : u%4=1 := by clear * - one; rw [Nat.mul_mod] at one; norm_num at one; omega
      obtain ⟨r,te⟩:=binParam2 t u eu (by rw [←hA,ashp];ring)
      have hc:=upperTwoAll hp r below (by clear * - te bd;omega)
      exact (reconstructSub 2 t A r 3 32 3283 34992 (by decide) hA te (by decide) (by decide)).symm ▸ hc
    · have eu : u%4=3 := by clear * - one; rw [Nat.mul_mod] at one; norm_num at one; omega
      obtain ⟨r,te⟩:=binParam3 t u eu (by rw [←hA,ashp];ring)
      have hc:=threeMinus hp r below (by clear * - te bd;omega)
      apply twin.trans
      exact (reconstructSub 4 t S r 27 64 14763 34992 (by decide) hS te (by decide) (by decide)).symm ▸ hc
    · have eu : u%4=1 := by clear * - one; rw [Nat.mul_mod] at one; norm_num at one; omega
      obtain ⟨r,te⟩:=binParam4 t u eu (by rw [←hA,ashp];ring)
      have hc:=minus4 hp r below (by clear * - te bd;omega)
      apply twin.trans
      exact (reconstructSub 4 t S r 107 128 58503 69984 (by decide) hS te (by decide) (by decide)).symm ▸ hc
    · have eu : u%4=3 := by clear * - one; rw [Nat.mul_mod] at one; norm_num at one; omega
      obtain ⟨r,te⟩:=binParam5 t u eu (by rw [←hA,ashp];ring)
      have hc:=minus5 hp r below (by clear * - te bd;omega)
      apply twin.trans
      exact (reconstructSub 4 t S r 75 256 41007 139968 (by decide) hS te (by decide) (by decide)).symm ▸ hc
    · have eu : u%4=1 := by clear * - one; rw [Nat.mul_mod] at one; norm_num at one; omega
      obtain ⟨r,te⟩:=binParam6 t u eu (by rw [←hA,ashp];ring)
      have hc:=minus6 hp r below (by clear * - te bd;omega)
      apply twin.trans
      exact (reconstructSub 4 t S r 395 512 215967 279936 (by decide) hS te (by decide) (by decide)).symm ▸ hc
    · have eu : u%4=3 := by clear * - one; rw [Nat.mul_mod] at one; norm_num at one; omega
      obtain ⟨r,te⟩:=binParam7 t u eu (by rw [←hA,ashp];ring)
      have hc:=minus7 hp r below (by clear * - te bd;omega)
      apply twin.trans
      exact (reconstructSub 4 t S r 779 1024 425919 559872 (by decide) hS te (by decide) (by decide)).symm ▸ hc
  have l : shortcutStep (2+729*t)=A := by
    have par : (2+729*t)%2≠0 := by clear * - ht;omega
    simp only [shortcutStep,Nat.even_iff,par,ite_false];clear * - hA;omega
  have r : shortcutStep (5+2187*t)=A-1 := by
    have par : (5+2187*t)%2=0 := by clear * - ht;omega
    simp only [shortcutStep,Nat.even_iff,par,ite_true];clear * - hA;omega
  exact (l ▸ hp _).trans (pa.trans (down.symm.trans (r ▸ hp _).symm))

/-- At exact lower halving width four, all odd row cofactors use their original tripling budget. -/
theorem agreement_of_odd_cofactor {P : ℕ → Prop} (hp : ∀ x,P x ↔ P (shortcutStep x))
    (t : ℕ) (ht : Odd t)
    (below : TriplingAgreementBelowWith shallowAdaptiveTriplingWeight P (19+9216*t)) :
    P (17+7776*t) ↔ P (16+7776*t) := by
  have phase : P (2+729*t) ↔ P (5+2187*t) := by
    by_cases one : t%4=1
    · exact firstPhase hp one (by rfl) below
    · have odd:=Nat.odd_iff.mp ht
      exact secondPhase hp (by omega) (by rfl) below
  have l := join hp 17 7776 5 2187 5 0 (by decide) (by decide) t
  have r := join hp 16 7776 2 729 5 0 (by decide) (by decide) t
  exact l.trans (phase.symm.trans r.symm)

#print axioms agreement_of_odd_cofactor
end CollatzConjecture.TriplingLowerFirstOddE4
