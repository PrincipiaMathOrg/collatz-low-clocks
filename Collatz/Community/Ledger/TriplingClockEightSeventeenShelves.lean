import Collatz.Community.Ledger.TriplingClockEightDeepFifth
namespace CollatzConjecture.TriplingClockEightSeventeenShelves
open TriplingAffineRoute TriplingAffinePairRoute TriplingClockNineZeroPriceBank
open private decode from Collatz.Community.Ledger.TriplingDyadicRankHighClocks
open private avoid coordinates from Collatz.Community.Ledger.TriplingClockTenEvenProfiles
open private low_high from Collatz.Community.Ledger.TriplingClockTenEvenReceiver
open private labels from Collatz.Community.Ledger.TriplingDyadicRankInterval
set_option maxHeartbeats 6000000
set_option maxRecDepth 22000
private theorem raw {base : ℕ→ℕ} (hb:TriplingRaisedWeightCompatible base) {n : ℕ}
    (dy:n%16=2 ∨ n%16=8) (bin:n%1099511627776≠1099511627768)
    (tr:n%4782969≠1) (tm:n%4782969≠4782952) : rank base n≤n := by
  have oddR (m r : ℕ) (hm:2∣m) (hr:r%2=1) : n%m≠r := by
    have ev:n%2=0 := by clear * -dy;omega
    apply avoid hm
    rw [ev,hr];decide
  have zeroR (m r : ℕ) (hm:16∣m) (hr:r%16=0) : n%m≠r := by
    apply avoid hm
    rw [hr];clear * -dy;omega
  have light : extendedTriplingWeight n=n := by
    simp only [extendedTriplingWeight,ite_eq_right (oddR 8192 2031 (by decide) (by decide)),
      ite_eq_right (oddR 16 1 (by decide) (by decide)),ite_eq_right tr,ite_eq_right tm,
      ite_eq_right (oddR 1099511627776 1099511627759 (by decide) (by decide)),ite_eq_right bin,
      ite_eq_right (oddR 1099511627776 1099511627775 (by decide) (by decide)),
      ite_eq_right (zeroR 1099511627776 0 (by decide) (by decide)),one_mul]
  have cheap:=hb.2.2 n light (Or.inl (oddR 4 1 (by decide) (by decide))) (oddR 262144 194543 (by decide) (by decide))
  have off : ¬TriplingAffinePriceBank.mask n := by
    simp only [TriplingAffinePriceBank.mask,not_or]
    exact ⟨zeroR 256 0 (by decide) (by decide),zeroR 512 128 (by decide) (by decide),oddR 4 1 (by decide) (by decide)⟩
  have sparse : ¬(n%TriplingAffinePriceBank.sparseMod=TriplingAffinePriceBank.sparseResidue ∨ n%512=384) := by
    simp only [not_or];exact ⟨oddR _ _ (by decide) (by decide),zeroR 512 384 (by decide) (by decide)⟩
  have wk : n%20266198323167232≠5912132844161260 := by clear * -dy;omega
  simpa only [rank_eq_of_off base (oddR 9216 19 (by decide) (by decide)),TriplingClockNineWeakPriceBank.rank,
    TriplingClockTenPolePriceBank.rank,TriplingAffinePriceBank.rank, TriplingClockTwelvePriceBank.rank,
    TriplingClockElevenPriceBank.rank,TriplingClockTwelvePriceBank.raiseRank,
    ite_eq_right (oddR 36864 4627 (by decide) (by decide)),ite_eq_right (oddR 73728 59923 (by decide) (by decide)),
    ite_eq_right (zeroR 512 192 (by decide) (by decide)),ite_eq_right off,ite_eq_right sparse,ite_eq_right wk,
    ite_eq_right (oddR 9795520512 5385623059 (by decide) (by decide))] using cheap
private structure Shelf where
  den : ℕ
  bin : ℕ
  tern : ℕ
  donor : ℕ
  lowerWord : List ℕ
  upperWord : List ℕ
  targetWord : List ℕ
private def Shelf.fee (s : Shelf) := s.bin*s.tern
private def Shelf.low (s:Shelf) : Route := .join (decode "HHH") s.lowerWord
private def Shelf.up (s:Shelf) : Route := .join s.upperWord s.targetWord
private def shelf (i : Fin 6) : Shelf :=
  let L := i.val+1
  let den:=if i.val=0 then 32 else 2^(11*L-1)
  let bin:=if i.val=0 then 32 else 1024
  ⟨den,bin,3^(7*L-5),den/2^(4*L-3),List.replicate (7*L-5) 2,
   if i.val=0 then decode "OOOHH" else decode "OOOHHOOHHH",
   if i.val=0 then decode "OOOOHO" else (List.replicate L (decode "OOOOHOOOHHH")).flatten⟩
private def Approved (s:Shelf) : Prop :=
  9 ≤ s.fee ∧ 0 < s.den ∧ 2 ≤ s.donor ∧ 16∣s.fee ∧ 9∣s.fee ∧
  81*s.fee≤1024*s.den ∧ s.den=(s.den/s.bin)*s.bin ∧ Nat.Coprime (2^40) s.tern ∧
  (s.donor*2=s.den ∨ 3078*s.donor≤1024*s.den) ∧ (s.tern=9 ∨ 27∣s.tern) ∧
  accepts rule s.low (1,0) (s.fee-8,s.fee) (s.donor-1,s.donor)=true ∧
  accepts rule s.up (1,0) (9*s.fee-73,9*s.fee) (18*s.den-17,18*s.den)=true
private instance (s:Shelf) : Decidable (Approved s) := by unfold Approved;infer_instance
private theorem approved : ∀ i:Fin 6, Approved (shelf i) := by decide +kernel

private theorem chooseShelf {q:ℕ} (lo:32∣q) (hi:¬2^95∣q) :
    ∃ i:Fin 6,(shelf i).den∣q ∧ ¬((2^40)*((shelf i).den/(shelf i).bin))∣q := by
  by_cases h₁:2^40∣q
  · by_cases h₂:2^51∣q
    · by_cases h₃:2^62∣q
      · by_cases h₄:2^73∣q
        · by_cases h₅:2^84∣q
          · exact ⟨5,(by decide : (shelf 5).den∣2^84).trans h₅,hi⟩
          · exact ⟨4,(by decide : (shelf 4).den∣2^73).trans h₄,h₅⟩
        · exact ⟨3,(by decide : (shelf 3).den∣2^62).trans h₃,h₄⟩
      · exact ⟨2,(by decide : (shelf 2).den∣2^51).trans h₂,h₃⟩
    · exact ⟨1,(by decide : (shelf 1).den∣2^40).trans h₁,h₂⟩
  · exact ⟨0,lo,h₁⟩

private theorem shelfPaid {P:ℕ→Prop} {base:ℕ→ℕ} (hp:∀ x,P x↔P (shortcutStep x))
    (hb:TriplingRaisedWeightCompatible base) {q B:ℕ} (qpos:0<q) (tr:q%27=19)
    (wallet:81*B+340=1024*q) (deep:32∣q) (cap:¬2^95∣q)
    (half:P (q/2-1)↔P 1) (below:TriplingAgreementBelowWith (rank base) P B) : P (18*q-17)↔P 1 := by
  obtain ⟨i,div,stop⟩:=chooseShelf deep cap
  let s:=shelf i
  change s.den∣q at div
  change ¬2^40*(s.den/s.bin)∣q at stop
  obtain ⟨n,hq⟩:=div
  have np:0<n := by
    by_contra hn
    have nz:n=0 := by omega
    rw [nz,Nat.mul_zero] at hq
    exact (Nat.ne_of_gt qpos hq)
  have secure:Approved s:=approved i
  obtain ⟨hf,hd,dd,dy,ad,room,splitDen,co,source,tc,lc,uc⟩:=secure
  let F:=s.fee*n-8
  have lin : F+8=s.fee*n := by
    dsimp only [F]; have h: s.fee ≤ s.fee*n := Nat.le_mul_of_pos_right _ np;omega
  have off : ¬2^40∣s.bin*n := by
    intro hx;obtain ⟨z,hz⟩:=hx
    apply stop
    use z
    calc q = (s.den/s.bin)*(s.bin*n) := by rw [←Nat.mul_assoc,←splitDen,hq]
         _ = (2^40*(s.den/s.bin))*z := by rw [hz];ring
  have no : ¬2^40∣s.fee*n := by
    intro hx
    have hx' : 2^40∣s.tern*(s.bin*n) := by simpa only [Shelf.fee,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hx
    exact off (co.dvd_of_dvd_mul_left hx')
  have fbin : F%1099511627776≠1099511627768 := by
    intro bad
    apply no
    rw [←lin]
    exact Nat.dvd_of_mod_eq_zero (by clear * -bad;omega)
  have bin : F%16=8 := by
    have h:=dy.trans (dvd_mul_right s.fee n)
    rw [←lin] at h;clear * -h;omega
  have a : F%9=1 := by
    have h:=ad.trans (dvd_mul_right s.fee n)
    rw [←lin] at h;clear * -h;omega
  have fold (b : s.tern=9) : F+8=9*q := by
    have same : s.tern=9 → s.bin=s.den := by
      have test : ∀ j:Fin 6,(shelf j).tern=9 → (shelf j).bin=(shelf j).den := by decide +kernel
      exact test i
    rw [lin,hq,show s.fee=s.bin*s.tern from rfl,same b,b];ring
  have ft : F%4782969≠1 ∧ F%4782969≠4782952 := by
    rcases tc with ht|ht
    · have h:=fold ht;clear * -h tr;omega
    · have d27:27∣s.fee*n := by
        obtain ⟨z,hz⟩:=ht;use s.bin*z*n;rw [Shelf.fee,hz];ring
      rw [←lin] at d27;clear * -d27;omega
  have floor:B≤rank base B := (extendedTriplingWeight_ge B).trans ((hb.1 _).trans (bounds hb _).1)
  have froom:F<B := by
    have t:=Nat.mul_le_mul_right n room
    rw [Nat.mul_assoc,Nat.mul_assoc,←lin,←hq] at t
    clear * -wallet t;omega
  have gate:=below F (by clear * -a;omega) a ((raw hb (Or.inr bin) fbin ft.1 ft.2).trans_lt (froom.trans_le floor))
  have pr:=prices hb
  have pay:=fun x pos price => initial_interval (P:=P) (V:=rank base) (B:=B) (n:=x) hp pr below pos price
  let k:=n-1
  have nk:n=1+k := by dsimp only [k];omega
  have small:value (1,0) k≤rank base B := by change 1+0*k≤_;exact ((show 1+0*k≤B by clear * -froom;omega).trans floor)
  have lower:=sound hp pr below pay s.low _ _ _ k small lc
  have upper:=sound hp pr below pay s.up _ _ _ k small uc
  have align (c d:ℕ) (dc:d≤c) : value (c-d,c) k=c*n-d := by
    dsimp only [value];rw [nk,Nat.mul_add,Nat.mul_one];omega
  rw [align s.fee 8 (by omega),align s.donor 1 (by omega)] at lower
  have f9 : 9*s.fee*n-73=9*F-1 := by rw [Nat.mul_assoc,←lin];omega
  have f18 : 18*s.den*n-17=18*q-17 := by rw [Nat.mul_assoc,←hq]
  rw [align _ 73 (by clear * -hf;omega),align _ 17 (by clear * -hd;omega),f9,f18] at upper
  apply upper.symm.trans (gate.symm.trans (lower.trans ?_))
  rcases source with eq|afford
  · have same : s.donor*n*2=q := by rw [hq,←eq];ring
    rwa [show s.donor*n=q/2 by omega]
  · apply pay _ (by have hm:=Nat.le_mul_of_pos_right s.donor np;clear * -dd hm;omega)
    have t:=Nat.mul_le_mul_right n afford
    rw [Nat.mul_assoc,Nat.mul_assoc,←hq] at t
    exact (show 38*(s.donor*n-1)<B by clear * -t wallet;omega).trans_le floor

private theorem eMinusIndex {x k:ℕ} (xk:x=2008+6912*k) (bin:k%2=0) (test:x%4782969=4782952) :
    ∃ t,k=343914+354294*t := by
  have both : 2008+6912*k ≡ 2008+6912*343914 [MOD 4782969] := by
    change (2008+6912*k)%4782969=_
    rw [←xk,test]
  have cc:=Nat.ModEq.add_left_cancel' 2008 both
  have raw : 27*(256*k) ≡ 27*(256*343914) [MOD 27*177147] := by
    simpa only [←Nat.mul_assoc] using cc
  have fact := Nat.ModEq.mul_left_cancel' (by decide : 27≠0) raw
  have t3 : k ≡ 343914 [MOD 177147] := fact.cancel_left_of_coprime (by decide)
  have t2 : k ≡ 343914 [MOD 2] := by change k%2=_;rw [bin]
  exact coordinates (by decide : Nat.Coprime 2 177147) (by decide) t2 t3

private theorem positiveIndex {x k:ℕ} (xk:x=2674+9216*k) (bin:k%16=12) (test:x%4782969=1) :
    ∃ t,k=96012+8503056*t := by
  have both : 2674+9216*k ≡ 2674+9216*96012 [MOD 4782969] := by
    change (2674+9216*k)%4782969=_
    rw [←xk,test]
  have cc:=Nat.ModEq.add_left_cancel' 2674 both
  have raw : 9*(1024*k) ≡ 9*(1024*96012) [MOD 9*531441] := by
    simpa only [←Nat.mul_assoc] using cc
  have fact := Nat.ModEq.mul_left_cancel' (by decide : 9≠0) raw
  have t3 : k ≡ 96012 [MOD 531441] := fact.cancel_left_of_coprime (by decide)
  have t2 : k ≡ 96012 [MOD 16] := by change k%16=_;rw [bin]
  exact coordinates (by decide : Nat.Coprime 16 531441) (by decide) t2 t3

private theorem negativeIndex {x k:ℕ} (xk:x=2674+9216*k) (bin:k%16=12) (test:x%4782969=4782952) :
    ∃ t,k=5693788+8503056*t := by
  have both : 2674+9216*k ≡ 2674+9216*5693788 [MOD 4782969] := by
    change (2674+9216*k)%4782969=_
    rw [←xk,test]
  have cc:=Nat.ModEq.add_left_cancel' 2674 both
  have raw : 9*(1024*k) ≡ 9*(1024*5693788) [MOD 9*531441] := by
    simpa only [←Nat.mul_assoc] using cc
  have fact := Nat.ModEq.mul_left_cancel' (by decide : 9≠0) raw
  have t3 : k ≡ 5693788 [MOD 531441] := fact.cancel_left_of_coprime (by decide)
  have t2 : k ≡ 5693788 [MOD 16] := by change k%16=_;rw [bin]
  exact coordinates (by decide : Nat.Coprime 16 531441) (by decide) t2 t3

private def ePriceLo:Route := .join (decode "HHHOO") (decode "OOOO")
private theorem ePriceLo_ok : accepts rule ePriceLo (5356, 36864) (2008, 13824) (111, 768)=true := by decide +kernel

private def ePriceUp:Route := .join (decode "OOOHHHHHH") (decode "OO")
private theorem ePriceUp_ok : accepts rule ePriceUp (5356, 36864) (18071, 124416) (423, 2916)=true := by decide +kernel

private def eExceptLow:Route := .interval (decode "OOIDDIDDDIDDIDDIIRHHOHHHOOOOOHHOHDIIDIIII") (decode "")
private theorem eExceptLow_ok : accepts rule eExceptLow (6339028204, 6530347008) (501427035, 516560652) (1, 0)=true := by decide +kernel

private def eExceptHigh:Route := .interval (decode "OOIIIDIDIIDIDDIDDDIIDIDIDDIIRHHOHHHHOOOOOOOOOOHOHHOOHHOIDDIIDDIDIIIIIIIIII") (decode "")
private theorem eExceptHigh_ok : accepts rule eExceptHigh (6339028204, 6530347008) (1504281107, 1549681956) (1, 0)=true := by decide +kernel

private theorem original {P:ℕ→Prop} {base:ℕ→ℕ} (hp:∀ n,P n↔P (shortcutStep n))
    (hb:TriplingRaisedWeightCompatible base) {u v q:ℕ} (odd:Odd v)
    (adm:(4*u)%9=1) (shape:243*u=1+256*v) (coord:3*q=v+1)
    (below:TriplingAgreementBelowWith (rank base) P (4*u)) :
    ((P (4*u)↔P (9*(4*u)-1)) ↔ (P v↔P 1)) := by
  have pq := (TriplingClockEightFundedBase.sites (d:=2) (D:=5) hp hb odd adm (by decide) (by decide) shape below).2.1
  rw [show (v+1)/3=q by clear * -coord;omega] at pq
  have pos:0<u:=by clear * -shape;omega
  have upper:=triplingUpperHalving_upperLabel (h:=2) (d:=5) (g:=8) hp pos (by decide) (by decide) shape
  have lower:=(labels hp (shortcutFork_halvings 2 u)).trans (TriplingClockEightPairReduction.middle_labels hp (Or.inr rfl) shape coord)
  change P (4*u)↔P q at lower
  change P (9*(4*u)-1)↔P v at upper
  exact (iff_congr (lower.trans pq) upper).trans Iff.comm

/-- Throughout 4∣q the lower native grade is funded at the physical parent.
The exceptional ternary charge also funds v directly. -/
theorem lower {P:ℕ→Prop} {base:ℕ→ℕ} (hp:∀ n,P n↔P (shortcutStep n))
    (hb:TriplingRaisedWeightCompatible base) {u v q:ℕ} (odd:Odd v)
    (adm:(4*u)%9=1) (shape:243*u=1+256*v) (coord:3*q=v+1) (four:4∣q)
    (below:TriplingAgreementBelowWith (rank base) P (4*u)) :
    (P (q-1)↔P 1) ∧ (((128*q-56)/27)%4782969=4782952 → (P v↔P 1)) := by
  let k:=u/4608
  let j:=k/2
  let e:=2008+6912*k
  have ov:=Nat.odd_iff.mp odd
  have uk:u=1339+4608*k := by dsimp only [k];clear * -ov shape adm;omega
  have qk:q=424+1458*k := by clear * -uk shape coord;omega
  have kj:k=2*j := by dsimp only [j];clear * -qk four;omega
  have floor:4*u≤rank base (4*u):=(extendedTriplingWeight_ge _).trans ((hb.1 _).trans (bounds hb _).1)
  have pr:=prices hb
  have pay:=fun n pos fee => initial_interval (P:=P) (V:=rank base) (B:=4*u) (n:=n) hp pr below pos fee
  rw [show (128*q-56)/27=e by dsimp only [e];clear * -qk;omega]
  by_cases off:e%4782969=4782952
  · obtain ⟨t,kt⟩:=eMinusIndex (x:=e) rfl (by clear * -kj;omega) off
    have pc:value (6339028204, 6530347008) t≤rank base (4*u) := by
      change 6339028204+6530347008*t≤_
      exact (show _=4*u by clear * -uk kt;omega).le.trans floor
    have eExceptLowHit:=sound hp pr below pay eExceptLow _ _ _ t pc eExceptLow_ok
    rw [show value (501427035, 516560652) t=q-1 by dsimp only [value];clear * -qk kt coord;omega] at eExceptLowHit
    have eExceptHighHit:=sound hp pr below pay eExceptHigh _ _ _ t pc eExceptHigh_ok
    rw [show value (1504281107, 1549681956) t=v by dsimp only [value];clear * -qk kt coord;omega] at eExceptHighHit
    exact ⟨by simpa only [value,zero_mul,Nat.add_zero] using eExceptLowHit,fun _ => by
      simpa only [value,zero_mul,Nat.add_zero] using eExceptHighHit⟩
  refine ⟨?_,fun contra => False.elim (off contra)⟩
  have cost:value (5356, 36864) j≤rank base (4*u) := by
    change 5356+36864*j≤_
    exact (show _=4*u by clear * -uk kj;omega).le.trans floor
  have ePriceLoHit:=sound hp pr below pay ePriceLo _ _ _ j cost ePriceLo_ok
  rw [show value (2008, 13824) j=e by dsimp only [value,e];clear * -kj;omega,
    show value (111, 768) j=111+384*k by dsimp only [value];clear * -qk kj;omega] at ePriceLoHit
  have ePriceUpHit:=sound hp pr below pay ePriceUp _ _ _ j cost ePriceUp_ok
  rw [show value (18071, 124416) j=9*e-1 by dsimp only [value,e];clear * -kj;omega,
    show value (423, 2916) j=q-1 by dsimp only [value];clear * -qk kj;omega] at ePriceUpHit
  have price:=raw hb (n:=e) (Or.inr (by dsimp only [e];clear * -k;omega)) (by dsimp only [e];clear * -k;omega)
    (by dsimp only [e];clear * -k;omega) off
  have gate:=below e (by dsimp only [e];clear * -k;omega) (by dsimp only [e];clear * -k;omega)
    (price.trans_lt ((show e<4*u by dsimp only [e];clear * -uk;omega).trans_le floor))
  have small:=pay (111+384*k) (by clear * -k;omega) ((show 38*(111+384*k)<4*u by clear * -uk;omega).trans_le floor)
  exact ePriceUpHit.symm.trans (gate.symm.trans (ePriceLoHit.trans small))

/-- The native residue-three phase settles this whole row already from height two. -/
theorem agreement_of_phase {P:ℕ→Prop} {base:ℕ→ℕ} (hp:∀ n,P n↔P (shortcutStep n))
    (hb:TriplingRaisedWeightCompatible base) {u v q h w:ℕ} (odd:Odd v)
    (adm:(4*u)%9=1) (shape:243*u=1+256*v) (coord:3*q=v+1) (four:4∣q)
    (fac:q=2^h*w) (ow:Odd w) (sign:(3^h*w)%4=3)
    (below:TriplingAgreementBelowWith (rank base) P (4*u)) : P (4*u)↔P (9*(4*u)-1) := by
  apply (original hp hb odd adm shape coord below).mpr
  have fn:=(low_high hp fac ow sign).1
  rw [show 3*q-1=v by clear * -coord;omega] at fn
  exact fn.trans (lower hp hb odd adm shape coord four below).1

private def positive:Route := .interval (decode "OOOOOIIIIDDDDIDDDIIIIDIRHOHHOHHOOOOHHOHOHOIDIDIIDIIII") (decode "")
private theorem positive_ok : accepts rule positive (1769698540, 156728328192) (419957759, 37192366944) (1, 0)=true := by decide +kernel

private def negative:Route := .interval (decode "IDIDIIDROOOOOHHIDIIII") (decode "")
private theorem negative_ok : accepts rule negative (104947905772, 156728328192) (24904629983, 37192366944) (1, 0)=true := by decide +kernel

private def direct:Route := .join (decode "HOHOOHOHO") (decode "")
private theorem direct_ok : accepts rule direct (226540, 294912) (113266, 147456) (53759, 69984)=true := by decide +kernel

private def target:Route := .join (decode "OHOHOHOH") (decode "")
private theorem target_ok : accepts rule target (226540, 294912) (1019393, 1327104) (322543, 419904)=true := by decide +kernel

private def neighborM:Route := .join (decode "") (decode "O")
private theorem neighborM_ok : accepts rule neighborM (226540, 294912) (26879, 34992) (17919, 23328)=true := by decide +kernel

private def neighborH:Route := .join (decode "") (decode "O")
private theorem neighborH_ok : accepts rule neighborH (226540, 294912) (80639, 104976) (53759, 69984)=true := by decide +kernel

/-- Every parameter on the original weak fifth-exponent row with native
valuation from five through ninety-four is settled, including both ternary charges. -/
theorem agreement {P:ℕ→Prop} {base:ℕ→ℕ} (hp:∀ n,P n↔P (shortcutStep n))
    (hb:TriplingRaisedWeightCompatible base) {u v q:ℕ} (odd:Odd v)
    (adm:(4*u)%9=1) (shape:243*u=1+256*v) (coord:3*q=v+1)
    (deep:32∣q) (cap:¬2^95∣q) (below:TriplingAgreementBelowWith (rank base) P (4*u)) :
    P (4*u)↔P (9*(4*u)-1) := by
  have qm:=(lower hp hb odd adm shape coord ((by decide : 4∣32).trans deep) below).1
  apply (original hp hb odd adm shape coord below).mpr
  let k:=u/4608
  let j:=k/16
  let g:=2674+9216*k
  have ov:=Nat.odd_iff.mp odd
  have uk:u=1339+4608*k := by dsimp only [k];clear * -ov shape adm;omega
  have qk:q=424+1458*k := by clear * -uk shape coord;omega
  have kj:k=12+16*j := by dsimp only [j];clear * -qk deep;omega
  have floor:4*u≤rank base (4*u):=(extendedTriplingWeight_ge _).trans ((hb.1 _).trans (bounds hb _).1)
  have pr:=prices hb
  have pay:=fun n pos fee => initial_interval (P:=P) (V:=rank base) (B:=4*u) (n:=n) hp pr below pos fee
  by_cases positiveT:g%4782969=1
  · obtain ⟨t,kt⟩:=positiveIndex (x:=g) rfl (by clear * -kj;omega) positiveT
    have cost : value (1769698540, 156728328192) t≤rank base (4*u) := by
      change 1769698540+156728328192*t≤_
      exact (show _=4*u by clear * -uk kt;omega).le.trans floor
    have hit:=sound hp pr below pay positive _ _ _ t cost positive_ok
    rw [show value (419957759, 37192366944) t=v by dsimp only [value];clear * -qk kt coord;omega] at hit
    simpa only [value,zero_mul,Nat.add_zero] using hit
  by_cases negativeT:g%4782969=4782952
  · obtain ⟨t,kt⟩:=negativeIndex (x:=g) rfl (by clear * -kj;omega) negativeT
    have cost : value (104947905772, 156728328192) t≤rank base (4*u) := by
      change 104947905772+156728328192*t≤_
      exact (show _=4*u by clear * -uk kt;omega).le.trans floor
    have hit:=sound hp pr below pay negative _ _ _ t cost negative_ok
    rw [show value (24904629983, 37192366944) t=v by dsimp only [value];clear * -qk kt coord;omega] at hit
    simpa only [value,zero_mul,Nat.add_zero] using hit
  have cost : value (226540, 294912) j≤rank base (4*u) := by
    change 226540+294912*j≤_
    exact (show _=4*u by clear * -uk kj;omega).le.trans floor
  have eq_g:value (113266, 147456) j=g := by dsimp only [value,g];clear * -qk uk kj coord;omega
  have eq_qg:value (1019393, 1327104) j=9*g-1 := by dsimp only [value,g];clear * -qk uk kj coord;omega
  have eq_v:value (53759, 69984) j=v := by dsimp only [value,g];clear * -qk uk kj coord;omega
  have eq_target:value (322543, 419904) j=18*q-17 := by dsimp only [value,g];clear * -qk uk kj coord;omega
  have eq_mid:value (26879, 34992) j=3*(q/2)-1 := by dsimp only [value,g];clear * -qk uk kj coord;omega
  have eq_hi:value (80639, 104976) j=9*(q/2)-1 := by dsimp only [value,g];clear * -qk uk kj coord;omega
  have eq_qm:value (17919, 23328) j=q-1 := by dsimp only [value,g];clear * -qk uk kj coord;omega
  have directHit:=sound hp pr below pay direct _ _ _ j cost direct_ok
  rw [eq_g,eq_v] at directHit
  have targetHit:=sound hp pr below pay target _ _ _ j cost target_ok
  rw [eq_qg,eq_target] at targetHit
  have neighborMHit:=sound hp pr below pay neighborM _ _ _ j cost neighborM_ok
  rw [eq_mid,eq_qm] at neighborMHit
  have neighborHHit:=sound hp pr below pay neighborH _ _ _ j cost neighborH_ok
  rw [eq_hi,eq_v] at neighborHHit

  have price:=raw hb (n:=g) (Or.inl (by dsimp only [g];clear * -k;omega))
    (by dsimp only [g];clear * -k;omega) positiveT negativeT
  have bought:=below g (by dsimp only [g];clear * -k;omega) (by dsimp only [g];clear * -k;omega)
    (price.trans_lt ((show g<4*u by dsimp only [g];clear * -uk;omega).trans_le floor))
  have nb:=TriplingLowerFirstHeightOneSandwich.neighbors hp (z:=q/2) (by clear * -qk;omega)
  rcases nb with l|r
  · have half:=l.trans (neighborMHit.trans qm)
    have shelf:=shelfPaid hp hb (q:=q) (by clear * -qk;omega) (by clear * -qk;omega)
      (by clear * -uk qk;omega) deep cap half below
    exact directHit.symm.trans (bought.trans (targetHit.trans shelf))
  · exact neighborHHit.symm.trans (r.trans (neighborMHit.trans qm))


private def shortBook : TriplingDescentWords.Tree :=
(.two (.two (.two (.two (.leaf []) (.two (.two (.leaf (decode "OOOHODDIIIRHI")) (.two (.leaf (decode "OOOHODDIIIRHI")) (.two (.two (.leaf (decode "OOOHODDIIIRHI")) (.two (.leaf (decode "OOOHODDIIIRHI")) (.leaf (decode "OOOHOOOHHHODDIDDIDIDIDDIDIIIRHHHIII")))) (.leaf (decode "OOOHODDIIIRHI"))))) (.leaf (decode "OOOHODDIIIRHI")))) (.two (.two (.leaf []) (.leaf (decode "OOOOHODDIIIIRHI"))) (.leaf []))) (.two (.leaf []) (.leaf (decode "OOHODDIIRHI")))) (.two (.two (.two (.two (.leaf (decode "OHHOHHI")) (.two (.two (.two (.two (.two (.leaf (decode "OHHOHOOOHHIDDDDDIDIIGHOHOHHOOOHHIDIIDDIIIDIRHI")) (.leaf (decode "OHHOHOOOHHIDDDDDIDIIGHOHOHHOOOHODDIIIIIDIDDDIDIIIRHHHIII"))) (.leaf (decode "IGHOHHHOHHOHHIDDDIIDRODDII"))) (.two (.leaf (decode "IGHOHHHOHHODDDDIDIIGHOHOHHOOHODDIIIIDIDDDIDIIIRHHHIII")) (.leaf (decode "IGHOHHHOHHODDDDIDIIGHOHOHHOOHHIDIDDIIIDIRHI")))) (.leaf (decode "IGHOHHHOHHH"))) (.two (.leaf (decode "OHHOHOHH")) (.leaf (decode "OHHOHODDIIDGOHHIDIIGHOHOHHHODDIIDIDDDIDIIIRHHHIII"))))) (.two (.leaf (decode "IGHOHHHHIDDIDIIDGOHHHOHHHHIDDIDGOHODDIIIDDIDDIIRHHOHHHOOHHHODDII")) (.two (.leaf (decode "IGHOHHHHHH")) (.two (.leaf (decode "OHHOOHHIDIDDIDIIDGOHHHOHHHOHH")) (.leaf (decode "OHHOOHHH")))))) (.two (.two (.two (.two (.leaf (decode "OHHHOOHH")) (.leaf (decode "OHHHOOHODDIRDDDIIIDIIII"))) (.two (.two (.leaf (decode "OHHHOOOHHIDDDDDIDIRHI")) (.leaf (decode "OHHHOOOHODDIIRDDDIIIDIIII"))) (.two (.leaf (decode "IGHOHHOHOOHODDIIDDIDDDIRHORHI")) (.two (.leaf (decode "OHHHOOOOHHIDIDDDDIDIRHI")) (.two (.leaf (decode "OHHHOOOOHODDIIIRDDDIIIDIIII")) (.three (.leaf (decode "IGHOHHOHODDIIIDDDDDIIIRHHHII")) (.leaf (decode "IGHOHHOHODDIIIDDDDDIIIRHHHII")) (.three (.leaf (decode "IGHOHHOHODDIIIDDDDDIIIRHHHII")) (.leaf (decode "IGHOHHOHOOHHIDDDIDDDIDIDIIIDIIRHHOOOOOHHIDIIII")) (.leaf (decode "IGHOHHOHODDIIIDDDDDIIIRHHHII"))))))))) (.two (.leaf (decode "OHHHOHH")) (.two (.leaf (decode "OHHHOHOODDDDIDIDIIDROOOOOHHHHODDDDIDIDDIDIRHOHOHOHHOHHIDDDIIIDIIII")) (.leaf (decode "OHHHOHOH"))))) (.leaf (decode "OHHHH")))) (.leaf (decode "OHODDIRHI"))))
private def phaseCell (k s M r : ℕ) : Prop :=
  (424+1458*k)%M=r ∧ (1458*s)%M=0
private instance (k s M r : ℕ) : Decidable (phaseCell k s M r) := by unfold phaseCell;infer_instance
private def shortTest (k s _ : ℕ) (word : List ℕ) : Bool :=
  decide (phaseCell k s 32 0 ∨ phaseCell k s 16 12 ∨ phaseCell k s 32 8 ∨ phaseCell k s 64 48) ||
  accepts rule (.interval word []) (5356+18432*k,18432*s) (1271+4374*k,4374*s) (1,0) ||
  accepts rule (.join word []) (5356+18432*k,18432*s) (1271+4374*k,4374*s) (141+486*k,486*s)
private theorem shortChecked : TriplingDescentWords.accepts shortTest 0 shortBook 0 1=true := by decide +kernel

private theorem getPhase {k s j q M r : ℕ} (h : phaseCell k s M r) (hq:q=424+1458*(k+s*j)) : q%M=r := by
  obtain ⟨h₁,h₂⟩:=h
  rw [hq,show 424+1458*(k+s*j)=(424+1458*k)+(1458*s)*j by ring,Nat.add_mod,Nat.mul_mod,h₁,h₂]
  simp only [zero_mul,Nat.zero_mod,Nat.add_zero]
  rw [←h₁,Nat.mod_mod]

private theorem short {P:ℕ→Prop} {base:ℕ→ℕ} (hp:∀ n,P n↔P (shortcutStep n))
    (hb:TriplingRaisedWeightCompatible base) {u v q:ℕ} (odd:Odd v)
    (adm:(4*u)%9=1) (shape:243*u=1+256*v) (coord:3*q=v+1)
    (low:¬32∣q) (below:TriplingAgreementBelowWith (rank base) P (4*u)) :
    P (4*u)↔P (9*(4*u)-1) := by
  let k:=u/4608
  have ov:=Nat.odd_iff.mp odd
  have uk:u=1339+4608*k := by dsimp only [k];clear * -ov shape adm;omega
  have qk:q=424+1458*k := by clear * -uk shape coord;omega
  have vk:v=1271+4374*k := by clear * -uk shape;omega
  have floor:4*u≤rank base (4*u):=(extendedTriplingWeight_ge _).trans ((hb.1 _).trans (bounds hb _).1)
  obtain ⟨a,s,j,p,t,ok⟩:=TriplingDescentWords.covers_tree shortBook 0 1 k shortChecked
  simp only [zero_add,one_mul] at t
  have qq:q=424+1458*(a+s*j):=qk.trans (by rw [t])
  simp only [shortTest,Bool.or_eq_true,decide_eq_true_eq] at ok
  rcases ok with ((hm|hl|hm|hh)|iv)|hit
  · have hh:=getPhase hm qq
    exact False.elim (low (Nat.dvd_of_mod_eq_zero hh))
  · have rem:=getPhase hl qq
    apply agreement_of_phase hp hb odd adm shape coord (by clear * -rem;omega)
      (h:=2) (w:=q/4) (by clear * -rem;omega) (Nat.odd_iff.mpr (by clear * -rem;omega))
      (by norm_num;clear * -rem;omega) below
  · have rem:=getPhase hm qq
    apply agreement_of_phase hp hb odd adm shape coord (by clear * -rem;omega)
      (h:=3) (w:=q/8) (by clear * -rem;omega) (Nat.odd_iff.mpr (by clear * -rem;omega))
      (by norm_num;clear * -rem;omega) below
  · have rem:=getPhase hh qq
    apply agreement_of_phase hp hb odd adm shape coord (by clear * -rem;omega)
      (h:=4) (w:=q/16) (by clear * -rem;omega) (Nat.odd_iff.mpr (by clear * -rem;omega))
      (by norm_num;clear * -rem;omega) below
  · apply (original hp hb odd adm shape coord below).mpr
    have br:value (5356+18432*a,18432*s) j=4*u:=by dsimp only [value];rw [uk,t];ring
    have vr:value (1271+4374*a,4374*s) j=v:=by dsimp only [value];rw [vk,t];ring
    have out:=sound hp (prices hb) below (fun n pos fee=>initial_interval hp (prices hb) below pos fee)
      (.interval p []) _ _ (1,0) j (br ▸ floor) iv
    rw [vr] at out
    simpa only [value,zero_mul,Nat.add_zero] using out
  · apply (original hp hb odd adm shape coord below).mpr
    have br:value (5356+18432*a,18432*s) j=4*u:=by dsimp only [value];rw [uk,t];ring
    have vr:value (1271+4374*a,4374*s) j=v:=by dsimp only [value];rw [vk,t];ring
    have out:=sound hp (prices hb) below (fun n pos fee=>initial_interval hp (prices hb) below pos fee)
      (.join p []) _ _ (141+486*a,486*s) j (br ▸ floor) hit
    rw [vr] at out
    have hr:value (141+486*a,486*s) j=((v+1)/3-1)/3:=by
      dsimp only [value];rw [show 141+486*a+(486*s)*j=141+486*k by rw [t];ring];clear * -vk;omega
    rw [hr] at out
    exact out.trans (TriplingClockEightFundedBase.sites (d:=2) (D:=5) hp hb odd adm
      (by decide) (by decide) shape below).1

/-- Every physical cofactor below native height 95 is settled at its original parent. -/
theorem agreement_before_95 {P:ℕ→Prop} {base:ℕ→ℕ} (hp:∀ n,P n↔P (shortcutStep n))
    (hb:TriplingRaisedWeightCompatible base) {u v q:ℕ} (odd:Odd v)
    (adm:(4*u)%9=1) (shape:243*u=1+256*v) (coord:3*q=v+1) (cap:¬2^95∣q)
    (below:TriplingAgreementBelowWith (rank base) P (4*u)) : P (4*u)↔P (9*(4*u)-1) := by
  by_cases hi:32∣q
  · exact agreement hp hb odd adm shape coord hi cap below
  · exact short hp hb odd adm shape coord hi below

/-- On the entire weak fifth-exponent row, only the displayed deep native
residue-one phase can still require the comparison at G. -/
theorem agreement_iff {P:ℕ→Prop} {base:ℕ→ℕ} (hp:∀ n,P n↔P (shortcutStep n))
    (hb:TriplingRaisedWeightCompatible base) {u v q:ℕ} (odd:Odd v)
    (adm:(4*u)%9=1) (shape:243*u=1+256*v) (coord:3*q=v+1)
    (below:TriplingAgreementBelowWith (rank base) P (4*u)) :
    let G:=(128*q-74)/9
    (P (4*u)↔P (9*(4*u)-1)) ↔
      (2^95∣q → ((128*q-56)/27)%4782969≠4782952 → ∀ h w, q=2^h*w →
        Odd w → (3^h*w)%4=1 → (P G↔P (9*G-1))) := by
  dsimp only
  by_cases hi:2^95∣q
  · have th:=TriplingClockEightDeepFifth.deep_iff hp hb odd adm shape coord
      ((by decide : 256∣2^95).trans hi) below
    exact ⟨fun done _=>th.mp done,fun solve=>th.mpr (solve hi)⟩
  · exact ⟨fun _ x=>False.elim (hi x),fun _=>agreement_before_95 hp hb odd adm shape coord hi below⟩

#print axioms agreement_before_95
#print axioms agreement_iff
#print axioms agreement_of_phase
#print axioms lower
end CollatzConjecture.TriplingClockEightSeventeenShelves
