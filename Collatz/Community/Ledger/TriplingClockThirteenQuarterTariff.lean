import Collatz.Community.Ledger.TriplingClockThirteenJointRank
import Collatz.Community.Ledger.TriplingIncomingQuarterDescent

/-! The quarter caller at the six-ray extension of the joint rank. The upper
and lower prices in `price` refer to the same function R. The final agreement
uses its own parent at R = rank W. The original compatible-W count is 70/80.
The modular calculation here works on the outer parent directly. -/
namespace CollatzConjecture.TriplingClockThirteenQuarterTariff
open TriplingIncomingQuarterDescent

private def seed : ℕ → ℕ
  | 1 => 4196775600497566
  | 2 => 2033350463586718
  | 3 => 10724166200563102
  | 4 => 23273442799603102
  | 5 => 58661224963186078
  | 6 => 136296275267354014
  | 7 => 242096170998578590
  | _ => 528802216933178782

private def fee : ℕ → ℕ
  | 1 | 2 => 1
  | 3 | 4 => 2
  | 5 => 3
  | 6 => 4
  | 7 => 6
  | _ => 8

private def dy (h : ℕ) := 2^(h+8) * 1099511627776
private def feeAt (b h : ℕ) := if b%(9*dy h)=seed h then fee h else 1

/-- Extra price on the six original-light outer rays at heights three through eight. -/
def tariff (b : ℕ) : ℕ :=
  max (feeAt b 3) (max (feeAt b 4) (max (feeAt b 5)
    (max (feeAt b 6) (max (feeAt b 7) (feeAt b 8)))))

def rank (W : ℕ → ℕ) (b : ℕ) :=
  max (max (TriplingClockThirteenJointRank.rank W b) (tariff b*b))
    (if b%4=2 ∧ b < extendedTriplingWeight b then 10*extendedTriplingWeight b else 0)

private def cert (h : ℕ) : Prop :=
  let a := 2^(h+8)
  let k := 3^(h+1)
  let m := dy h
  let s := seed h
  let f := fee h
  Nat.gcd m (81*k)=1 ∧ Nat.Coprime 9 m ∧ s%9=1 ∧ s < 9*m ∧
  (a*740948967419)%m = (k*(81*s+258))%m ∧
  10*81*k ≤ 32*a*f ∧ 10*(k*(81*s+258)+5*a) < (32*a*f)*s
private instance (h : ℕ) : Decidable (cert h) := by unfold cert; infer_instance
private theorem certs (h : ℕ) (lo : 1 ≤ h) (hi : h ≤ 8) : cert h := by
  let i : Fin 8 := ⟨h-1,by omega⟩
  have tab : ∀ j : Fin 8, cert (j.val+1) := by decide +kernel
  have eq : i.val+1=h := by dsimp [i];omega
  exact eq ▸ tab i

private theorem inner {U v : ℕ} (cl : 3^24*U=1+8192*v) (od : Odd v) :
    U%16384=11041 := by
  obtain ⟨j,hj⟩ := od
  have hm : 3^24*U ≡ 3^24*11041 [MOD 16384] := by
    change (3^24*U)%16384=8193
    rw [cl,hj,show 1+8192*(2*j+1)=8193+16384*j by ring,Nat.add_mul_mod_self_left]
  have g : Nat.gcd 16384 (3^24)=1 := by decide
  have e : U ≡ 11041 [MOD 16384] := by
    simpa only [g,Nat.div_one] using Nat.ModEq.cancel_left_div_gcd (by decide : 0 < 16384) hm
  exact Eq.trans e (by decide : 11041%16384=11041)

private theorem linear {h b c t : ℕ} (x : Contact h t b c) :
    (3^(h+1))*(81*b+258)+5*2^(h+8) = 32*2^(h+8)*c := by
  obtain ⟨_,_,_,a,k⟩ := x
  calc
    _ = 2^(h+8)*(3^(h+1)*t+5) := by rw [a]; ring
    _ = _ := by rw [←k]; ring

private theorem digit {h b c t U v : ℕ} (x : Contact h t b c)
    (dc : c=2^21*U) (cl : 3^24*U=1+8192*v) (od : Odd v) (hi : h ≤ 8) :
    b%(9*dy h)=seed h := by
  let a := 2^(h+8)
  let k := 3^(h+1)
  let m := dy h
  let s := seed h
  have pos : 0 < m := by dsimp [m,dy]; positivity
  obtain ⟨g,cp,s9,sz,ss,_,_⟩ := certs h x.1 hi
  change Nat.gcd m (81*k)=1 at g
  change Nat.Coprime 9 m at cp
  change (a*740948967419)%m=(k*(81*s+258))%m at ss
  have ur := inner cl od
  have ue : U=11041+16384*(U/16384) := by rw [←ur,Nat.mod_add_div]
  have eqn := linear x
  change k*(81*b+258)+5*a=32*a*c at eqn
  have ar : k*(81*b+258)=a*740948967419+m*(U/16384) := by
    rw [dc,ue] at eqn
    have exp : 32*a*(2^21*(11041+16384*(U/16384))) =
        (a*740948967419 + (a*1099511627776)*(U/16384))+5*a := by ring
    rw [exp] at eqn
    exact Nat.add_right_cancel eqn
  have z : k*(81*b+258) ≡ k*(81*s+258) [MOD m] := by
    change (k*(81*b+258))%m=(k*(81*s+258))%m
    rw [ar,Nat.add_mul_mod_self_left,ss]
  have can : (81*k)*b ≡ (81*k)*s [MOD m] := by
    apply Nat.ModEq.add_right_cancel' (258*k)
    convert z using 1 <;> ring
  have dm : b ≡ s [MOD m] := by
    simpa only [g,Nat.div_one] using Nat.ModEq.cancel_left_div_gcd pos can
  have tn : b ≡ s [MOD 9] := x.2.2.1.trans s9.symm
  have all := (Nat.modEq_and_modEq_iff_modEq_mul cp).mp ⟨tn,dm⟩
  exact Eq.trans all (Nat.mod_eq_of_lt sz)

private theorem coversFee {b h : ℕ} (lo : 1 ≤ h) (hi : h ≤ 8) (hit : b%(9*dy h)=seed h) :
    fee h ≤ tariff b := by
  have floor : 1 ≤ feeAt b 3 := by unfold feeAt;split <;> decide
  have one : 1 ≤ tariff b := floor.trans (le_max_left ..)
  have paid : fee h=feeAt b h := by simp [feeAt,hit]
  rcases (show h=1 ∨ h=2 ∨ h=3 ∨ h=4 ∨ h=5 ∨ h=6 ∨ h=7 ∨ h=8 by omega) with e|e|e|e|e|e|e|e
  · simpa only [e,fee] using one
  · simpa only [e,fee] using one
  all_goals rw [paid,e]; unfold tariff; omega

private theorem paid {h b c t U v : ℕ} (x : Contact h t b c)
    (dc : c=2^21*U) (cl : 3^24*U=1+8192*v) (od : Odd v) (lt : c < b) :
    10*c < tariff b*b := by
  have hi : h ≤ 8 := by
    by_contra! h9
    have := priceAbove (N:=1) x (show 9 ≤ h by omega) (by decide)
    omega
  have sm := digit x dc cl od hi
  have le : seed h ≤ b := by rw [←sm]; exact Nat.mod_le _ _
  obtain ⟨_,_,_,_,_,slope,base⟩ := certs h x.1 hi
  let a := 2^(h+8)
  let k := 3^(h+1)
  let f := fee h
  let s := seed h
  change 10*81*k ≤ 32*a*f at slope
  change 10*(k*(81*s+258)+5*a) < 32*a*f*s at base
  have lin := linear x
  change k*(81*b+258)+5*a=32*a*c at lin
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le le
  change b=s+j at hj
  have rate := Nat.mul_le_mul_right j slope
  have big : 32*a*(10*c) < 32*a*(f*b) := by
    calc
      32*a*(10*c) = 10*(k*(81*s+258)+5*a)+(10*81*k)*j := by rw [←Nat.mul_assoc,show 32*a*10*c=10*(32*a*c) by ring,←lin,hj];ring
      _ < _ := by rw [hj]; nlinarith only [rate,base]
  have pf := Nat.lt_of_mul_lt_mul_left big
  apply pf.trans_le
  apply Nat.mul_le_mul_right
  exact coversFee x.1 hi sm

private theorem feeSmall (n : ℕ) : tariff n ≤ 10 := by
  unfold tariff feeAt
  repeat' apply max_le
  all_goals split <;> decide

theorem price {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W)
    {h b c t U v : ℕ} (x : Contact h t b c) (dc : c=2^21*U)
    (cl : 3^24*U=1+8192*v) (od : Odd v) (fits : TriplingLowSecondaryQuarterFits b c) :
    rank W c < rank W b := by
  have base (n : ℕ) : W n ≤ rank W n :=
    (le_max_left ..).trans ((le_max_left ..).trans (le_max_left ..))
  have old : W c < W b := by
    rcases fits with p|⟨s,u,d,o⟩
    · exact (hw.2.1 c).trans_lt (p.trans_le (hw.1 b))
    · exact (hw.2.2 c u d o).trans_lt (s.trans_le (hw.1 b))
  have feeE : c < extendedTriplingWeight b := fits.elim
    (fun p => (Nat.le_mul_of_pos_left _ (by decide : 0 < 1048576)).trans_lt p) (fun p => p.1)
  have b4 : b%4=2 := by
    have power : 4 ∣ 2^(h+8) := Nat.pow_dvd_pow 2 (by omega : 2 ≤ h+8)
    have e := x.2.2.2.1
    have rem := Nat.mod_eq_zero_of_dvd (e ▸ dvd_mul_of_dvd_left power t : 4∣81*b+258)
    clear * -rem
    omega
  have priced : 10*c < rank W b := by
    by_cases heavy : b < extendedTriplingWeight b
    · exact (Nat.mul_lt_mul_of_pos_left feeE (by decide : 0 < 10)).trans_le
        (show 10*extendedTriplingWeight b ≤ rank W b by unfold rank;rw [ite_eq_left (show b%4=2 ∧ b < extendedTriplingWeight b from ⟨b4,heavy⟩)];exact le_max_right ..)
    · have p := paid x dc cl od (feeE.trans_le (Nat.le_of_not_gt heavy))
      exact p.trans_le ((le_max_right ..).trans (le_max_left ..))
  have c4 : c%4=0 := by rw [dc]; exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (by decide : 4∣2^21) U)
  have top : ¬(c%4=2 ∧ c < extendedTriplingWeight c) := fun hh => by rw [c4] at hh;omega
  have mul : TriplingClockThirteenJointRank.multiplier c ≤ 10 := by
    unfold TriplingClockThirteenJointRank.multiplier
    split_ifs <;> decide
  have cap : rank W c ≤ max (W c) (10*c) := by
    unfold rank TriplingClockThirteenJointRank.rank
    rw [ite_eq_right top]
    exact max_le (max_le (max_le (le_max_left ..)
      ((Nat.mul_le_mul_right c mul).trans (le_max_right ..)))
      ((Nat.mul_le_mul_right c (feeSmall c)).trans (le_max_right ..))) (Nat.zero_le _)
  exact cap.trans_lt (max_lt (old.trans_le (base b)) priced)

theorem agreement {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n)) {W : ℕ→ℕ}
    (hw : TriplingRaisedWeightCompatible W) {h b c t U v : ℕ} (x : Contact h t b c)
    (dc : c=2^21*U) (cl : 3^24*U=1+8192*v) (od : Odd v)
    (fits : TriplingLowSecondaryQuarterFits b c) (below : TriplingAgreementBelowWith (rank W) P b) :
    P b ↔ P (9*b-1) := by
  have eqn := x.2.2.2.2
  have m : 9∣3^(h+1) := Nat.pow_dvd_pow 3 (by have := x.1;omega : 2 ≤ h+1)
  have r := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left m t)
  have positive : 0 < c := by clear * -eqn; omega
  exact (sameComparison hp x).mpr (below c positive (by clear * -eqn r; omega) (price hw x dc cl od fits))


private structure Witness where
  t : ℕ
  b : ℕ
  c : ℕ
  u : ℕ
  v : ℕ
private def sample : ℕ → Witness
  | 1 => ⟨663943014922467,4196775600497566,186733972946944,89041697,3069824854881793⟩
  | 2 => ⟨160841198779809,2033350463586718,135709761470464,64711457,2231009131533223⟩
  | 3 => ⟨424149151487115,10724166200563102,1073627539701760,511945505,17649967246176937⟩
  | 4 => ⟨460241422550745,23273442799603102,3494958302494720,1666525985,57455586117809077⟩
  | 5 => ⟨580024319094003,58661224963186078,13213679019360256,6300773153,217227104623256701⟩
  | 6 => ⟨673828021036113,136296275267354014,46051933812686848,21959273249,757073652975426379⟩
  | 7 => ⟨598443293789211,242096170998578590,122699576579719168,58507717409,2017127381394678259⟩
  | 8 => ⟨653579400201225,528802216933178782,402012604192522240,191694547745,6608911409369540257⟩
  | _ => ⟨0,0,0,0,0⟩

private def genuine (h : ℕ) : Prop :=
  let z := sample h
  1 ≤ h ∧ z.t%2=1 ∧ z.b%9=1 ∧ 81*z.b+258=2^(h+8)*z.t ∧ 32*z.c=3^(h+1)*z.t+5 ∧
  z.c=2^21*z.u ∧ 3^24*z.u=1+8192*z.v ∧ z.v%2=1 ∧ extendedTriplingWeight z.b=z.b ∧
  z.c < z.b ∧ extendedTriplingWeight z.c=z.c ∧ z.c%4=0 ∧ z.c%262144≠194543 ∧
  (fee h-1)*z.b ≤ 10*z.c
private instance (h : ℕ) : Decidable (genuine h) := by unfold genuine;infer_instance

/-- Exact minimum integer uniform price at a fixed light-outer height. Necessity
already holds on physical quarter contacts admitted by the original price clause. -/
theorem minimumPrice {h F : ℕ} (lo : 1 ≤ h) (hi : h ≤ 8)
    (covers : ∀ {b c t U v : ℕ}, Contact h t b c → c=2^21*U → 3^24*U=1+8192*v →
      Odd v → extendedTriplingWeight b=b → TriplingLowSecondaryQuarterFits b c → 10*c < F*b) :
    fee h ≤ F := by
  let i : Fin 8 := ⟨h-1,by omega⟩
  have table : ∀ j : Fin 8, genuine (j.val+1) := by decide +kernel
  have eq : i.val+1=h := by dsimp [i];omega
  have g : genuine h := eq ▸ table i
  obtain ⟨hp,ot,adm,first,second,dc,cl,ov,light,lower,cLight,even,away,need⟩ := g
  have fit : TriplingLowSecondaryQuarterFits (sample h).b (sample h).c :=
    Or.inr ⟨by rw [light]; exact lower,cLight,Or.inl (by clear * -even;omega),away⟩
  have p := covers ⟨hp,Nat.odd_iff.mpr ot,adm,first,second⟩ dc cl (Nat.odd_iff.mpr ov) light fit
  by_contra! bad
  have z := Nat.mul_le_mul_right (sample h).b (show F ≤ fee h-1 by clear * -bad;omega)
  exact (not_lt_of_ge (z.trans need)) p

#print axioms minimumPrice

#print axioms price
#print axioms agreement
end CollatzConjecture.TriplingClockThirteenQuarterTariff
