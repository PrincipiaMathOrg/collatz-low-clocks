import Collatz.Community.Ledger.TriplingClockTenZeroRawReturn

namespace CollatzConjecture.TriplingClockTenHalfParent
open TriplingAffineRoute
open private avoid from Collatz.Community.Ledger.TriplingClockTenEvenProfiles
open private link from Collatz.Community.Ledger.TriplingLowerFirstShortCofactor
open private coordinate paid_v from Collatz.Community.Ledger.TriplingClockTenZeroRawReturn
private abbrev rank := TriplingClockElevenPriceBank.rank
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
private theorem even_price {base : ℕ → ℕ} (hb : TriplingRaisedWeightCompatible base)
    {n : ℕ} (even : n%2=0) (nz : n%64≠0) (bin : n%1099511627776≠1099511627768)
    (plus : n%4782969≠1) (minus : n%4782969≠4782952) : rank base n ≤ n := by
  have oddResidue (m r : ℕ) (hn : 2∣m) (hr : r%2=1) : n%m≠r := by
    apply avoid hn
    rw [even,hr]; decide
  have zeroResidue (m r : ℕ) (hn : 64∣m) (hr : r%64=0) : n%m≠r :=
    avoid hn (hr ▸ nz)
  have light : extendedTriplingWeight n = n := by
    simp only [extendedTriplingWeight,ite_eq_right (oddResidue 8192 2031 (by decide) (by decide)),
      ite_eq_right (oddResidue 16 1 (by decide) (by decide)),
      ite_eq_right plus,
      ite_eq_right minus,ite_eq_right (oddResidue 1099511627776 1099511627759 (by decide) (by decide)),
      ite_eq_right bin,ite_eq_right (oddResidue 1099511627776 1099511627775 (by decide) (by decide)),
      ite_eq_right (zeroResidue 1099511627776 0 (by decide) (by decide)),one_mul]
  have cheap := hb.2.2 _ light (Or.inl (oddResidue 4 1 (by decide) (by decide))) (oddResidue 262144 194543 (by decide) (by decide))
  have off : ¬TriplingAffinePriceBank.mask n := by
    simp only [TriplingAffinePriceBank.mask,not_or]
    exact ⟨zeroResidue 256 0 (by decide) (by decide),zeroResidue 512 128 (by decide) (by decide),oddResidue 4 1 (by decide) (by decide)⟩
  have sparse : ¬(n%TriplingAffinePriceBank.sparseMod=TriplingAffinePriceBank.sparseResidue ∨ n%512=384) := by
    simp only [not_or]; exact ⟨oddResidue _ _ (by decide) (by decide),zeroResidue 512 384 (by decide) (by decide)⟩
  simpa only [rank,TriplingClockElevenPriceBank.rank,TriplingClockTwelvePriceBank.rank,
    TriplingClockTwelvePriceBank.raiseRank,TriplingAffinePriceBank.rank,
    ite_eq_right (oddResidue 36864 4627 (by decide) (by decide)),ite_eq_right (oddResidue 73728 59923 (by decide) (by decide)),
    ite_eq_right (zeroResidue 512 192 (by decide) (by decide)),ite_eq_right off, ite_eq_right sparse] using cheap

/-- The original comparison, or a funded ninefold cofactor, from the two even gates. -/
theorem nine_with_local_prices {P : ℕ → Prop} {base V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {B v q : ℕ} (odd : Odd v) (adm : B%9=1) (shape : 27*B=1+1024*v)
    (qv : 3*q=v+1) (low : q%32≠0) (bin : (2*q)%1099511627776≠1099511627768)
    (pole : (B+35)%4782969≠0)
    (floor : extendedTriplingWeight B ≤ V B)
    (evenPrice : ∀ n, n%2=0 → rank base n ≤ n → V n ≤ 2*n ∧ (n%8≠4 → V n ≤ n))
    (interval : ∀ n : ℕ, 0<n → 38*n<V B → (P n ↔ P 1))
    (rawReturn : ∀ c : ℕ, 3*c=4*v+1 → c%177147=1 → (P B ↔ P (9*B-1)))
    (below : TriplingAgreementBelowWith V P B) :
    (P (9*v) ↔ P 1) ∨ (P B ↔ P (9*B-1)) := by
  obtain ⟨k,vk,bk⟩ := coordinate odd adm shape
  let m:=6922+9216*k
  let c:=487+648*k
  have qk : q=122+162*k := by clear * -qv vk; omega
  have ck : 3*c=4*v+1 := by dsimp [c];clear * -vk;omega
  have mk : 2*m=B+1 := by dsimp [m];clear * -bk;omega
  have cap := (extendedTriplingWeight_ge B).trans floor
  by_cases rc : c%177147=1
  · exact Or.inr (rawReturn c ck rc)
  by_cases central : m%4782969=1
  · have bc : B%4782969=1 := by clear * -central mk;omega
    have raw : extendedTriplingWeight B=1048576*B := by simp [extendedTriplingWeight,bc]
    have money : 1048576*B≤V B := raw ▸ floor
    have spend (n : ℕ) (pos : 0<n) (lt : 38*n<1048576*B) :=
      interval n pos (lt.trans_le money)
    exact Or.inr ((spend B (by clear * -bk;omega) (by clear * -bk;omega)).trans
      (spend (9*B-1) (by clear * -bk;omega) (by clear * -bk;omega)).symm)
  left
  have pr1 : rank base (2*q)≤2*q := by
    apply even_price hb (by omega) (by clear * -low;omega) bin
    · intro eq;apply rc;dsimp [c];clear * -eq qk;omega
    · clear * -qk;omega
  have pr2 : rank base m ≤ m := by
    apply even_price hb (by dsimp [m];omega) (by dsimp [m];omega) (by dsimp [m];omega) central
    clear * -mk pole;omega
  have e1 := below (2*q) (by clear * -qk;omega) (by clear * -qk;omega)
    (((evenPrice _ (by omega) pr1).1).trans_lt ((show 2*(2*q)<B by clear * -qk bk;omega).trans_le cap))
  have e2 := below m (by dsimp [m];omega) (by dsimp [m];omega)
    (((evenPrice _ (by dsimp [m];omega) pr2).2 (by dsimp [m];omega)).trans_lt ((show m<B by dsimp [m];clear * -bk;omega).trans_le cap))
  have pv : P v ↔ P 1 := by
    have source := link hp (243,324) (365,486) 1 0 (by decide) k
    dsimp only [value] at source
    rw [vk]
    exact source.symm.trans (interval _ (by omega) ((show 38*(243+324*k)<B by clear * -bk;omega).trans_le cap))
  have pq := interval q
    (show 0<q by clear * -qk;omega) ((show 38*q<B by clear * -qk bk;omega).trans_le cap)
  have i1 := link hp (2195,2916) (3293,4374) 1 0 (by decide) k
  have i2 := link hp (487,648) (1097,1458) 2 0 (by decide) k
  have i3 := link hp (6922,9216) (487,648) 7 0 (by decide) k
  have i4 := link hp (62297,82944) (3285,4374) 10 1 (by decide) k
  have hq := link hp (244,324) (122,162) 1 0 (by decide) k
  dsimp only [value] at i1 i2 i3 i4 hq
  rw [show 2*q=244+324*k by omega,show 9*(244+324*k)-1=2195+2916*k by omega] at e1
  rw [qk] at pq
  have p27 := (i1.symm.trans (e1.symm.trans hq)).trans pq
  have p9 : P (1097+1458*k) ↔ P 1 := by
    rcases TriplingLowerFirstHeightOneSandwich.neighbors hp (z:=3*q) (by omega) with h|h
    · rw [show 3*q-1=v by omega,show 3*(3*q)-1=1097+1458*k by omega] at h
      exact h.symm.trans pv
    · rw [show 9*(3*q)-1=3293+4374*k by omega,show 3*(3*q)-1=1097+1458*k by omega] at h
      exact h.symm.trans p27
  change P (6922+9216*k) ↔ P (9*(6922+9216*k)-1) at e2
  rw [show 9*(6922+9216*k)-1=62297+82944*k by omega] at e2
  rw [show 9*v=3285+4374*k by omega]
  exact i4.symm.trans (e2.symm.trans (i3.trans (i2.trans p9)))



theorem nine_with_prices {P : ℕ → Prop} {base V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {B v q : ℕ} (odd : Odd v) (adm : B%9=1) (shape : 27*B=1+1024*v)
    (qv : 3*q=v+1) (low : q%32≠0) (bin : (2*q)%1099511627776≠1099511627768)
    (pole : (B+35)%4782969≠0)
    (floor : extendedTriplingWeight B ≤ V B)
    (evenPrice : ∀ n, n%2=0 → V n ≤ rank base n)
    (interval : ∀ n : ℕ, 0<n → 38*n<V B → (P n ↔ P 1))
    (rawReturn : ∀ c : ℕ, 3*c=4*v+1 → c%177147=1 → (P B ↔ P (9*B-1)))
    (below : TriplingAgreementBelowWith V P B) :
    (P (9*v) ↔ P 1) ∨ (P B ↔ P (9*B-1)) :=
  nine_with_local_prices hp hb odd adm shape qv low bin pole floor (fun n ev cheap => let h := (evenPrice n ev).trans cheap; ⟨by omega,fun _ => h⟩) interval rawReturn below

/-- The half-parent receiver at the clock-eleven price bank. -/
theorem nine_or_parent {P : ℕ → Prop} {base : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {B v q : ℕ} (odd : Odd v) (adm : B%9=1) (shape : 27*B=1+1024*v)
    (qv : 3*q=v+1) (low : q%32≠0) (bin : (2*q)%1099511627776≠1099511627768)
    (pole : (B+35)%4782969≠0)
    (below : TriplingAgreementBelowWith (rank base) P B) :
    (P (9*v) ↔ P 1) ∨ (P B ↔ P (9*B-1)) := by
  exact nine_with_prices hp hb odd adm shape qv low bin pole
    ((hb.1 B).trans (TriplingClockElevenPriceBank.bounds hb B).1)
    (fun _ _ => Nat.le_refl _)
    (fun _ pos fee => TriplingClockElevenPriceBank.initial_interval hp (TriplingClockElevenPriceBank.prices hb) below pos fee)
    (fun _ ck ch => TriplingClockTenZeroRawReturn.charged hp hb odd shape ck ch below) below

/-- The high binary sector with explicit original-rank inputs. The only odd
gate beyond the raw-return callback is the indicated positive selector. -/
theorem high_with_local_prices {P : ℕ → Prop} {base V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {B v : ℕ} (odd : Odd v) (adm : B%9=1) (shape : 27*B=1+1024*v)
    (high : 8∣v+1) (pole : (B+35)%4782969≠0)
    (floor : extendedTriplingWeight B ≤ V B)
    (evenPrice : ∀ n, n%2=0 → rank base n ≤ n → V n ≤ 2*n ∧ (n%8≠4 → V n ≤ n))
    (interval : ∀ n : ℕ, 0<n → 38*n<V B → (P n ↔ P 1))
    (rawReturn : ∀ c : ℕ, 3*c=4*v+1 → c%177147=1 → (P B ↔ P (9*B-1)))
    (edge32 : P (32*v+3) ↔ P (9*(32*v+3)-1))
    (below : TriplingAgreementBelowWith V P B) : P B ↔ P (9*B-1) := by
  obtain ⟨k,vk,bk⟩ := coordinate odd adm shape
  have cap := (extendedTriplingWeight_ge B).trans floor
  have v8 := Nat.mod_eq_zero_of_dvd high
  let j:=v/24
  have vj : v=23+24*j := by dsimp [j];clear * -v8 vk;omega
  have p3 : P (3*v) ↔ P 1 := by
    have l := link hp (69,72) (7,8) 3 3 (by decide) j
    dsimp only [value] at l
    rw [show 3*v=69+72*j by clear * -vj;omega]
    exact l.trans (interval _ (by omega) ((show 38*(7+8*j)<B by clear * -vj shape;omega).trans_le cap))
  have paid81 : P (81*v+8) ↔ P 1 := by
    have hi := link hp (105146,139968) (29573,39366) 5 0 (by decide) k
    have lo := link hp (11683,15552) (1095,1458) 6 1 (by decide) k
    dsimp only [value] at hi lo
    rw [show 32*v+3=11683+15552*k by omega,show 9*(11683+15552*k)-1=105146+139968*k by omega] at edge32
    rw [show 3*v=1095+1458*k by omega] at p3
    rw [show 81*v+8=29573+39366*k by omega]
    exact hi.symm.trans (edge32.symm.trans (lo.trans p3))
  have finish (p : P (27*v+2) ↔ P 1) : P B ↔ P (9*B-1) := by
    have lo := link hp (13843,18432) (9857,13122) 10 0 (by decide) k
    have up := link hp (124586,165888) (243,324) 10 1 (by decide) k
    dsimp only [value] at lo up
    rw [show 27*v+2=9857+13122*k by omega] at p
    rw [bk,show 9*(13843+18432*k)-1=124586+165888*k by omega]
    exact lo.trans (p.trans ((interval _ (by omega) ((show 38*(243+324*k)<B by clear * -bk;omega).trans_le cap)).symm.trans up.symm))
  by_cases long : 32∣v+1
  · let j' := v/96
    have vc : v=95+96*j' := by dsimp [j'];have t:=Nat.mod_eq_zero_of_dvd long;clear * -t vk;omega
    have merge := link hp (2567,2592) (7703,7776) 5 5 (by decide) j'
    dsimp only [value] at merge
    apply finish
    rw [show 27*v+2=2567+2592*j' by rw [vc];omega]
    rw [show 81*v+8=7703+7776*j' by rw [vc];omega] at paid81
    exact merge.trans paid81
  let q:=122+162*k
  have qv : 3*q=v+1 := by dsimp [q];clear * -vk;omega
  have short : (v+1)%32≠0 := fun h=>long (Nat.dvd_of_mod_eq_zero h)
  rcases nine_with_local_prices hp hb odd adm shape qv (by clear * -short qv;omega)
      (by clear * -v8 qv;omega) pole floor evenPrice interval rawReturn below with p9 | done
  · apply finish
    clear * -hp v p9 paid81
    rcases TriplingLowerFirstHeightOneSandwich.neighbors hp (z:=9*v+1) (by omega) with h|h
    · rw [show 9*v+1-1=9*v by omega,show 3*(9*v+1)-1=27*v+2 by omega] at h
      exact h.symm.trans p9
    · rw [show 9*(9*v+1)-1=81*v+8 by omega,show 3*(9*v+1)-1=27*v+2 by omega] at h
      exact h.symm.trans paid81
  · exact done


theorem high_with_prices {P : ℕ → Prop} {base V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {B v : ℕ} (odd : Odd v) (adm : B%9=1) (shape : 27*B=1+1024*v)
    (high : 8∣v+1) (pole : (B+35)%4782969≠0)
    (floor : extendedTriplingWeight B ≤ V B)
    (evenPrice : ∀ n, n%2=0 → V n ≤ rank base n)
    (interval : ∀ n : ℕ, 0<n → 38*n<V B → (P n ↔ P 1))
    (rawReturn : ∀ c : ℕ, 3*c=4*v+1 → c%177147=1 → (P B ↔ P (9*B-1)))
    (edge32 : P (32*v+3) ↔ P (9*(32*v+3)-1))
    (below : TriplingAgreementBelowWith V P B) : P B ↔ P (9*B-1) :=
  high_with_local_prices hp hb odd adm shape high pole floor (fun n ev cheap => let h := (evenPrice n ev).trans cheap; ⟨by omega,fun _ => h⟩) interval rawReturn edge32 below

/-- All cofactors with at least three initial binary digits equal to one
use the original parent except on the single minus-seventeen half-parent class. -/
theorem high {P : ℕ → Prop} {base : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {B v : ℕ} (odd : Odd v) (adm : B%9=1) (shape : 27*B=1+1024*v)
    (high : 8∣v+1) (pole : (B+35)%4782969≠0)
    (below : TriplingAgreementBelowWith (rank base) P B) : P B ↔ P (9*B-1) := by
  by_cases long : 32∣v+1
  · simpa using TriplingClockTenThirdPhaseSelector.long_tail hp hb (d:=0) odd
      (by simpa using adm) (by decide) shape long (by simpa using below)
  obtain ⟨k,vk,bk⟩ := coordinate odd adm shape
  let q:=122+162*k
  have qv : 3*q=v+1 := by dsimp [q];clear * -vk;omega
  have v8 := Nat.mod_eq_zero_of_dvd high
  have short : (v+1)%32≠0 := fun h => long (Nat.dvd_of_mod_eq_zero h)
  rcases nine_or_parent hp hb odd adm shape qv (by clear * -short qv;omega)
      (by clear * -v8 qv;omega) pole below with p9 | done
  · let j:=v/24
    have vj : v=23+24*j := by dsimp [j];clear * -v8 vk;omega
    have l := link hp (69,72) (7,8) 3 3 (by decide) j
    dsimp only [value] at l
    have cap := (extendedTriplingWeight_ge B).trans ((hb.1 B).trans (TriplingClockElevenPriceBank.bounds hb B).1)
    have p3 : P (3*v) ↔ P 1 := by
      rw [show 3*v=69+72*j by clear * -vj;omega]
      exact l.trans (TriplingClockElevenPriceBank.initial_interval hp (TriplingClockElevenPriceBank.prices hb) below
        (show 0<7+8*j by omega) ((show 38*(7+8*j)<B by clear * -vj shape;omega).trans_le cap))
    have target : P (18*v+1) ↔ P 1 := by
      rcases TriplingClockTenThirdPhaseSelector.alternative hp hb odd shape (Nat.le_refl B) below with h|h
      · exact h.trans p9
      · exact h.trans p3
    have row := TriplingClockTenTwoForms.clock_ten_iff hp hb (d:=0) (D:=3) odd
      (by simpa using adm) (Or.inr rfl) shape (by simpa using below)
    simpa using row.mpr ⟨fun _ => (paid_v hp hb odd shape below).trans target.symm,by omega⟩
  · exact done

#print axioms nine_with_local_prices
#print axioms high_with_local_prices
#print axioms nine_with_prices
#print axioms nine_or_parent
#print axioms high_with_prices
#print axioms high
end CollatzConjecture.TriplingClockTenHalfParent
