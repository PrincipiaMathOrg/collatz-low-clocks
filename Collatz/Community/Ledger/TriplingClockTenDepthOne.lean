import Collatz.Community.Ledger.TriplingClockTenThirdPhaseSelector

namespace CollatzConjecture.TriplingClockTenDepthOne
open Function TriplingAffineRoute TriplingAffinePriceBank
open private decode from Collatz.Community.Ledger.TriplingDyadicRankHighClocks
open private labels from Collatz.Community.Ledger.TriplingCrossClockSignedFold

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

private structure Route where
  a : ℕ
  s : ℕ
  factor : ℕ
  word : String

private def route : Fin 15 → Route
  | 0 => ⟨1195,2916,39,""⟩
  | 1 => ⟨10763,26244,5,"IIDR"⟩
  | 2 => ⟨7173,17496,8,"OHHII"⟩
  | 3 => ⟨933,5832,25,"OHHII"⟩
  | 4 => ⟨2799,17496,8,"OODDDDDDIIIIRHHHHOH"⟩
  | 5 => ⟨23095,69984,4,"OOOHHIDDDDDDDIIIIRHHHHOH"⟩
  | 6 => ⟨58087,69984,4,"OOOHODDIIRHHOH"⟩
  | 7 => ⟨31843,139968,4,"OOHHHHI"⟩
  | 8 => ⟨101827,279936,4,"GHOHHOHODDIIIDDDDDIIIIRHHHHOHOOOHHIDII"⟩
  | 9 => ⟨241795,279936,4,"GHOHHOHHIDIDIDIRHI"⟩
  | 10 => ⟨66835,559872,4,"OOHHOOHODDIIIDGOHHIDIIDIDIRHOROOOHHIDII"⟩
  | 11 => ⟨346771,559872,4,"OOHHOOHHIDIDDIDIRHI"⟩
  | 12 => ⟨206803,279936,4,"GHOHHHHIDDIDIRHI"⟩
  | 13 => ⟨136819,139968,4,"GHOHHHODDIIDDDDDIIIIRHHHHOHOOOHHIDII"⟩
  | 14 => ⟨311,486,38,"I"⟩

def Certified (r : Rule) : Prop := ∀ i : Fin 15, let t := route i
  checkExit r t.a t.s t.factor 38 (decode t.word)=true

instance (r : Rule) : Decidable (Certified r) := by unfold Certified; infer_instance

theorem certified : Certified TriplingClockElevenPriceBank.rule := by decide +kernel

private theorem paid_walk {P : ℕ → Prop} {V : ℕ→ℕ} {r : Rule}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (price : Prices r V)
    {B : ℕ} (below : TriplingAgreementBelowWith V P B) (raw : B≤V B)
    (interval : ∀ n,0<n → 38*n<V B → (P n ↔ P 1))
    (a s fee k : ℕ) (w : String)
    (cert : checkExit r a s fee 38 (decode w)=true)
    (room : fee*(a+s*k)≤B) : P (a+s*k) ↔ P 1 := by
  obtain ⟨y,pos,size,path⟩ := exit_sound hp price cert k (room.trans raw) below
  exact path.trans (interval y pos (size.trans_le (room.trans raw)))

private theorem split {R : ℕ → Prop} {a s : ℕ} (left : ∀ k,R (a+(2*s)*k))
    (right : ∀ k,R (a+s+(2*s)*k)) : ∀ k,R (a+s*k) := by
  intro k
  rcases Nat.even_or_odd k with ⟨i,hi⟩|⟨i,hi⟩
  · simpa only [hi,Nat.mul_add,← Nat.add_mul,two_mul] using left i
  · rw [show a+s*k=a+s+2*s*i by rw [hi];ring]; exact right i

/-- At v=797+1944k, the two neighbors of 3x−1 are funded at the same parent,
with x=(3v+1)/2. The reflected comparison out of (8x−1)/9 supplies 9x−1. -/
private theorem center {P : ℕ → Prop} {V : ℕ→ℕ} {r : Rule}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (price : Prices r V) (bank : Certified r)
    {B : ℕ} (below : TriplingAgreementBelowWith V P B) (raw : B≤V B)
    (interval : ∀ n,0<n → 38*n<V B → (P n ↔ P 1))
    (k : ℕ) (room : 75*(797+1944*k)≤B) : (P (3*(797+1944*k)) ↔ P 1) ∧
      (P (9*(797+1944*k)) ↔ P 1) := by
  let x := 1196+2916*k
  have lo := paid_walk hp price below raw interval 1195 2916 39 k "" (bank 0) (by omega)
  have hi := paid_walk hp price below raw interval 10763 26244 5 k "IIDR" (bank 1) (by omega)
  have nine := paid_walk hp price below raw interval 7173 17496 8 k "OHHII" (bank 2) (by omega)
  have middle : P (3*x-1) ↔ P 1 := by
    rcases TriplingLowerFirstHeightOneSandwich.neighbors hp (z:=x) (by dsimp [x];omega) with e|e
    · rw [show x-1=1195+2916*k by dsimp [x];omega] at e
      exact e.symm.trans lo
    · rw [show 9*x-1=10763+26244*k by dsimp [x];omega] at e
      exact e.symm.trans hi
  have step : shortcutStep (3*(797+1944*k))=3*x-1 := by
    rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff];omega)]; dsimp [x]; omega
  exact ⟨(labels hp (show shortcutStep^[1] (3*(797+1944*k))=3*x-1 from step)).trans middle,
    by rwa [show 9*(797+1944*k)=7173+17496*k by omega]⟩

/-- The entire affine target family is funded at any parent with room for
75v. Every helper is purchased from the supplied induction hypothesis at B. -/
theorem receiver_with_prices {P : ℕ → Prop} {V : ℕ→ℕ} {r : Rule}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (price : Prices r V) (bank : Certified r)
    (k : ℕ) {B : ℕ} (room : 75*(311+486*k)≤B)
    (below : TriplingAgreementBelowWith V P B) (raw : B≤V B)
    (interval : ∀ n,0<n → 38*n<V B → (P n ↔ P 1))
    (selection : (P (18*(311+486*k)+1) ↔ P (9*(311+486*k))) ∨
      (P (18*(311+486*k)+1) ↔ P (3*(311+486*k)))) :
    P (18*(311+486*k)+1) ↔ P 1 := by
  let v := 311+486*k
  have vk : v=311+486*k := rfl
  change 75*v≤B at room
  have main : ∀ i, let n:=311+486*i
                   n=v → (P (18*n+1) ↔ P 1) := by
    let R (n : ℕ) := n=v → (P (18*n+1) ↔ P 1)
    change ∀ i,R (311+486*i)
    apply split (R:=R) (a:=311) (s:=486)
    · apply split (R:=R) (a:=311) (s:=972)
      · intro t
        change 311+1944*t=v → _
        intro eq
        change P (18*(311+1944*t)+1) ↔ P 1
        have alt := selection
        change (P (18*v+1) ↔ P (9*v)) ∨ (P (18*v+1) ↔ P (3*v)) at alt
        have left := paid_walk hp price below raw interval 933 5832 25 t "OHHII" (bank 3) (by clear * -eq room; omega)
        have right := paid_walk hp price below raw interval 2799 17496 8 t "OODDDDDDIIIIRHHHHOH" (bank 4) (by clear * -eq room; omega)
        rw [←eq] at alt
        rcases alt with e|e
        · apply e.trans
          rw [show 9*(311+1944*t)=2799+17496*t by ring]
          exact right
        · apply e.trans
          rw [show 3*(311+1944*t)=933+5832*t by ring]
          exact left
      · apply split (R:=R) (a:=1283) (s:=1944)
        · intro t
          change 1283+3888*t=v → _
          intro eq
          change P (18*(1283+3888*t)+1) ↔ P 1
          rw [show 18*(1283+3888*t)+1=23095+69984*t by ring]
          exact paid_walk hp price below raw interval 23095 69984 4 t "OOOHHIDDDDDDDIIIIRHHHHOH" (bank 5) (by clear * -eq room; omega)
        · intro t
          change 3227+3888*t=v → _
          intro eq
          change P (18*(3227+3888*t)+1) ↔ P 1
          rw [show 18*(3227+3888*t)+1=58087+69984*t by ring]
          exact paid_walk hp price below raw interval 58087 69984 4 t "OOOHODDIIRHHOH" (bank 6) (by clear * -eq room; omega)
    · apply split (R:=R) (a:=797) (s:=972)
      · intro t
        change 797+1944*t=v → _
        intro eq
        change P (18*(797+1944*t)+1) ↔ P 1
        have alt := selection
        change (P (18*v+1) ↔ P (9*v)) ∨ (P (18*v+1) ↔ P (3*v)) at alt
        obtain ⟨left,right⟩ := center hp price bank below raw interval t (by clear * -eq room; omega)
        rw [←eq] at alt
        rcases alt with e|e
        · apply e.trans
          exact right
        · apply e.trans
          exact left
      · apply split (R:=R) (a:=1769) (s:=1944)
        · apply split (R:=R) (a:=1769) (s:=3888)
          · intro t
            change 1769+7776*t=v → _
            intro eq
            change P (18*(1769+7776*t)+1) ↔ P 1
            rw [show 18*(1769+7776*t)+1=31843+139968*t by ring]
            exact paid_walk hp price below raw interval 31843 139968 4 t "OOHHHHI" (bank 7) (by clear * -eq room; omega)
          · apply split (R:=R) (a:=5657) (s:=7776)
            · intro t
              change 5657+15552*t=v → _
              intro eq
              change P (18*(5657+15552*t)+1) ↔ P 1
              rw [show 18*(5657+15552*t)+1=101827+279936*t by ring]
              exact paid_walk hp price below raw interval 101827 279936 4 t "GHOHHOHODDIIIDDDDDIIIIRHHHHOHOOOHHIDII" (bank 8) (by clear * -eq room; omega)
            · intro t
              change 13433+15552*t=v → _
              intro eq
              change P (18*(13433+15552*t)+1) ↔ P 1
              rw [show 18*(13433+15552*t)+1=241795+279936*t by ring]
              exact paid_walk hp price below raw interval 241795 279936 4 t "GHOHHOHHIDIDIDIRHI" (bank 9) (by clear * -eq room; omega)
        · apply split (R:=R) (a:=3713) (s:=3888)
          · apply split (R:=R) (a:=3713) (s:=7776)
            · apply split (R:=R) (a:=3713) (s:=15552)
              · intro t
                change 3713+31104*t=v → _
                intro eq
                change P (18*(3713+31104*t)+1) ↔ P 1
                rw [show 18*(3713+31104*t)+1=66835+559872*t by ring]
                exact paid_walk hp price below raw interval 66835 559872 4 t "OOHHOOHODDIIIDGOHHIDIIDIDIRHOROOOHHIDII" (bank 10) (by clear * -eq room; omega)
              · intro t
                change 19265+31104*t=v → _
                intro eq
                change P (18*(19265+31104*t)+1) ↔ P 1
                rw [show 18*(19265+31104*t)+1=346771+559872*t by ring]
                exact paid_walk hp price below raw interval 346771 559872 4 t "OOHHOOHHIDIDDIDIRHI" (bank 11) (by clear * -eq room; omega)
            · intro t
              change 11489+15552*t=v → _
              intro eq
              change P (18*(11489+15552*t)+1) ↔ P 1
              rw [show 18*(11489+15552*t)+1=206803+279936*t by ring]
              exact paid_walk hp price below raw interval 206803 279936 4 t "GHOHHHHIDDIDIRHI" (bank 12) (by clear * -eq room; omega)
          · intro t
            change 7601+7776*t=v → _
            intro eq
            change P (18*(7601+7776*t)+1) ↔ P 1
            rw [show 18*(7601+7776*t)+1=136819+139968*t by ring]
            exact paid_walk hp price below raw interval 136819 139968 4 t "GHOHHHODDIIDDDDDIIIIRHHHHOHOOOHHIDII" (bank 13) (by clear * -eq room; omega)
  exact main k vk.symm

theorem receiver {P : ℕ → Prop} {base : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    (k : ℕ) {B : ℕ} (room : 75*(311+486*k)≤B)
    (below : TriplingAgreementBelowWith (TriplingClockElevenPriceBank.rank base) P B) :
    P (18*(311+486*k)+1) ↔ P 1 := by
  have raw := (extendedTriplingWeight_ge B).trans ((hb.1 B).trans (TriplingClockElevenPriceBank.bounds hb B).1)
  have pr := TriplingClockElevenPriceBank.prices hb
  exact receiver_with_prices hp pr certified k room below raw
    (fun _ pos sz => TriplingClockElevenPriceBank.initial_interval hp pr below pos sz)
    (TriplingClockTenThirdPhaseSelector.alternative hp hb (u:=11795+18432*k)
      (by rw [Nat.odd_iff];omega) (by omega) (by omega) below)

/-- The entire depth-one, phase-three profile at clock ten. The strict
comparisons use the original parent 2u and the clock-eleven price rank. -/
theorem comparison {P : ℕ → Prop} {base : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {u v : ℕ} (odd : Odd v) (adm : (2*u)%9=1) (shape : 27*u=1+1024*v)
    (below : TriplingAgreementBelowWith (TriplingClockElevenPriceBank.rank base) P (2*u)) :
    P v ↔ P (18*v+1) := by
  have ov := Nat.odd_iff.mp odd
  let k := v/486
  have vk : v=311+486*k := by dsimp [k];omega
  have target := receiver hp hb k (B:=2*u) (by clear * -vk shape;omega) below
  have raw := (extendedTriplingWeight_ge (2*u)).trans ((hb.1 _).trans (TriplingClockElevenPriceBank.bounds hb _).1)
  have pr := TriplingClockElevenPriceBank.prices hb
  have lower := paid_walk hp pr below raw (fun _ pos sz => TriplingClockElevenPriceBank.initial_interval hp pr below pos sz) 311 486 38 k "I" (certified 14) (by clear * -vk shape; omega)
  rw [←vk] at lower target
  exact lower.trans target.symm

theorem agreement {P : ℕ → Prop} {base : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {u v : ℕ} (odd : Odd v) (adm : (2*u)%9=1) (shape : 27*u=1+1024*v)
    (below : TriplingAgreementBelowWith (TriplingClockElevenPriceBank.rank base) P (2*u)) :
    P (2*u) ↔ P (9*(2*u)-1) := by
  apply (TriplingClockTenTwoForms.clock_ten_iff (d:=1) (D:=3) hp hb odd adm (Or.inl rfl) shape below).mpr
  exact ⟨fun _ => comparison hp hb odd adm shape below,by omega⟩

#print axioms certified
#print axioms receiver_with_prices
#print axioms receiver
#print axioms comparison
#print axioms agreement
end CollatzConjecture.TriplingClockTenDepthOne
