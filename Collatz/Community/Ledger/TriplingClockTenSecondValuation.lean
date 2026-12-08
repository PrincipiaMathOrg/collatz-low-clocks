import Collatz.Community.Ledger.TriplingClockTenHalfParent

namespace CollatzConjecture.TriplingClockTenSecondValuation
open Function TriplingAffineRoute TriplingAffinePriceBank
open private walk walk_label from Collatz.Ledger.TriplingIntervalRoute
open private link from Collatz.Community.Ledger.TriplingLowerFirstShortCofactor
open private fold_three from Collatz.Community.Ledger.TriplingClockTenTwoForms
open private decode from Collatz.Community.Ledger.TriplingDyadicRankHighClocks
open private labels from Collatz.Community.Ledger.TriplingCrossClockSignedFold
open private coordinate paid_v from Collatz.Community.Ledger.TriplingClockTenZeroRawReturn
open private edge from Collatz.Community.Ledger.TriplingClockTenThirdPhaseSelector
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

private structure Tile where
  v : Form
  parent : Form
  far : Bool
  word : String
private def tile : Fin 15 → Tile
  | 0 => ⟨(2795,31104),(106003,1179648),false,"OHOHOHH"⟩
  | 1 => ⟨(18347,62208),(695827,2359296),false,"OHOHOHOH"⟩
  | 2 => ⟨(49451,248832),(1875475,9437184),false,"OHOHOHOOHODDIRDIDIDIIDDDDDDDDID"⟩
  | 3 => ⟨(173867,248832),(6594067,9437184),true,"OOHHHHORDIDDDII"⟩
  | 4 => ⟨(111659,124416),(4234771,4718592),true,"OOHHHHORDIDDDII"⟩
  | 5 => ⟨(10571,497664),(400915,18874368),false,"OHOHOOOOHODDIIIRDIDIIDDDDDDDDID"⟩
  | 6 => ⟨(259403,995328),(9838099,37748736),false,"OHODDIIDIDGOHOHOHHHOHHHOOHHIDDDIDDDDDIDIDIIDIRHODDDDID"⟩
  | 7 => ⟨(757067,995328),(28712467,37748736),false,"OHOHOOOOHODDIIIRDIDIIDDDDDDDDID"⟩
  | 8 => ⟨(134987,248832),(5119507,9437184),true,"RHHOHOOOOHHIDIIDDDDII"⟩
  | 9 => ⟨(72779,124416),(2760211,4718592),false,"OHODDIIDIDGOHOHOHHHOHHHHIIIDRDDDII"⟩
  | 10 => ⟨(41675,124416),(1580563,4718592),true,"RHHOHOOOHHIDIDDDDII"⟩
  | 11 => ⟨(103883,124416),(3939859,4718592),false,"OHOHOOOHODDIIRDIDIIDDDDDDDDID"⟩
  | 12 => ⟨(26123,62208),(990739,2359296),true,"RHHOHOOHHIDDDDDII"⟩
  | 13 => ⟨(57227,62208),(2170387,2359296),false,"OHOHOOHODDIRDIDIIDDDDDDDDID"⟩
  | 14 => ⟨(6683,7776),(253459,294912),false,"OHODDIIDIDGOHOHOHHHHIDDII"⟩

private def start (t : Tile) : Form :=
  if t.far then (81*t.v.1+8,81*t.v.2) else (3*t.v.1,3*t.v.2)
private def allow (r : Rule) (b g : Form) : Bool :=
  r.permit g && decide (r.fee g*g.1<b.1 ∧ r.fee g*g.2≤b.2)
private def valid (r : Rule) (t : Tile) : Bool :=
  let b := t.parent
  let v := t.v
  decide (27*b.1=1+1024*v.1 ∧ 27*b.2=1024*v.2) &&
    match walk (allow r b) (start t) (decode t.word) with
    | none => false
    | some y => decide ((y.1=9*v.1 ∧ y.2=9*v.2) ∨
        (y.1+1=9*b.1 ∧ y.2=9*b.2) ∨ (0<y.1 ∧ 38*y.1<b.1 ∧ 38*y.2≤b.2))

def Certified (r : Rule) : Prop := ∀ i : Fin 15,valid r (tile i)=true
instance (r : Rule) : Decidable (Certified r) := inferInstanceAs (Decidable (∀ i : Fin 15,valid r (tile i)=true))

theorem certified : Certified TriplingClockElevenPriceBank.rule := by decide +kernel

private theorem split {R : ℕ → Prop} {a s : ℕ} (left : ∀ k,R (a+(2*s)*k))
    (right : ∀ k,R (a+s+(2*s)*k)) : ∀ k,R (a+s*k) := by
  intro k
  rcases Nat.even_or_odd k with ⟨i,hi⟩|⟨i,hi⟩
  · simpa only [hi,Nat.mul_add,←Nat.add_mul,two_mul] using left i
  · rw [show a+s*k=a+s+2*s*i by rw [hi];ring];exact right i

private theorem covered : ∀ k,∃ i : Fin 15,∃ t,2795+3888*k=value (tile i).v t := by
  let R (v : ℕ) := ∃ i : Fin 15,∃ t,v=value (tile i).v t
  change ∀ k,R (2795+3888*k)
  apply split (R:=R) (a:=2795) (s:=3888)
  · apply split (R:=R) (a:=2795) (s:=7776)
    · apply split (R:=R) (a:=2795) (s:=15552)
      · exact fun t => ⟨0,t,rfl⟩
      · apply split (R:=R) (a:=18347) (s:=31104)
        · exact fun t => ⟨1,t,rfl⟩
        · apply split (R:=R) (a:=49451) (s:=62208)
          · apply split (R:=R) (a:=49451) (s:=124416)
            · exact fun t => ⟨2,t,rfl⟩
            · exact fun t => ⟨3,t,rfl⟩
          · exact fun t => ⟨4,t,rfl⟩
    · apply split (R:=R) (a:=10571) (s:=15552)
      · apply split (R:=R) (a:=10571) (s:=31104)
        · apply split (R:=R) (a:=10571) (s:=62208)
          · apply split (R:=R) (a:=10571) (s:=124416)
            · apply split (R:=R) (a:=10571) (s:=248832)
              · exact fun t => ⟨5,t,rfl⟩
              · apply split (R:=R) (a:=259403) (s:=497664)
                · exact fun t => ⟨6,t,rfl⟩
                · exact fun t => ⟨7,t,rfl⟩
            · exact fun t => ⟨8,t,rfl⟩
          · exact fun t => ⟨9,t,rfl⟩
        · apply split (R:=R) (a:=41675) (s:=62208)
          · exact fun t => ⟨10,t,rfl⟩
          · exact fun t => ⟨11,t,rfl⟩
      · apply split (R:=R) (a:=26123) (s:=31104)
        · exact fun t => ⟨12,t,rfl⟩
        · exact fun t => ⟨13,t,rfl⟩
  · exact fun t => ⟨14,t,rfl⟩

/-- At v=2795+3888k the funded ninth multiple supplies the third multiple
using the reflected companion and the original parent budget. -/
theorem three_of_nine {P : ℕ→Prop} {V : ℕ→ℕ} {r : Rule}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (price : Prices r V) (cert : Certified r)
    {B v : ℕ} (k : ℕ) (vk : v=2795+3888*k) (shape : 27*B=1+1024*v)
    (raw : B≤V B) (below : TriplingAgreementBelowWith V P B)
    (interval : ∀ n,0<n → 38*n<V B → (P n ↔ P 1))
    (far : P (81*v+8) ↔ P (3*v)) (nine : P (9*v) ↔ P 1)
    (upper : P (9*B-1) ↔ P 1) : P (3*v) ↔ P 1 := by
  obtain ⟨i,n,eq⟩ := covered k
  let t := tile i
  have eqv : v=value t.v n := vk.trans eq
  have good := cert i
  change valid r t=true at good
  obtain ⟨phy,accepted⟩ := Bool.and_eq_true_iff.mp good
  obtain ⟨p0,ps⟩ := of_decide_eq_true phy
  have eqb : B=value t.parent n := by
    dsimp only [value] at eqv ⊢
    have scaled := congrArg (· * n) ps
    simp only [Nat.mul_assoc] at scaled
    omega
  have size {x : Form} {f : ℕ} (left : f*x.1<t.parent.1) (right : f*x.2≤t.parent.2) :
      f*value x n<V B := by
    apply Nat.lt_of_lt_of_le _ raw
    rw [eqb]
    simpa only [value,Nat.mul_add,Nat.mul_assoc] using Nat.add_lt_add_of_lt_of_le left (Nat.mul_le_mul_right n right)
  have gate (x : Form) (pos : 0<value x n) (adm : value x n%9=1)
      (h : allow r t.parent x=true) : P (value x n) ↔ P (9*value x n-1) := by
    obtain ⟨ok,sz⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨lo,hi⟩ := of_decide_eq_true sz
    exact below _ pos adm ((price x n ok).trans_lt (size lo hi))
  cases path : walk (allow r t.parent) (start t) (decode t.word) with
  | none => simp only [path] at accepted; contradiction
  | some y =>
    simp only [path] at accepted
    have result := walk_label hp gate (decode t.word) (start t) y path
    have left : P (3*v) ↔ P (value (start t) n) := by
      cases f : t.far
      · simp only [start,f,Bool.false_eq_true,ite_false,value]
        rw [eqv]; simp only [value,Nat.mul_add,Nat.mul_assoc]
      · apply far.symm.trans
        simp only [start,f,ite_true,value]
        rw [eqv];simp only [value,Nat.mul_add,Nat.mul_assoc,Nat.add_right_comm]
    apply (left.trans result).trans
    rcases of_decide_eq_true accepted with ⟨ya,ys⟩|⟨ya,ys⟩|⟨pos,lo,hi⟩
    · have hit : value y n=9*v := by
        rw [eqv];simp only [value,ya,ys,Nat.mul_add,Nat.mul_assoc]
      rwa [hit]
    · have hit : value y n=9*B-1 := by rw [eqb];dsimp only [value];rw [ys,Nat.mul_add,Nat.mul_assoc];omega
      rwa [hit]
    · exact interval _ (by dsimp only [value];omega) (size lo hi)


/-- Thirteen steps of the target meet nineteen steps of a site below B/38
throughout the binary neighborhood where the negative-eight charge can apply. -/
theorem binary_return {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {v B Y : ℕ} (vy : v+13=27*Y) (shape : 27*B=1+1024*v)
    (ternary : Y%9=5) (deep : 4096∣Y)
    (interval : ∀ n,0<n → 38*n<B → (P n ↔ P 1)) : P (18*v+1) ↔ P 1 := by
  obtain ⟨s,fac⟩ := deep
  have sm : s%9=5 := by
    rw [fac,Nat.mul_mod] at ternary
    simpa only [show (4096:ℕ)%9=1 by decide,one_mul,Nat.mod_mod] using ternary
  let k := s/9
  have sk : s=5+9*k := by dsimp only [k];rw [←sm,Nat.mod_add_div]
  have meeting := link hp (9953047,17915904) (291263,524288) 13 19 (by decide +kernel) k
  dsimp only [value] at meeting
  rw [show 18*v+1=9953047+17915904*k by clear * -vy fac sk; omega]
  exact meeting.trans (interval _ (by omega) (by clear * -shape vy fac sk;omega))

theorem agreement_of_reducers {P : ℕ→Prop} {V : ℕ→ℕ} {r : Rule}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (price : Prices r V) (cert : Certified r)
    {B v : ℕ} (odd : Odd v) (adm : B%9=1) (shape : 27*B=1+1024*v) (height : v%8=3)
    (raw : B≤V B) (below : TriplingAgreementBelowWith V P B)
    (interval : ∀ n,0<n → 38*n<V B → (P n ↔ P 1))
    (funded : P v ↔ P 1) (far : P (81*v+8) ↔ P (3*v))
    (alt : (P (18*v+1) ↔ P (9*v)) ∨ (P (18*v+1) ↔ P (3*v)))
    (half : ∀ q,3*q=v+1 → q%32≠0 → (2*q)%1099511627776≠1099511627768 →
      (P (9*v) ↔ P 1) ∨ (P B ↔ P (9*B-1))) : P B ↔ P (9*B-1) := by
  obtain ⟨k,vk,bk⟩ := coordinate odd adm shape
  have phys := triplingUpperHalving_upperLabel (h:=0) (d:=3) (g:=10) hp
    (by clear * -bk; omega : 0<B) (by decide) (Or.inr rfl) shape
  simp only [Nat.pow_zero,one_mul] at phys
  have upper := phys.trans funded
  have finish (target : P (18*v+1) ↔ P 1) : P B ↔ P (9*B-1) :=
    (fold_three hp shape).trans (target.trans upper.symm)
  let Y := 14+18*k
  let q := 122+162*k
  have vy : v+13=27*Y := by dsimp only [Y];omega
  have qv : 3*q=v+1 := by dsimp only [q];omega
  by_cases dy : 4096∣Y
  · apply finish
    exact binary_return hp vy shape (by dsimp only [Y];omega) dy
      (fun n pos size => interval n pos (size.trans_le raw))
  have bin : (2*q)%1099511627776≠1099511627768 := by
    intro bad
    apply dy
    have lift : 18*Y=1099511627776*(1+2*q/1099511627776) := by
      have qr := Nat.mod_add_div (2*q) 1099511627776
      clear * -bad qr qv vy
      omega
    have div : 4096 ∣ 9*Y := ⟨134217728*(1+2*q/1099511627776),by clear * -lift;omega⟩
    exact (show Nat.Coprime 4096 9 by decide).dvd_of_dvd_mul_left div
  rcases half q qv (by clear * -qv height; omega) bin with nine|parent
  · apply finish
    by_cases even_side : v%16=3
    · let t := v/16
      have vt : v=3+16*t := by dsimp only [t];omega
      have pair := link hp (55,288) (27,144) 5 4 (by decide) t
      dsimp only [value] at pair
      rw [show 18*v+1=55+288*t by clear * -vt; omega]
      exact pair.trans (by rwa [show 27+144*t=9*v by clear * -vt;omega])
    · let j := k/8
      have h : v=2795+3888*j := by dsimp only [j];clear * -vk height even_side;omega
      have three := three_of_nine hp price cert j h shape raw below interval far nine upper
      rcases alt with e|e
      · exact e.trans nine
      · exact e.trans three
  · exact parent

theorem agreement {P : ℕ→Prop} {base : ℕ→ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {B v : ℕ} (odd : Odd v) (adm : B%9=1) (shape : 27*B=1+1024*v)
    (height : v%8=3) (pole : (B+35)%4782969≠0)
    (below : TriplingAgreementBelowWith (TriplingClockElevenPriceBank.rank base) P B) :
    P B ↔ P (9*B-1) := by
  have price := TriplingClockElevenPriceBank.prices hb
  have raw := (extendedTriplingWeight_ge B).trans ((hb.1 B).trans (TriplingClockElevenPriceBank.bounds hb B).1)
  exact agreement_of_reducers hp price certified odd adm shape height raw below
    (fun _ pos size => TriplingClockElevenPriceBank.initial_interval hp price below pos size)
    (paid_v hp hb odd shape below) (edge hp hb odd shape le_rfl below)
    (TriplingClockTenThirdPhaseSelector.alternative hp hb odd shape le_rfl below)
    (fun _ qv lo bin => TriplingClockTenHalfParent.nine_or_parent hp hb odd adm shape qv lo bin pole below)

#print axioms certified
#print axioms binary_return
#print axioms agreement_of_reducers
#print axioms agreement

#print axioms three_of_nine
end CollatzConjecture.TriplingClockTenSecondValuation
