import Collatz.Community.Ledger.Row314JointOwnOneDonors
import Collatz.Community.Ledger.Row314OwnOneFullGradeTable

namespace CollatzConjecture.Row314C420OwnOne
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open ThreeHeightSixGateCertificates
open Row314FootRank (low factor Foot idx)
open Row314FootOne (Ticket Book)
open Row314OwnOneFullGradeTable (grade)
open Row314JointOwnOne (Accepted donor_of_mem)
open private replay low_at from Collatz.Community.Ledger.Row314FootCore
open private mod_val avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private table_ok cap from Collatz.Community.Ledger.Row314FootOne

def Donors (b : ℕ) : Prop := Row314JointOwnOne.Donors b ∧ b%(2304*864)≠2098+2304*420
def SafeDonors (rs : List Ticket) : Prop := ∀ r∈rs, ∀ t, value r.gate.form t%2304=2098 → Donors (value r.gate.form t)
def AvoidCell (rs : List Ticket) : Prop :=
  rs.all (fun r => decide (Avoids r.gate.form.constant r.gate.form.slope (2304*864) (2098+2304*420)))=true
instance (rs : List Ticket) : Decidable (AvoidCell rs) := by unfold AvoidCell; infer_instance
theorem unchanged {rs : List Ticket} (tag : Accepted rs) (safe : AvoidCell rs) : SafeDonors rs := by
  intro r hr t five
  exact ⟨donor_of_mem tag hr five,avoids_at (of_decide_eq_true (List.all_eq_true.mp safe r hr)) t⟩
/-- These four price bounds suffice for all height-one certificates. They allow
    distinct prices for the companion-five helpers consumed by other books. -/
structure Tariff (fee : ℕ → ℕ) : Prop where
  own : ∀ b, b%576=82 → fee b ≤ factor (grade (idx b))
  five : ∀ b, ¬Row314OwnThreeFourFive.Raised b → Donors b → fee b ≤ low * Row314CompSixRank.scale
  other : ∀ b, ¬ Row314OwnThreeFourFive.Raised b → b%576≠82 → b%2304≠2098 →
    fee b ≤ low * Row314CompSixRank.scale

def CanPay (fee : ℕ → ℕ) (b : ℕ) : Prop := factor (grade (idx b)) ≤ fee b

def CoveredAt (q : ℕ) : Prop :=
  ∀ {P : ℕ → Prop} {L ceiling : ℕ} {fee : ℕ → ℕ}, Tariff fee →
    (∀ n, P n ↔ P (shortcutStep n)) → 0 < grade q → Live (82+576*q) → CanPay fee (82+576*q) →
    TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (82+576*q) → Q P (82+576*q)

theorem leaf {fee : ℕ → ℕ} (tariff : Tariff fee) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {L ceiling : ℕ} {f : Form} {clock level period : ℕ}
    {rs : List Ticket} (known : SafeDonors rs) (check : Book grade f clock level period rs) (t : ℕ)
    (live : Live (value f t)) (charge : CanPay fee (value f t))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (value f t)) :
    Q P (value f t) := by
  obtain ⟨⟨own,stride⟩,st,legal,good⟩ := check
  have one := mod_val f t _ _ own stride
  change factor (grade (idx (value f t))) ≤ fee (value f t) at charge
  have deg : grade (idx (value f t))=level := table_ok st t one
  rw [deg] at charge
  apply replay inv legal t
  intro g hg
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hg
  obtain ⟨safe,row,flat,lo,range,small,slope⟩ := of_decide_eq_true (List.all_eq_true.mp good r hr)
  have gr := mod_val r.gate.form t _ _ row flat
  have gl := ThreeRow224Price.live_of_cheap (safe_at safe t).1 (Or.inr gr)
  have cost : fee (value r.gate.form t) ≤ cap r := by
    by_cases h1 : value r.gate.form t%576=82
    · have hit : ¬ Avoids r.gate.form.constant r.gate.form.slope 576 82 :=
        fun av => avoids_at av t h1
      rw [cap, if_neg hit]
      exact (tariff.own _ h1).trans (Row314FootRank.factor_mono (table_ok (range.resolve_left hit) t h1))
    have base : fee (value r.gate.form t) ≤ low*Row314CompSixRank.scale := by
      by_cases h5 : value r.gate.form t%2304=2098
      · exact tariff.five _ (low_at lo t) (known r hr t h5)
      exact tariff.other _ (low_at lo t) h1 h5
    apply base.trans
    unfold cap
    split
    · exact Nat.le_refl _
    · exact Row314FootRank.factor_ge _
  have size : cap r * value r.gate.form t < factor level * value f t := by
    unfold value
    rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le small (Nat.mul_le_mul_right t slope)
  apply below _ (by omega) (by omega)
  rw [ThreeRow314Price.at_open314 gl gr,ThreeRow314Price.at_open314 live (by omega)]
  exact (Nat.mul_le_mul_right _ cost).trans_lt (size.trans_le (Nat.mul_le_mul_right _ charge))

def replace355 : List Ticket := [⟨⟨⟨378935218,254803968⟩,20,false⟩,0,1⟩,⟨⟨⟨689830503346,463856467968⟩,34,false⟩,0,1⟩,⟨⟨⟨3104237266354,2087354105856⟩,33,true⟩,0,1⟩,⟨⟨⟨13969067702194,9393093476352⟩,32,true⟩,0,1⟩,⟨⟨⟨72755560882,48922361856⟩,26,false⟩,0,1⟩,⟨⟨⟨2069491508146,1391569403904⟩,34,false⟩,0,1⟩,⟨⟨⟨20953601520562,14089640214528⟩,31,true⟩,0,1⟩,⟨⟨⟨1379661005746,927712935936⟩,35,true⟩,0,1⟩,⟨⟨⟨172457626546,115964116992⟩,32,false⟩,0,1⟩,⟨⟨⟨4138983038386,2783138807808⟩,35,true⟩,0,1⟩,⟨⟨⟨81850006450,55037657088⟩,23,true⟩,0,1⟩,⟨⟨⟨86228809138,57982058496⟩,31,false⟩,0,1⟩,⟨⟨⟨229943490994,154618822656⟩,34,false⟩,0,1⟩,⟨⟨⟨14371468210,9663676416⟩,30,true⟩,0,1⟩,⟨⟨⟨2273611186,1528823808⟩,21,false⟩,0,1⟩]
theorem safe355 : SafeDonors replace355 := by
  intro r hr t five
  simp only [replace355,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change (378935218+254803968*t)%2304=2098 at five
    omega
  · change (689830503346+463856467968*t)%2304=2098 at five
    omega
  · change (3104237266354+2087354105856*t)%2304=2098 at five
    omega
  · change (13969067702194+9393093476352*t)%2304=2098 at five
    omega
  · change (72755560882+48922361856*t)%2304=2098 at five
    omega
  · change (2069491508146+1391569403904*t)%2304=2098 at five
    omega
  · change (20953601520562+14089640214528*t)%2304=2098 at five
    omega
  · change (1379661005746+927712935936*t)%2304=2098 at five
    omega
  · change (172457626546+115964116992*t)%2304=2098 at five
    omega
  · change (4138983038386+2783138807808*t)%2304=2098 at five
    omega
  · change (81850006450+55037657088*t)%2304=2098 at five
    omega
  · change (86228809138+57982058496*t)%2304=2098 at five
    omega
  · change (229943490994+154618822656*t)%2304=2098 at five
    omega
  · change (14371468210+9663676416*t)%2304=2098 at five
    omega
  · change (2273611186+1528823808*t)%2304=2098 at five
    omega

def replace473 : List Ticket := [⟨⟨⟨746985394,452984832⟩,24,false⟩,0,1⟩,⟨⟨⟨95614130098,57982058496⟩,31,false⟩,0,1⟩,⟨⟨⟨48459309490,29386561536⟩,11,false⟩,0,1⟩,⟨⟨⟨1529826081202,927712935936⟩,35,false⟩,0,1⟩,⟨⟨⟨4589478241714,2783138807808⟩,35,true⟩,0,1⟩,⟨⟨⟨161348844466,97844723712⟩,27,true⟩,0,1⟩,⟨⟨⟨254971018162,154618822656⟩,34,false⟩,0,1⟩,⟨⟨⟨1936186183090,1174136684544⟩,29,true⟩,0,1⟩,⟨⟨⟨322697697202,195689447424⟩,28,true⟩,0,1⟩,⟨⟨⟨70029874,42467328⟩,19,false⟩,0,1⟩,⟨⟨⟨15935686066,9663676416⟩,30,false⟩,0,1⟩]
theorem safe473 : SafeDonors replace473 := by
  intro r hr t five
  simp only [replace473,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change (746985394+452984832*t)%2304=2098 at five
    omega
  · change (95614130098+57982058496*t)%2304=2098 at five
    omega
  · change (48459309490+29386561536*t)%2304=2098 at five
    omega
  · change (1529826081202+927712935936*t)%2304=2098 at five
    omega
  · change (4589478241714+2783138807808*t)%2304=2098 at five
    omega
  · change (161348844466+97844723712*t)%2304=2098 at five
    omega
  · change (254971018162+154618822656*t)%2304=2098 at five
    omega
  · change (1936186183090+1174136684544*t)%2304=2098 at five
    omega
  · change (322697697202+195689447424*t)%2304=2098 at five
    omega
  · constructor
    · exact Row314JointOwnOne.donor_of_mem (t:=t) Row314JointOwnOne.Accepted.book729_473
        (r:=Row314JointOwnOne.tickets729_473[16]'(by decide +kernel)) (List.getElem_mem (by decide +kernel)) five
    · change (70029874+42467328*t)%(2304*864)≠2098+2304*420
      omega
  · change (15935686066+9663676416*t)%2304=2098 at five
    omega

#print axioms leaf
#print axioms safe355
#print axioms safe473
end CollatzConjecture.Row314C420OwnOne
