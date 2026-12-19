import Collatz.Community.Ledger.RayFortyReceiptCatalogue

namespace CollatzConjecture.RayFortyReceiptCounts
open RayFortyReceiptCatalogue (Phase Covered floorPhases directPhases)

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

private def Subsumes (child parent : Phase) : Prop :=
  parent.modulus ∣ child.modulus ∧ child.residue%parent.modulus=parent.residue
private instance (p q : Phase) : Decidable (Subsumes p q) := by unfold Subsumes; infer_instance

private def normalize (ps : List Phase) : List Phase := ps.eraseDups.filter fun p =>
  !(ps.any fun q => decide (q.modulus<p.modulus ∧ Subsumes p q))

private def literalFloor : List Phase :=
  [⟨6656085702,34359738368⟩, ⟨871253958,1073741824⟩, ⟨1825272262,2147483648⟩, ⟨1602051526,2147483648⟩,
  ⟨1922897862,2147483648⟩, ⟨3928560070,4294967296⟩, ⟨15869658566,34359738368⟩, ⟨7893447110,17179869184⟩,
  ⟨17328878278,34359738368⟩, ⟨421751494,536870912⟩, ⟨1955461062,34359738368⟩, ⟨296975814,1073741824⟩,
  ⟨3175257030,4294967296⟩, ⟨396949190,536870912⟩, ⟨32404667846,34359738368⟩, ⟨16560460998,17179869184⟩,
  ⟨2723203014,4294967296⟩, ⟨3325881542,8589934592⟩, ⟨24997318,33554432⟩, ⟨3961280454,8589934592⟩,
  ⟨15200450502,17179869184⟩, ⟨725755846,8589934592⟩, ⟨11041895878,17179869184⟩, ⟨1289216454,2147483648⟩,
  ⟨123250886,134217728⟩, ⟨30682083782,34359738368⟩, ⟨41579462,67108864⟩, ⟨27204416454,34359738368⟩,
  ⟨1935035078,4294967296⟩, ⟨31705542,134217728⟩, ⟨25368832454,34359738368⟩, ⟨3977108934,4294967296⟩,
  ⟨32396221894,34359738368⟩, ⟨5884353734,17179869184⟩, ⟨11851471814,34359738368⟩, ⟨32991477190,34359738368⟩,
  ⟨15958310342,17179869184⟩, ⟨21429382342,34359738368⟩, ⟨4150725062,4294967296⟩, ⟨560838,33554432⟩,
  ⟨14855329734,34359738368⟩, ⟨2550114758,8589934592⟩, ⟨5187203270,8589934592⟩, ⟨154728390,34359738368⟩,
  ⟨2239270854,17179869184⟩, ⟨210626246,536870912⟩, ⟨7069117894,34359738368⟩, ⟨1705206214,8589934592⟩,
  ⟨15882273222,34359738368⟩, ⟨7899754438,17179869184⟩, ⟨2977306310,4294967296⟩, ⟨6771490246,34359738368⟩,
  ⟨1989724358,34359738368⟩, ⟨7222835910,8589934592⟩, ⟨1779613126,8589934592⟩, ⟨7297603782,17179869184⟩,
  ⟨109861062,4294967296⟩, ⟨2891026118,17179869184⟩, ⟨5864816582,34359738368⟩, ⟨13609842630,17179869184⟩,
  ⟨27302449606,34359738368⟩, ⟨18220139462,34359738368⟩, ⟨13391302,67108864⟩, ⟨30745407942,34359738368⟩,
  ⟨15331321798,17179869184⟩, ⟨1897567686,2147483648⟩, ⟨2743519686,4294967296⟩, ⟨5569803718,8589934592⟩,
  ⟨11321580998,17179869184⟩, ⟨3342768326,34359738368⟩, ⟨592803782,1073741824⟩, ⟨15579344838,17179869184⟩,
  ⟨2731118534,4294967296⟩, ⟨76826822,268435456⟩, ⟨2009705926,2147483648⟩, ⟨24780401350,34359738368⟩,
  ⟨16357258694,34359738368⟩, ⟨4142281670,8589934592⟩, ⟨1840839366,34359738368⟩, ⟨438110406,536870912⟩,
  ⟨338910406,34359738368⟩, ⟨2665155014,8589934592⟩, ⟨9819652038,17179869184⟩, ⟨1315997638,4294967296⟩,
  ⟨7715572422,17179869184⟩, ⟨1254519750,17179869184⟩, ⟨14594593734,17179869184⟩, ⟨9107398,67108864⟩,
  ⟨17982046406,34359738368⟩, ⟨2506553286,4294967296⟩, ⟨20929404358,34359738368⟩, ⟨119580870,134217728⟩,
  ⟨52472006,134217728⟩, ⟨396273094,4294967296⟩, ⟨1238130118,17179869184⟩, ⟨577682886,8589934592⟩,
  ⟨3617498566,4294967296⟩, ⟨18917574,134217728⟩, ⟨25884614,67108864⟩, ⟨3580295110,4294967296⟩,
  ⟨59439046,67108864⟩, ⟨443722694,536870912⟩, ⟨86026438,134217728⟩, ⟨21152625094,34359738368⟩,
  ⟨499527878,536870912⟩, ⟨1470014918,4294967296⟩]

private def literalDirect : List Phase :=
  [⟨489905702,536870912⟩, ⟨5024556390,8589934592⟩, ⟨3904003622,8589934592⟩, ⟨1593990694,8589934592⟩,
  ⟨1339860326,17179869184⟩, ⟨1331242086,2147483648⟩, ⟨547693670,2147483648⟩, ⟨14581898790,34359738368⟩,
  ⟨32277667366,34359738368⟩]

private theorem literal_floor_eq : floorPhases=literalFloor := by decide +kernel
private theorem literal_direct_eq : directPhases=literalDirect := by decide +kernel

def floorClasses : List Phase := normalize literalFloor

def combinedClasses : List Phase := normalize (literalFloor++literalDirect)

private def AllRepresented (ps qs : List Phase) : Prop :=
  ps.all (fun p=>qs.any (fun q=>decide (Subsumes p q)))=true ∧
    qs.all (fun q=>ps.contains q)=true
private instance (ps qs : List Phase) : Decidable (AllRepresented ps qs) := by
  unfold AllRepresented
  infer_instance

private theorem same_coverage {ps qs : List Phase} (check : AllRepresented ps qs) (v : ℕ) :
    Covered qs v ↔ Covered ps v := by
  constructor
  · rintro ⟨q,hq,on⟩
    exact ⟨q, List.contains_iff_mem.mp (List.all_eq_true.mp check.2 q hq),on⟩
  · rintro ⟨p,hp,on⟩
    obtain ⟨q,hq,fit⟩ := List.any_eq_true.mp (List.all_eq_true.mp check.1 p hp)
    have ⟨period,address⟩ : Subsumes p q := of_decide_eq_true fit
    refine ⟨q,hq,?_⟩
    change v%q.modulus=q.residue
    rw [←Nat.mod_mod_of_dvd _ period,show v%p.modulus=p.residue from on,address]

theorem floor_cover (v : ℕ) : Covered floorClasses v ↔ Covered floorPhases v := by
  rw [literal_floor_eq]
  exact same_coverage (by decide +kernel : AllRepresented literalFloor floorClasses) v

theorem combined_cover (v : ℕ) : Covered combinedClasses v ↔
    Covered (floorPhases++directPhases) v := by
  rw [literal_floor_eq,literal_direct_eq]
  exact same_coverage (by decide +kernel : AllRepresented (literalFloor++literalDirect) combinedClasses) v

private def Separate (p q : Phase) : Prop :=
  p.residue%Nat.gcd p.modulus q.modulus≠q.residue%Nat.gcd p.modulus q.modulus
private instance (p q : Phase) : Decidable (Separate p q) := by unfold Separate; infer_instance

private theorem separate_at {p q : Phase} {v : ℕ} (separate : Separate p q)
    (left : p.Holds v) (right : q.Holds v) : False := by
  have hp : v%Nat.gcd p.modulus q.modulus=p.residue%Nat.gcd p.modulus q.modulus := by
    rw [←Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left ..),show v%p.modulus=p.residue from left]
  have hq : v%Nat.gcd p.modulus q.modulus=q.residue%Nat.gcd p.modulus q.modulus := by
    rw [←Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right ..),show v%q.modulus=q.residue from right]
  exact separate (hp.symm.trans hq)

private def residues (D : ℕ) (p : Phase) : Finset ℕ :=
  (Finset.range D).filter p.Holds

private def residuesOn (D : ℕ) (ps : List Phase) : Finset ℕ :=
  (Finset.range D).filter (fun v=>ps.any (fun p=>decide (p.Holds v))=true)

private theorem residue_mem {D v : ℕ} {p : Phase} :
    v∈residues D p ↔ v<D ∧ p.Holds v := by simp [residues]

private theorem census_mem {D v : ℕ} {ps : List Phase} :
    v∈residuesOn D ps ↔ v<D ∧ Covered ps v := by
  simp [residuesOn,Covered,List.any_eq_true]

private theorem residue_card (D : ℕ) (p : Phase) (root : p.residue<p.modulus)
    (width : p.modulus∣D) : (residues D p).card=D/p.modulus := by
  have pos : 0<p.modulus := by omega
  obtain ⟨k,hk⟩ := width
  have quotient : D/p.modulus=k := by
    rw [hk,mul_comm,Nat.mul_div_cancel _ pos]
  rw [quotient,←Finset.card_range k]
  symm
  apply Finset.card_bij (fun n _ => p.residue+p.modulus*n)
  · intro n hn
    have small := Finset.mem_range.mp hn
    have le := Nat.mul_le_mul_left p.modulus (show n+1≤k by omega)
    rw [mul_add,mul_one] at le
    exact residue_mem.mpr ⟨by omega,by simp [Phase.Holds,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt root]⟩
  · intro a _ b _ eq
    exact Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel eq)
  · intro x hit
    obtain ⟨small,residue⟩ := residue_mem.mp hit
    have hq : x/p.modulus<k := by
      by_contra inv
      have lt := Nat.mul_le_mul_left p.modulus (show k≤x/p.modulus by omega)
      have add := Nat.mod_add_div x p.modulus
      omega
    refine ⟨x/p.modulus,Finset.mem_range.mpr hq,?_⟩
    rw [←show x%p.modulus=p.residue from residue]
    exact Nat.mod_add_div _ _

private theorem covered_card (D : ℕ) {ps : List Phase} (apart : ps.Pairwise Separate)
    (fits : ∀ p∈ps, p.residue<p.modulus ∧ p.modulus∣D) :
    (residuesOn D ps).card=(ps.map (fun p=>D/p.modulus)).sum := by
  induction ps with
  | nil => simp [residuesOn]
  | cons p ps ih =>
    have ap := List.pairwise_cons.mp apart
    have disjoint : Disjoint (residues D p) (residuesOn D ps) := by
      apply Finset.disjoint_left.mpr
      intro x x₁ x₂
      obtain ⟨q,hq,inPhase⟩ := (census_mem.mp x₂).2
      exact separate_at (ap.1 q hq) (residue_mem.mp x₁).2 inPhase
    have union : residuesOn D (p::ps)=residues D p ∪ residuesOn D ps := by
      ext v
      simp only [census_mem,Finset.mem_union,residue_mem,Covered,List.mem_cons]
      constructor
      · rintro ⟨small,q,hq,on⟩
        rcases hq with rfl|mem
        · exact Or.inl ⟨small,on⟩
        · exact Or.inr ⟨small,q,mem,on⟩
      · rintro (⟨small,on⟩|⟨small,q,mem,on⟩)
        · exact ⟨small,p,Or.inl rfl,on⟩
        · exact ⟨small,q,Or.inr mem,on⟩
    have home := fits p (List.mem_cons_self ..)
    rw [union,Finset.card_union_of_disjoint disjoint,residue_card D p home.1 home.2,
      ih ap.2 (fun q hq=>fits q (List.mem_cons_of_mem _ hq)),List.map_cons,List.sum_cons]

/-- The finite common period for the v-coordinate. The corresponding t-coordinate
period is eight times as large through the embedding t=1+8v. -/
abbrev period : ℕ := 2^35

private def Fits (p : Phase) : Prop := p.residue<p.modulus ∧ p.modulus∣period
private instance (p : Phase) : Decidable (Fits p) := by unfold Fits; infer_instance

private theorem floor_fits : floorClasses.all (fun p=>decide (Fits p))=true := by decide +kernel
private theorem combined_fits : combinedClasses.all (fun p=>decide (Fits p))=true := by decide +kernel

private theorem floor_disjoint : floorClasses.Pairwise Separate := by decide +kernel
private theorem combined_disjoint : combinedClasses.Pairwise Separate := by decide +kernel

theorem normalized_counts : floorClasses.length=104 ∧ combinedClasses.length=113 := by decide +kernel

theorem floor_census : (residuesOn period floorClasses).card=7090 := by
  rw [covered_card period floor_disjoint (fun p hp => of_decide_eq_true (List.all_eq_true.mp floor_fits p hp))]
  decide +kernel

theorem combined_census : (residuesOn period combinedClasses).card=7202 := by
  rw [covered_card period combined_disjoint (fun p hp => of_decide_eq_true (List.all_eq_true.mp combined_fits p hp))]
  decide +kernel

/-- The occupied t residues are the image of the v residues under t = 1+8v. -/
def tResidues (D : ℕ) (ps : List Phase) : Finset ℕ :=
  (Finset.range (8*D)).filter fun t => t%8=1 ∧ t/8∈residuesOn D ps

private theorem t_card (D : ℕ) (ps : List Phase) :
    (tResidues D ps).card=(residuesOn D ps).card := by
  symm
  apply Finset.card_bij (fun v _ => 1+8*v)
  · intro v hv
    have small := (census_mem.mp hv).1
    have quot : (1+8*v)/8=v := by omega
    simp only [tResidues,Finset.mem_filter,Finset.mem_range,quot]
    exact ⟨by omega,by omega,hv⟩
  · intro a _ b _ e
    omega
  · intro t ht
    simp only [tResidues,Finset.mem_filter,Finset.mem_range] at ht
    refine ⟨t/8,ht.2.2,?_⟩
    have form := Nat.mod_add_div t 8
    omega

theorem exact_t_period_counts :
    (tResidues period floorClasses).card=7090 ∧ (tResidues period combinedClasses).card=7202 := by
  rw [t_card,t_card,floor_census,combined_census]
  exact ⟨rfl,rfl⟩

theorem exact_densities :
    ((tResidues period floorClasses).card:ℚ)/(8*period)=3545/2^37 ∧
      ((tResidues period combinedClasses).card:ℚ)/(8*period)=3601/2^37 := by
  rw [exact_t_period_counts.1,exact_t_period_counts.2]
  norm_num [period]

private theorem mod_covered {ps : List Phase} (bins : ps.all (fun p=>decide (Fits p))=true)
    (v : ℕ) : Covered ps (v%period) ↔ Covered ps v := by
  have reduce {p : Phase} (hp : p∈ps) : p.Holds (v%period) ↔ p.Holds v := by
    have fit : Fits p := of_decide_eq_true (List.all_eq_true.mp bins p hp)
    unfold Phase.Holds
    rw [Nat.mod_mod_of_dvd _ fit.2]
  constructor
  · rintro ⟨p,hp,onPhase⟩
    exact ⟨p,hp,(reduce hp).mp onPhase⟩
  · rintro ⟨p,hp,onPhase⟩
    exact ⟨p,hp,(reduce hp).mpr onPhase⟩

private theorem append_cover (ps qs : List Phase) (v : ℕ) :
    Covered (ps++qs) v ↔ Covered ps v ∨ Covered qs v := by
  constructor
  · rintro ⟨p,mem,phase⟩
    rcases List.mem_append.mp mem with l|r
    · exact Or.inl ⟨p,l,phase⟩
    · exact Or.inr ⟨p,r,phase⟩
  · rintro (⟨p,mem,phase⟩|⟨p,mem,phase⟩)
    · exact ⟨p,List.mem_append.mpr (Or.inl mem),phase⟩
    · exact ⟨p,List.mem_append.mpr (Or.inr mem),phase⟩

open DirectFortyReceipts (helper)

private theorem t_periodic {ps : List Phase} (bins : ps.all (fun p=>decide (Fits p))=true) (t : ℕ) :
    t%(8*period)∈tResidues period ps ↔ t%8=1 ∧ Covered ps (t/8) := by
  simp only [tResidues,Finset.mem_filter,Finset.mem_range,Nat.mod_lt _ (by positivity : 0<8*period),
    true_and,Nat.mod_mod_of_dvd _ (dvd_mul_right 8 period),Nat.mod_mul_right_div_self,census_mem]
  have inPeriod : t/8%period<period := Nat.mod_lt _ (by positivity)
  simp only [inPeriod,true_and]
  rw [mod_covered bins]

theorem floor_t_periodic (t : ℕ) :
    t%(8*period)∈tResidues period floorClasses ↔ t%8=1 ∧
      helper (t/8)%2304=2098 ∧ ¬Row314OwnThreeFourFive.Raised (helper (t/8)) ∧
        Row314JointInterior.Donors (helper (t/8)) := by
  rw [t_periodic floor_fits,floor_cover,RayFortyReceiptCatalogue.floor_exact]

theorem combined_t_periodic (t : ℕ) :
    t%(8*period)∈tResidues period combinedClasses ↔ t%8=1 ∧
      ((helper (t/8)%2304=2098 ∧ ¬Row314OwnThreeFourFive.Raised (helper (t/8)) ∧
        Row314JointInterior.Donors (helper (t/8))) ∨ Row314RepriceLower.DirectImages (helper (t/8))) := by
  rw [t_periodic combined_fits,combined_cover,append_cover,RayFortyReceiptCatalogue.floor_exact,
    RayFortyReceiptCatalogue.direct_exact]

/-- Retain the separately hosted Floor127 purchase as one additional disjoint class. -/
def withFloor127 : List Phase := ⟨5610950,16777216⟩::combinedClasses

private theorem with_floor127_fits : withFloor127.all (fun p=>decide (Fits p))=true := by
  decide +kernel

private theorem with_floor127_disjoint : withFloor127.Pairwise Separate := by
  decide +kernel

theorem with_floor127_census : (residuesOn period withFloor127).card=9250 := by
  rw [covered_card period with_floor127_disjoint
    (fun p hp => of_decide_eq_true (List.all_eq_true.mp with_floor127_fits p hp))]
  decide +kernel

theorem with_floor127_density :
    ((tResidues period withFloor127).card:ℚ)/(8*period)=4625/2^37 := by
  rw [t_card,with_floor127_census]
  norm_num [period]

theorem paid_on_all_reported (extra : ℕ → Prop) {v : ℕ} (hit : Covered withFloor127 v) :
    Row314CommonRank.Paid (FifthBatchPhysical.cost extra) (DirectFortyReceipts.ix (DirectFortyReceipts.tOf v)) := by
  obtain ⟨p,hp,phase⟩ := hit
  rcases List.mem_cons.mp hp with rfl|rest
  · change v%16777216=5610950 at phase
    have represent : DirectFortyReceipts.tOf v=44887601+134217728*(v/16777216) := by
      have div := Nat.mod_add_div v 16777216
      unfold DirectFortyReceipts.tOf
      omega
    rw [represent]
    exact DirectFortyReceipts.paid127 extra (v/16777216)
  · have either := (append_cover floorPhases directPhases v).mp
      ((combined_cover v).mp ⟨p,rest,phase⟩)
    rcases either with floor|direct
    · exact RayFortyReceiptCatalogue.paid_floor_covered extra floor
    · exact RayFortyReceiptCatalogue.paid_direct_covered extra direct

#print axioms floor_cover
#print axioms combined_cover
#print axioms normalized_counts
#print axioms floor_census
#print axioms combined_census
#print axioms exact_densities
#print axioms floor_t_periodic
#print axioms combined_t_periodic
#print axioms with_floor127_density
#print axioms paid_on_all_reported
end CollatzConjecture.RayFortyReceiptCounts
