import Collatz.Community.Ledger.Row314RelayPrice

namespace CollatzConjecture.Row314RelaySpare
open ThreeHeightSixGateCertificates (Form value upper)
open Row314CriticalTransfer (Inv)
open Row314CommonRank (Guard parent)
open Row314CostedPointed (terminal cap)
open Row314CompFiveGraph (Used)
open Row314CompFiveLocate (pick pick_spec)
open Row314EnvelopePaths (Claim)
open Row314RecursiveTerminalRays (Ray used)
open Row314RelayOrigins (origin)
open Row314GraphModularAvoid (In disjoint disjoint_sound)
open Row314OwnTwoLift (OwnOne)
open Row314RelayPrice (Band)
open Row314RelayPermit
open ThreeLowPairRank (Q)
open private upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private stock Residual from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private five from Collatz.Community.Ledger.Row314CostedPointed
set_option maxRecDepth 100000
set_option maxHeartbeats 85000000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {h b k x y : ℕ}

/-- Larger gates are available only in the source proof. The disjointness
test ensures that none belongs to the family we are omitting. -/
def Additional (f : Form) : Prop :=
  Ray 2359 f ∧ 0 < f.constant ∧ disjoint f.constant f.slope origin=true ∧
    f.constant ≤ 8004700929201837202 ∧ f.slope ≤ 19698744770118549504
def ExtraAccess (P : ℕ → Prop) (k : ℕ) : Prop :=
  ∀ {f : Form}, Additional f → (P (value f k) ↔ P (value (upper f) k))

abbrev g1 : Form := ⟨245430802,603979776⟩
theorem gate1 : Permit g1 := by
  refine ⟨?_,by decide +kernel⟩
  exact (Ray.leaf (i:=2359) (f:=⟨245430802,603979776⟩) (by decide +kernel))

abbrev g4 : Form := ⟨3313315090,8153726976⟩
theorem gate4 : Permit g4 := by
  refine ⟨?_,by decide +kernel⟩
  exact (Ray.leaf (i:=2359) (f:=⟨3313315090,8153726976⟩) (by decide +kernel))

abbrev g28 : Form := ⟨1954272687793426,4809263859892224⟩
theorem gate28 : Additional g28 := by
  refine ⟨?_,by decide +kernel⟩
  exact (Ray.via (i:=2359) (j:=2130) (a:=29) (s:=72) (by decide +kernel)
    (Ray.via (i:=2130) (j:=2074) (a:=101301) (s:=393216) (by decide +kernel)
    (Ray.via (i:=2074) (j:=11) (a:=124) (s:=144) (by decide +kernel)
    (Ray.leaf (i:=11) (f:=⟨107794,1179648⟩) (by decide +kernel)))))

abbrev g32 : Form := ⟨27794100448617490,68398419340689408⟩
theorem gate32 : Additional g32 := by
  refine ⟨?_,by decide +kernel⟩
  exact (Ray.via (i:=2359) (j:=2130) (a:=29) (s:=72) (by decide +kernel)
    (Ray.via (i:=2130) (j:=2074) (a:=101301) (s:=393216) (by decide +kernel)
    (Ray.leaf (i:=2074) (f:=⟨2081907730,2415919104⟩) (by decide +kernel))))

abbrev g46 : Form := ⟨8004700929201837202,19698744770118549504⟩
theorem gate46 : Additional g46 := by
  refine ⟨?_,by decide +kernel⟩
  exact (Ray.via (i:=2359) (j:=2130) (a:=29) (s:=72) (by decide +kernel)
    (Ray.via (i:=2130) (j:=2074) (a:=101301) (s:=393216) (by decide +kernel)
    (Ray.leaf (i:=2074) (f:=⟨599589426322,695784701952⟩) (by decide +kernel))))

theorem extra0 (i : Inv P) (t : ℕ) (a : Access P (value ⟨29084,32768⟩ t))
    (b : ExtraAccess P (value ⟨29084,32768⟩ t)) :
    P (value focus (value ⟨29084,32768⟩ t)) ↔ P (value (upper focus) (value ⟨29084,32768⟩ t)) := by
  exact (move i ⟨29084,32768⟩ t focus g25 51 47 (by decide +kernel)).trans (
    (a gate25).trans (
    (move i ⟨29084,32768⟩ t (upper g25) (upper g6) 47 35 (by decide +kernel)).trans (
    (a gate6).symm.trans (
    (move i ⟨29084,32768⟩ t g6 g9 35 39 (by decide +kernel)).trans (
    (a gate9).trans (
    (move i ⟨29084,32768⟩ t (upper g9) (upper g4) 39 40 (by decide +kernel)).trans (
    (a gate4).symm.trans (
    (move i ⟨29084,32768⟩ t g4 (upper g2) 40 41 (by decide +kernel)).trans (
    (a gate2).symm.trans (
    (move i ⟨29084,32768⟩ t g2 (upper g1) 41 41 (by decide +kernel)).trans (
    (a gate1).symm.trans (
    (move i ⟨29084,32768⟩ t g1 g7 41 43 (by decide +kernel)).trans (
    (a gate7).trans (
    (move i ⟨29084,32768⟩ t (upper g7) g28 43 56 (by decide +kernel)).trans (
    (b gate28).trans (
    (move i ⟨29084,32768⟩ t (upper g28) (upper g46) 56 68 (by decide +kernel)).trans (
    (b gate46).symm.trans (
    (move i ⟨29084,32768⟩ t g46 (upper g32) 68 63 (by decide +kernel)).trans (
    (b gate32).symm.trans (
    (move i ⟨29084,32768⟩ t g32 g16 63 50 (by decide +kernel)).trans (
    (a gate16).trans (
    (move i ⟨29084,32768⟩ t (upper g16) g3 50 36 (by decide +kernel)).trans (
    (a gate3).trans (
    (move i ⟨29084,32768⟩ t (upper g3) g22 36 48 (by decide +kernel)).trans (
    (a gate22).trans (
    (move i ⟨29084,32768⟩ t (upper g22) (upper focus) 48 51 (by decide +kernel))))))))))))))))))))))))))))

theorem extra1 (i : Inv P) (t : ℕ) (a : Access P (value ⟨1009670,2097152⟩ t))
    (b : ExtraAccess P (value ⟨1009670,2097152⟩ t)) :
    P (value focus (value ⟨1009670,2097152⟩ t)) ↔ P (value (upper focus) (value ⟨1009670,2097152⟩ t)) := by
  exact (move i ⟨1009670,2097152⟩ t focus g25 57 53 (by decide +kernel)).trans (
    (a gate25).trans (
    (move i ⟨1009670,2097152⟩ t (upper g25) (upper g6) 53 41 (by decide +kernel)).trans (
    (a gate6).symm.trans (
    (move i ⟨1009670,2097152⟩ t g6 g28 41 62 (by decide +kernel)).trans (
    (b gate28).trans (
    (move i ⟨1009670,2097152⟩ t (upper g28) (upper g46) 62 74 (by decide +kernel)).trans (
    (b gate46).symm.trans (
    (move i ⟨1009670,2097152⟩ t g46 (upper g32) 74 69 (by decide +kernel)).trans (
    (b gate32).symm.trans (
    (move i ⟨1009670,2097152⟩ t g32 g16 69 56 (by decide +kernel)).trans (
    (a gate16).trans (
    (move i ⟨1009670,2097152⟩ t (upper g16) g3 56 42 (by decide +kernel)).trans (
    (a gate3).trans (
    (move i ⟨1009670,2097152⟩ t (upper g3) g22 42 54 (by decide +kernel)).trans (
    (a gate22).trans (
    (move i ⟨1009670,2097152⟩ t (upper g22) (upper focus) 54 57 (by decide +kernel))))))))))))))))))

theorem extra2 (i : Inv P) (t : ℕ) (a : Access P (value ⟨2119142,8388608⟩ t))
    (b : ExtraAccess P (value ⟨2119142,8388608⟩ t)) :
    P (value focus (value ⟨2119142,8388608⟩ t)) ↔ P (value (upper focus) (value ⟨2119142,8388608⟩ t)) := by
  exact (move i ⟨2119142,8388608⟩ t focus g25 59 55 (by decide +kernel)).trans (
    (a gate25).trans (
    (move i ⟨2119142,8388608⟩ t (upper g25) (upper g6) 55 43 (by decide +kernel)).trans (
    (a gate6).symm.trans (
    (move i ⟨2119142,8388608⟩ t g6 (upper g10) 43 53 (by decide +kernel)).trans (
    (a gate10).symm.trans (
    (move i ⟨2119142,8388608⟩ t g10 g28 53 64 (by decide +kernel)).trans (
    (b gate28).trans (
    (move i ⟨2119142,8388608⟩ t (upper g28) (upper g46) 64 76 (by decide +kernel)).trans (
    (b gate46).symm.trans (
    (move i ⟨2119142,8388608⟩ t g46 (upper g32) 76 71 (by decide +kernel)).trans (
    (b gate32).symm.trans (
    (move i ⟨2119142,8388608⟩ t g32 g16 71 58 (by decide +kernel)).trans (
    (a gate16).trans (
    (move i ⟨2119142,8388608⟩ t (upper g16) g3 58 44 (by decide +kernel)).trans (
    (a gate3).trans (
    (move i ⟨2119142,8388608⟩ t (upper g3) g22 44 56 (by decide +kernel)).trans (
    (a gate22).trans (
    (move i ⟨2119142,8388608⟩ t (upper g22) (upper focus) 56 59 (by decide +kernel))))))))))))))))))))


theorem bridge (i : Inv P) (perm : Row314RelayCatalog.On39 k)
    (a : Access P k) (u : ExtraAccess P k) : Q P (value focus k) := by
  unfold Q
  rw [←upper_value focus k (by decide +kernel)]
  by_cases short : Schedule k
  · exact Row314RelayPermit.pay i short a
  rcases Row314RelayPrice.narrow39 perm short with e|e|e
  · have eq : k=value ⟨29084,32768⟩ (k/32768) := by change k=29084+32768*(k/32768);omega
    rw [eq] at a u ⊢
    exact extra0 i _ a u
  · have eq : k=value ⟨1009670,2097152⟩ (k/2097152) := by change k=1009670+2097152*(k/2097152);omega
    rw [eq] at a u ⊢
    exact extra1 i _ a u
  · have eq : k=value ⟨2119142,8388608⟩ (k/8388608) := by change k=2119142+8388608*(k/8388608);omega
    rw [eq] at a u ⊢
    exact extra2 i _ a u

/-- A terminal on the line needs no discount. A cheap request at the
stock price can still be used as such. -/
def Need (h c : ℕ) : Prop :=
  terminal h c ∧ (¬Band c ∨ stock c < stock (parent h))

def Supply (P : ℕ → Prop) (h : ℕ) : Prop :=
  ∀ c, Need h c → OwnOne c → c ≤ cap*parent h → Q P c

theorem real {z : Row314EnvelopeLocate.Contact}
    (ph : h%8=7) (eq : pick (h/8)=some z) (mem : Used z.index z.parameter b) :
    terminal h b ∧ OwnOne b ∧ b ≤ cap*parent h := by
  obtain ⟨_,atPick,hdr,loc,fee⟩ := pick_spec (h/8)
  rw [eq] at atPick
  cases Option.some.inj atPick
  obtain ⟨own,bound,_⟩ := Row314ActualTerminalBounds.bounds
    Row314GradedTerminalAudit.bounds_safe mem hdr
  have val : value z.claim.form z.parameter=parent h := loc.trans (by unfold parent;omega)
  rw [val] at bound
  exact ⟨⟨z,eq,mem,bound⟩,own,bound.trans (Nat.mul_le_mul_right _ fee)⟩

theorem phase (bnd : Band b) :
    11101833147538 ≤ b ∧ In origin b ∧ Row314RepriceLower.DirectImages b := by
  rcases bnd with ⟨t,rfl⟩|⟨t,rfl⟩
  · exact ⟨by omega,by simp only [In,origin];omega,.ray38 t⟩
  exact ⟨by omega,by simp only [In,origin];omega,.ray39 t⟩

theorem rescue {d : Claim} (i : Inv P) (ph : h%8=7)
    (eq : pick (h/8)=some ⟨2359,d,k⟩)
    (a : Supply P h) (short : ∀ y, y < value focus k → terminal h y → Q P y)
    (r : Row314RelayCatalog.On39 k) : Q P (value focus k) := by
  refine bridge i r ?_ ?_
  · rintro f ⟨g,pos,lt,le⟩
    have small : value f k < value focus k :=
      Nat.add_lt_add_of_lt_of_le lt (Nat.mul_le_mul_right k le)
    rw [upper_value f k pos]
    exact short _ small (real ph eq (used g k)).1
  rintro f ⟨g,pos,dis,_⟩
  obtain ⟨m,u,v⟩ := real ph eq (used g k)
  rw [upper_value f k pos]
  exact a _ ⟨m,.inl (fun bnd => disjoint_sound dis k (phase bnd).2.1)⟩ u v

private theorem pair (i : Inv P) (large : 11101833147538 ≤ b)
    (r : b%12524124635136=4839770829970) (px : 16*x+2=9*b) (py : 8*y+2=b)
    (l : Q P x) (u : Q P y) : Q P b := by
  obtain ⟨j,e⟩ : ∃ j, b=17363895465106+12524124635136*j :=
    ⟨b/12524124635136-1,by omega⟩
  have a : x=9767191199122+7044820107264*j := by omega
  have c : y=2170486933138+1565515579392*j := by omega
  rw [a] at l
  rw [c] at u
  rw [e]
  exact Row314RelayPrice.splice i j l u

/-- Strong induction here is local to the original owner. It is
independent of how prices at other buyers are chosen. -/
theorem reconstruct (i : Inv P) (gd : Guard h) (res : Residual h) (ph : h%8=7)
    (a : Supply P h) : ∀ b, terminal h b → Q P b := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    rintro ⟨z,picked,mem,_⟩
    obtain ⟨term,own,capB⟩ := real ph picked mem
    by_cases onRow : Band b
    · by_cases lt : stock b < stock (parent h)
      · exact a b ⟨term,.inr lt⟩ own capB
      obtain ⟨large,hit,img⟩ := phase onRow
      obtain ⟨shape,x,y,ux,uy,px,py⟩ := Row314RelayOrigins.selected picked mem hit
      have ep : 2098+2304*(h/8)=parent h := by unfold parent;omega
      rw [ep] at shape
      have easy (r : b%12524124635136=4839770829970) : Q P b :=
        pair i large r px py (ih x (by omega) (real ph picked ux).1)
          (ih y (by omega) (real ph picked uy).1)
      rcases shape with ⟨_,r⟩|⟨k,_,e⟩|⟨k,ho,e⟩
      · exact easy r
      · exact easy (by omega)
      have fl : Row314OwnerFloorDiscount.Floor (parent h) := by
        rcases Row314RelayPrice.owner_stock gd res ph with ⟨f,_⟩|⟨_,_,v⟩
        · exact f
        rw [Row314RelayPrice.direct_stock img,v] at lt
        omega
      obtain ⟨zi,zu⟩ := Row314RelayPrice.address ph picked mem hit ho e
      have atOwner : pick (h/8)=some ⟨2359,z.claim,k⟩ := by rw [picked,←zi,←zu] <;> rfl
      rw [ho] at fl
      rw [e] at ih ⊢
      exact rescue i ph atOwner a ih (Row314RelayCatalog.floor_cases fl)
    exact a b ⟨term,.inl onRow⟩ own capB

theorem restricted (i : Inv P) (gd : Guard h) (res : Residual h) (ph : h%8=7)
    (a : Supply P h) : Q P (parent h) :=
  five i ph (fun c t _ _ => reconstruct i gd res ph a c t)

#print axioms extra0
#print axioms extra1
#print axioms extra2
#print axioms bridge
#print axioms real
#print axioms phase
#print axioms rescue
#print axioms reconstruct
#print axioms restricted
end CollatzConjecture.Row314RelaySpare

namespace CollatzConjecture.Row314RelayRestore
open Row314CriticalOriginal (old L lp cap_shield)
open Row314CriticalTransfer (Inv Link Active Valid)
open Row314CommonSparse (cost)
open Row314MixedRank (S)
open Row314CommonRank (Below parent)
open Row314RepriceLower (DirectImages)
open Row314RelayPrice (Band Escape)
open Row314GraphModularAvoid (In)
open Row314RelayOrigins (origin)
open Row314RelayPermit (Access focus)
open Row314RelaySpare (phase ExtraAccess)
open Row314CycleBlock (Match labels)
open ThreeHeightSixGateCertificates (Form value upper)
open ThreeLowPairRank (Q)
open OneFamilyChainEndToEnd (reachesOne_shortcut_invariant)
open private upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option maxRecDepth 90000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {b c x z k a : ℕ}

/-- Restore the ordinary direct fee on precisely the two progressions. -/
noncomputable def rate (c : ℕ) : ℕ := by
  classical
  exact if Band c then 1729*(L*c) else cost c

theorem full (onRow : Band b) : rate b=1729*(L*b) := by
  unfold rate
  exact if_pos onRow

theorem unchanged (off : ¬Band b) : rate b=cost b := by
  unfold rate
  exact if_neg off

theorem direct (hit : DirectImages b) : rate b ≤ 1729*(L*b) := by
  by_cases onRow : Band b
  · exact (full onRow).le
  rw [unchanged onRow]
  exact (Row314CommonSparse.ceiling b).trans (Nat.mul_le_mul_left _
    (cap_shield (Row314DirectRank.one hit) (Row314CarrySixShield.direct hit)))

theorem monotone (b : ℕ) : cost b ≤ rate b := by
  by_cases onRow : Band b
  · have hit := (phase onRow).2.2
    rw [full onRow]
    exact (Row314CommonSparse.ceiling b).trans (Nat.mul_le_mul_left _
      (cap_shield (Row314DirectRank.one hit) (Row314CarrySixShield.direct hit)))
  exact (unchanged onRow).symm.le

theorem sparse (s : S b) : rate b ≤ 1917*(L*b) := by
  have p := Row314MixedRank.profile s
  have off : ¬Band b := by rintro (⟨t,rfl⟩|⟨t,rfl⟩) <;> omega
  exact (unchanged off).trans_le (Row314CommonSparse.sparse s)

theorem interval (inv : Inv P) (low : Below rate P b) (pos : 0 < z)
    (cash : 1917*(L*(1729*z)) ≤ rate b) : P z ↔ P 1 := by
  classical
  by_contra miss
  let F : ℕ → Prop := fun y => ¬(P y ↔ P 1)
  have invF : Row314CriticalTransfer.Inv F :=
    fun y => not_congr (iff_congr (inv y) Iff.rfl)
  have ex : ∃ y, 0 < y ∧ F y := ⟨z,pos,miss⟩
  let m := Nat.find ex
  have le : m ≤ z := Nat.find_min' ex ⟨pos,miss⟩
  have pp : 0 < m ∧ F m := Nat.find_spec ex
  have gt : 1 < m := by
    by_contra no
    have e : m=1 := by omega
    exact pp.2 (by rw [e])
  have least (x : ℕ) (xp : 0 < x) (fx : F x) : m ≤ x := Nat.find_min' ex ⟨xp,fx⟩
  obtain ⟨r,_,t,_,s,small,bad⟩ := Row314MixedRank.request invF gt pp.2 least
  let e:=TriplingOneFamilySparseRequests.parent r t
  have pr : e%144=10 := Row314MixedRank.profile s
  have lt : e < 1729*z := lt_of_lt_of_le small (Nat.mul_le_mul_left _ le)
  have fee : rate e < rate b :=
    (sparse s).trans_lt ((Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left lt lp)
      (by decide : 0 < (1917:ℕ))).trans_le cash)
  have ok := low e (by omega) (by omega) fee
  exact bad (not_congr (iff_congr ok Iff.rfl))

private theorem directEdge (f : Form) (t : ℕ) (i : Inv P) (l : Below rate P x)
    (hit : DirectImages (value f t)) (pos : 0<f.constant)
    (lt : 1729*(L*value f t)<rate x) :
    P (value f t) ↔ P (value (upper f) t) := by
  have one := Row314DirectRank.one hit
  rw [upper_value f t pos]
  exact l _ (by omega) (by omega) ((direct hit).trans_lt lt)

private theorem both (i : Inv P) (l : Below rate P x) (g : 1729*(L*a)<rate x)
    (u : 0<b) (v : 0<c) (sm : 1917*b≤a) (sn : 1917*c≤a) : P b ↔ P c := by
  have h (n : ℕ) (p : 0<n) (d : 1917*n≤a) : P n ↔ P 1 := by
    apply interval i l p
    calc
      1917*(L*(1729*n)) = 1729*(L*(1917*n)) := by ring
      _ ≤ 1729*(L*a) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ d)
      _ ≤ rate x := g.le
  exact (h b u sm).trans (h c v sn).symm

def High (b : ℕ) : ℕ := (9*b-2)/16

theorem high_small (r : Band b) : High b<b := by
  have v := (phase r).1
  unfold High
  omega

theorem transfer (i : Inv P) (l : Below rate P x) (r : Band b)
    (h : 1729*(L*High b)<rate x) : Q P b := by
  rcases r with ⟨t,rfl⟩|⟨t,rfl⟩
  · have eq : High (11101833147538+9393093476352*t)=value ⟨6244781145490,5283615080448⟩ t := by
      simp only [High,value];omega
    rw [eq] at h
    have lowFee : 1729*(L*value ⟨1387729143442,1174136684544⟩ t)<rate x :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (by simp only [value];omega))) h
    have hi := directEdge ⟨6244781145490,5283615080448⟩ t i l (.ray31 t) (by decide +kernel) h
    have lo := directEdge ⟨1387729143442,1174136684544⟩ t i l (.ray18 t) (by decide +kernel) lowFee
    have a := labels i (show Match ⟨11101833147538,9393093476352⟩ ⟨6244781145490,5283615080448⟩ 32 28 by decide +kernel) t
    have b' := labels i
      (show Match (upper ⟨11101833147538,9393093476352⟩) (upper ⟨1387729143442,1174136684544⟩) 32 29 by decide +kernel) t
    rw [upper_value ⟨11101833147538,9393093476352⟩ t (by decide +kernel)] at b'
    have gx := labels i
      (show Match (upper ⟨6244781145490,5283615080448⟩) ⟨152632628,129140163⟩ 28 0 by decide +kernel) t
    have gy := labels i (show Match ⟨1387729143442,1174136684544⟩ ⟨457897886,387420489⟩ 29 0 by decide +kernel) t
    have eq := iff_congr (a.trans (hi.trans gx)) (b'.trans (lo.symm.trans gy))
    exact eq.mpr (both i l h (by simp only [value];omega) (by simp only [value];omega)
      (by simp only [value];omega) (by simp only [value];omega))
  · have eq : High (14232864306322+9393093476352*t)=value ⟨8005986172306,5283615080448⟩ t := by
      simp only [High,value];omega
    rw [eq] at h
    have lowFee : 1729*(L*value ⟨1779108038290,1174136684544⟩ t)<rate x :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (by simp only [value];omega))) h
    have hi := directEdge ⟨8005986172306,5283615080448⟩ t i l (.ray35 t) (by decide +kernel) h
    have lo := directEdge ⟨1779108038290,1174136684544⟩ t i l (.ray23 t) (by decide +kernel) lowFee
    have a := labels i (show Match ⟨14232864306322,9393093476352⟩ ⟨8005986172306,5283615080448⟩ 32 28 by decide +kernel) t
    have b' := labels i
      (show Match (upper ⟨14232864306322,9393093476352⟩) (upper ⟨1779108038290,1174136684544⟩) 32 29 by decide +kernel) t
    rw [upper_value ⟨14232864306322,9393093476352⟩ t (by decide +kernel)] at b'
    have gx := labels i
      (show Match (upper ⟨8005986172306,5283615080448⟩) ⟨195679349,129140163⟩ 28 0 by decide +kernel) t
    have gy := labels i (show Match ⟨1779108038290,1174136684544⟩ ⟨587038049,387420489⟩ 29 0 by decide +kernel) t
    have eq := iff_congr (a.trans (hi.trans gx)) (b'.trans (lo.symm.trans gy))
    exact eq.mpr (both i l h (by simp only [value];omega) (by simp only [value];omega)
      (by simp only [value];omega) (by simp only [value];omega))

theorem paid (i : Inv P) (onRow : Band b) (l : Below rate P b) : Q P b := by
  refine transfer i l onRow ?_
  rw [full onRow]
  exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left (high_small onRow) lp)
    (by decide)

theorem off (a : Active rate x) : ¬Band x := by
  obtain ⟨_,P,i,l,no⟩ := a
  exact fun r => no (paid i r l)

/-- The last extra comparison in the 2359 path dominates the other two. -/
abbrev lastFee (k : ℕ) := 8004700929201837202+19698744770118549504*k

theorem small_fee (k : ℕ) : lastFee k < 14564*value focus k := by
  change 8004700929201837202+19698744770118549504*k <
    14564*(549639192458386+1352605460594688*k)
  omega

theorem large_bridge {h : ℕ} {d : Row314EnvelopePaths.Claim}
    (owner : Row314NestedSiblingRule.Owner Extra 2359 d h k)
    (fl : Row314OwnerFloorDiscount.Floor (parent h)) (l : Below rate P x)
    (hi : 1729*lastFee k<rate x) : ExtraAccess P k := by
  obtain ⟨gd,res,ph,picked⟩ := owner
  rintro f ⟨r,pos,dis,a,s⟩
  have m := Row314OwnerFloorDiscount.floor_mark gd res ph fl picked
    (Row314RecursiveTerminalRays.used r k)
  have paid : old (value f k)=value f k := by
    classical
    exact Row314CostlyTerminalLift.at_discount m
  have one := m.1.1
  have free : ¬Band (value f k) := fun y =>
    Row314GraphModularAvoid.disjoint_sound dis k (phase y).2.1
  have le : value f k ≤ lastFee k := Nat.add_le_add a (Nat.mul_le_mul_right k s)
  rw [upper_value f k pos]
  apply l _ (by omega) (by omega)
  rw [unchanged free,Row314CommonSparse.protected_at (by omega),paid]
  omega

theorem shadow (e : Escape b) (z : Link rate x cost b)
    (line : b=549639192458386+1352605460594688*k) : rate x≤1729*lastFee k := by
  obtain ⟨cash,_,h,gd,res,ph,term,_,options⟩ := e
  rcases options with ⟨_,_,_,j,_,ev,_⟩|⟨fl,_,j,pj,bj,_⟩
  · omega
  have je : j=k := by omega
  subst j
  obtain ⟨c,picked,used,_⟩ := term
  have hit : In origin b := by simp only [In,origin];omega
  obtain ⟨ci,cu⟩ := Row314RelayPrice.address ph picked used hit pj line
  have owner : Row314NestedSiblingRule.Owner Extra 2359 c.claim h k := by
    refine ⟨gd,res,ph,?_⟩
    rw [picked,←ci,←cu] <;> rfl
  obtain ⟨P,i,paid,l,no⟩ := z.flip.separated
  have prior := Row314CommonSparse.earlier
    (Row314CommonSparse.protected_at (b:=b) (by omega)) paid
  have f := fl
  rw [pj] at f
  have tag := Row314RelayCatalog.floor_cases f
  by_contra! hi
  subst b
  exact no (Row314RelaySpare.bridge i tag
    (Row314RelayPermit.admitted owner fl cash prior) (large_bridge owner fl l hi))

/-- This interval is required only for genuinely new cases. Every one
has a particular former discounted buyer and a source proof. -/
structure Swap (b x : ℕ) : Prop where
  active : Link rate x cost b
  band : Band b
  source : Escape b
  before : cost b=1729*b
  lower : 1729*b < cost x
  higher : cost x ≤ 1729*(L*High b)
  tight : ∀ k, b=549639192458386+1352605460594688*k → cost x≤1729*lastFee k

theorem track (a : Active rate x) (prior : ¬Active cost x) : ∃! b, Swap b x := by
  obtain ⟨b,z,u⟩ := Row314CriticalTransfer.exists_link a Row314CommonSparse.distinct
  have newX := unchanged (off a)
  have low : cost b < cost x := by
    by_contra! no
    obtain ⟨P,i,_,paid,miss⟩ := z.separated
    exact prior ⟨z.first,P,i,(fun y p r h => paid y p r (h.trans_le no)),miss⟩
  have r : Band b := by
    by_contra miss
    have p := z.first_cost
    rw [newX,unchanged miss] at p
    exact (not_le_of_gt low) p
  have e := Row314RelayPrice.actual z.flip.active r
  have one := Row314DirectRank.one (phase r).2.2
  have pc : cost b=1729*b := by
    rw [Row314CommonSparse.protected_at (by omega),e.1]
  refine ⟨b,⟨z,r,e,pc,pc.symm.trans_lt low,?_,?_⟩,fun y h => u y h.active⟩
  · by_contra! no
    obtain ⟨P,i,_,l,bad⟩ := z.flip.separated
    exact bad (transfer i l r (no.trans_eq newX.symm))
  intro k line
  exact newX.symm.trans_le (shadow e z line)

theorem still (a : Active cost x) (keep : ¬Band x) : Active rate x := by
  obtain ⟨v,P,i,l,no⟩ := a
  refine ⟨v,P,i,?_,no⟩
  intro d dp u h
  exact l d dp u (((monotone d).trans_lt h).trans_eq (unchanged keep))

theorem transfer_iff (v : Valid x)
    (oldProof : ∀ P, Row314CriticalTransfer.Inv P → Below cost P x → Q P x) :
    (∀ P, Row314CriticalTransfer.Inv P → Below rate P x → Q P x) ↔ ¬∃ b, Swap b x := by
  constructor
  · rintro pay ⟨b,s⟩
    obtain ⟨_,P,i,l,bad⟩ := s.active.active
    exact bad (pay P i l)
  intro none P i l
  by_contra no
  have fresh : ¬Active cost x := by
    rintro ⟨_,F,j,q,bad⟩
    exact bad (oldProof F j q)
  exact none (track ⟨v,P,i,l,no⟩ fresh).exists

def Remaining (x : ℕ) : Prop :=
  ¬Band x ∧ (Row314RelayPrice.Remaining x ∨ ∃! b, Swap b x)

theorem necessary (a : Active rate x) : Remaining x := by
  refine ⟨off a,?_⟩
  by_cases prior : Active cost x
  · exact .inl (Row314RelayPrice.remaining prior)
  exact .inr (track a prior)

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ x, Valid x → Remaining x → Below rate ReachesOne x → Q ReachesOne x := by
  constructor
  · intro both x v _ _
    have all := collatz_of_open_steps both.1 both.2
    have xp := v.1
    exact iff_of_true (all x xp) (all (9*x-1) (by omega))
  intro solve
  have pay (n : ℕ) : ∀ d, Valid d → rate d=n → Q ReachesOne d := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro d v eq
      have l : Below rate ReachesOne d := fun y h r cheap =>
        ih _ (cheap.trans_eq eq) y ⟨h,r⟩ rfl
      by_contra bad
      exact bad (solve d v (necessary ⟨v,ReachesOne,reachesOne_shortcut_invariant,l,bad⟩) l)
  apply Row314RelayPrice.open_steps_iff.mpr
  exact fun d v _ _ => pay _ d v rfl

#print axioms full
#print axioms unchanged
#print axioms direct
#print axioms monotone
#print axioms sparse
#print axioms interval
#print axioms transfer
#print axioms paid
#print axioms off
#print axioms small_fee
#print axioms large_bridge
#print axioms shadow
#print axioms track
#print axioms still
#print axioms transfer_iff
#print axioms necessary
#print axioms open_steps_iff
end CollatzConjecture.Row314RelayRestore

namespace CollatzConjecture.Row314RelayTariff
open Row314CriticalOriginal (old L lp Two)
open Row314CriticalTransfer (Inv Link Active Valid Distinct)
open Row314CommonSparse (cost)
open Row314MixedRank (S W Fast)
open Row314CommonRank (Below Guard parent)
open Row314RelayRestore (rate Swap)
open Row314RelayPrice (Band)
open Row314RelaySpare (Need)
open Row314OwnTwoLift (OwnOne subsetWeight subsetFee)
open Row314CostlyTerminalLift (Costly admissible Callback)
open Row314CostedPointed (K)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314TwoFamilyIndependentPointed (fee)
open ThreeRow224Closed (scale)
open ThreeLowPairRank (Q)
open private tariff positive from Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed
open private stock Discounted Residual purchases from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private oldPaid from Collatz.Community.Ledger.Row314CostedPointed
open private ownOne_admissible from Collatz.Community.Ledger.Row314OwnTwoLift
set_option maxRecDepth 80000
set_option maxHeartbeats 45000000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {b c x d : ℕ}

noncomputable abbrev Mark := Costly stock Residual Need
noncomputable local instance : DecidablePred Mark := fun c => Classical.propDecidable (Mark c)
noncomputable abbrev quoteAt := subsetWeight Mark scale fee
  (Row314TariffBottom.ceiling Row314FootRank.high) K

theorem mark (b : ℕ) : Mark b ↔ Discounted b ∧ ¬Band b := by
  constructor
  · rintro ⟨own,h,g,r,ph,⟨term,side⟩,bound⟩
    exact ⟨⟨own,h,g,r,ph,term,bound⟩,side.resolve_right (not_lt_of_ge bound)⟩
  rintro ⟨⟨own,h,g,r,ph,term,bound⟩,outside⟩
  exact ⟨own,h,g,r,ph,⟨term,.inl outside⟩,bound⟩

theorem restore (r : Band b) : quoteAt b=L*b := by
  have free : ¬Mark b := fun m => ((mark b).mp m).2 r
  have eq : quoteAt b=K*stock b := by
    classical
    exact Row314CostlyTerminalLift.at_retained free
  rw [eq,Row314RelayPrice.direct_stock (Row314RelaySpare.phase r).2.2,L,Nat.mul_assoc]

theorem outside (r : ¬Band b) : quoteAt b=old b := by
  classical
  by_cases h : Discounted b
  · have eq : quoteAt b=b := Row314CostlyTerminalLift.at_discount ((mark b).mpr ⟨h,r⟩)
    have prev : old b=b := by
      classical
      exact Row314CostlyTerminalLift.at_discount h
    exact eq.trans prev.symm
  have free : ¬Mark b := fun m => h ((mark b).mp m).1
  have eq : quoteAt b=K*stock b := by
    classical
    exact Row314CostlyTerminalLift.at_retained free
  have prev : old b=K*stock b := by
    classical
    exact Row314CostlyTerminalLift.at_retained h
  exact eq.trans prev.symm

theorem ceiling (x : ℕ) : rate x ≤ 1729*quoteAt x := by
  by_cases r : Band x
  · rw [restore r,Row314RelayRestore.full r]
  rw [outside r,Row314RelayRestore.unchanged r]
  exact Row314CommonSparse.ceiling x

theorem ordinary (r : b%144≠10) : rate b=1729*quoteAt b := by
  by_cases onAxis : Band b
  · rw [restore onAxis,Row314RelayRestore.full onAxis]
  rw [outside onAxis,Row314RelayRestore.unchanged onAxis]
  exact Row314CommonSparse.protected_at r

/-- Local payment at the same input. At a companion-five owner we use
the restricted terminal proof and the former local stock comparison. -/
theorem callback (a : Active quoteAt b) :
    ∃ h, b=parent h ∧ Guard h ∧ Callback Residual Mark h := by
  classical
  obtain ⟨⟨pn,an⟩,P,inv,below,fails⟩ := a
  let C := Row314TariffBottom.ceiling Row314FootRank.high
  have kp : 0<K := Nat.succ_pos _
  have cp : 0<C := (positive 0).trans_le (tariff.bounded 0)
  have bound (x : ℕ) : subsetFee Mark fee K x ≤ K*C := by
    unfold subsetFee
    split
    · exact Nat.mul_pos kp cp
    · exact Nat.mul_le_mul_left _ (tariff.bounded x)
  obtain ⟨h,rfl,guard⟩ := Row314LocalPayment.guarded_step inv (Nat.mul_pos kp cp) bound pn an below fails
  refine ⟨h,rfl,guard,?_⟩
  by_cases hit : Mark (parent h)
  · exact Or.inr hit
  have prior : Below stock P (parent h) :=
    Row314OwnTwoLift.subset_old_below admissible kp (fun g _ => positive (parent g)) hit below
  by_cases res : Residual h
  · rcases Row314CostedPointed.classify guard res with one | comp
    · exact Or.inl ⟨res,one⟩
    exfalso
    apply fails
    apply Row314RelaySpare.restricted inv guard res comp
    intro c term one size
    by_cases smaller : stock c < stock (parent h)
    · obtain ⟨k,eq,_⟩ := ownOne_admissible c one
      exact prior c (by rw [eq]; unfold parent; omega)
        (by rw [eq]; unfold parent; omega) smaller
    exact Row314OwnTwoLift.subset_buy admissible (Nat.lt_succ_self Row314CostedPointed.cap)
      guard hit (positive (parent h)) below c ⟨one,h,guard,res,comp,term,Nat.le_of_not_gt smaller⟩ size
  exact (fails (oldPaid inv tariff (purchases inv) guard res prior)).elim

theorem two (a : Active quoteAt b) : Two quoteAt b := by
  classical
  obtain ⟨h,rfl,_,cb⟩ := callback a
  have one : parent h%576=82 := by
    rcases cb with ⟨_,m⟩|m
    · exact m.1
    exact m.1.1
  refine ⟨one,?_⟩
  by_cases hit : Mark (parent h)
  · exact .inl (Row314CostlyTerminalLift.at_discount hit)
  by_cases r : Band (parent h)
  · exact .inr (restore r)
  have held : Shield (parent h) := by
    rcases (cb.resolve_right hit).1.1 with ⟨_,held⟩|⟨five,_⟩
    · exact held
    change (82+288*h)%576=82 at one
    omega
  have free : ¬Discounted (parent h) := fun m => hit ((mark _).mpr ⟨m,r⟩)
  exact .inr ((outside r).trans (Row314CriticalOriginal.at_shield one held free))

theorem unique_price : Distinct quoteAt := Row314CriticalOriginal.distinct (fun _ a => two a)

theorem sparse_below (inv : Inv P) (low : Below rate P b)
    (at_price : rate b=1917*(L*b)) (s : S b) : Below W P b := by
  classical
  intro x p u lt
  by_contra bad
  have ex : ∃ n, ∃ e, Valid e ∧ W e=n ∧ ¬Q P e := ⟨W x,x,⟨p,u⟩,rfl,bad⟩
  obtain ⟨e,v,eq,miss⟩ := Nat.find_spec ex
  have bound : W e ≤ W x := eq.trans_le (Nat.find_min' ex ⟨x,⟨p,u⟩,rfl,bad⟩)
  have wa : Active W e := by
    refine ⟨v,P,inv,?_,miss⟩
    intro f fp fa fl
    by_contra failed
    exact Nat.find_min ex (fl.trans_eq eq) ⟨f,⟨fp,fa⟩,rfl,failed⟩
  obtain ⟨h,rate_e,_⟩ := Row314MixedRank.active wa
  have cheap := bound.trans_lt lt
  rw [rate_e,Row314MixedRank.inside s] at cheap
  apply miss
  apply low e v.1 v.2
  rw [at_price]
  exact (Row314RelayRestore.sparse h).trans_lt (Nat.mul_lt_mul_of_pos_left
    (Nat.mul_lt_mul_of_pos_left cheap lp) (by decide))

structure Table (b : ℕ) : Prop where
  active : Active W b
  support : S b
  slow : ¬Fast b
  fee : rate b=1917*(L*b)

theorem classify (a : Active rate b) :
    (Active quoteAt b ∧ rate b=1729*quoteAt b) ∨ Table b := by
  have off := Row314RelayRestore.off a
  obtain ⟨v,P,i,l,no⟩ := a
  rcases (ceiling b).eq_or_lt with eq|lt
  · have low : Below quoteAt P b := by
      intro d dp du h
      exact l d dp du ((ceiling d).trans_lt
        ((Nat.mul_lt_mul_of_pos_left h (by decide : (0:ℕ)<1729)).trans_eq eq.symm))
    exact .inl ⟨⟨v,P,i,low,no⟩,eq⟩
  rw [Row314RelayRestore.unchanged off,outside off] at lt
  have s : S b := by
    by_contra n
    unfold cost at lt
    rw [if_neg n] at lt
    omega
  have eq : rate b=1917*(L*b) := by
    rw [Row314RelayRestore.unchanged off]
    unfold cost at lt ⊢
    rw [if_pos s] at lt ⊢
    omega
  have hit : Active W b := ⟨v,P,i,sparse_below i l eq s,no⟩
  exact .inr ⟨hit,s,(Row314MixedRank.active hit).2.2,eq⟩

theorem split_prices (a : Active quoteAt b) (d : ℕ) :
    1729*quoteAt b≠1917*(L*d) := by
  obtain ⟨r,x|x⟩ := two a
  · rw [x,show L*d=4*((Row314CostedPointed.K*2^28)*d) by unfold L; ring]
    omega
  rw [x]
  intro eq
  have f : L*(1729*b)=L*(1917*d) := by
    rw [mul_left_comm L 1729,mul_left_comm L 1917]
    exact eq
  have := Nat.eq_of_mul_eq_mul_left lp f
  omega

theorem distinct : Distinct rate := by
  intro b d a f eq
  rcases classify a with ⟨x,xp⟩|x <;> rcases classify f with ⟨y,yp⟩|y
  · rw [xp,yp] at eq
    exact unique_price x y (by omega)
  · rw [xp,y.fee] at eq
    exact (split_prices x _ eq).elim
  · rw [x.fee,yp] at eq
    exact (split_prices y _ eq.symm).elim
  rw [x.fee,y.fee] at eq
  exact Nat.eq_of_mul_eq_mul_left lp (by omega)

theorem same (a : Active cost x) (r : ¬Band x) : Link rate x cost x := by
  obtain ⟨v,P,i,l,bad⟩ := a
  have q : Below rate P x := by
    intro d z u lt
    exact l d z u (((Row314RelayRestore.monotone d).trans_lt lt).trans_eq
      (Row314RelayRestore.unchanged r))
  exact ⟨v,v,⟨P,i,q,l,bad⟩,.inl ⟨fun _ _ _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl⟩⟩

theorem fresh (s : Swap b x) : ¬Active cost x := by
  intro a
  have n := Row314RelayRestore.off s.active.active
  have e := (same a n).unique s.active Row314CommonSparse.distinct
  exact n (e.symm ▸ s.band)

theorem pairing (r : Band b) (a : Active cost b) : ∃! x, Swap b x := by
  obtain ⟨x,z,_⟩ := Row314CriticalTransfer.exists_link a distinct
  have now := z.flip.active
  have outsideX := Row314RelayRestore.off now
  have newX : ¬Active cost x := by
    intro hit
    have eq := z.flip.unique (same hit outsideX) Row314CommonSparse.distinct
    exact outsideX (eq ▸ r)
  obtain ⟨c,s,_⟩ := Row314RelayRestore.track now newX
  have e := s.active.unique z.flip Row314CommonSparse.distinct
  subst c
  exact ⟨x,s,fun y h => h.active.flip.unique z distinct⟩

theorem old_sources (a : Active rate x) :
    Table x ∨ ∃ h, x=parent h ∧ Guard h ∧
      Row314CostlyTerminalLift.Callback Residual Discounted h := by
  rcases classify a with ⟨hit,_⟩|s
  · obtain ⟨h,e,gd,cb⟩ := callback hit
    refine .inr ⟨h,e,gd,?_⟩
    rcases cb with c|c
    · exact .inl c
    exact .inr ((mark _).mp c).1
  exact .inl s

/-- The exact outstanding cases consist of the old off-line callers and
the uniquely paired replacements for earlier line callers. -/
def Required (x : ℕ) : Prop :=
  ¬Band x ∧ (Row314RelayPrice.Remaining x ∨ ∃! b, Swap b x) ∧
    (Table x ∨ ∃ h, x=parent h ∧ Guard h ∧
      Row314CostlyTerminalLift.Callback Residual Discounted h)

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ x, Valid x → Required x → Below rate ReachesOne x → Q ReachesOne x := by
  rw [Row314RelayRestore.open_steps_iff]
  refine ⟨fun all x v r => all x v ⟨r.1,r.2.1⟩,?_⟩
  intro all x v r l
  by_contra bad
  have a : Active rate x := ⟨v,ReachesOne,
    OneFamilyChainEndToEnd.reachesOne_shortcut_invariant,l,bad⟩
  exact bad (all x v ⟨r.1,r.2,old_sources a⟩ l)

#print axioms mark
#print axioms restore
#print axioms outside
#print axioms ceiling
#print axioms ordinary
#print axioms callback
#print axioms two
#print axioms unique_price
#print axioms sparse_below
#print axioms classify
#print axioms split_prices
#print axioms distinct
#print axioms same
#print axioms fresh
#print axioms pairing
#print axioms old_sources
#print axioms open_steps_iff
end CollatzConjecture.Row314RelayTariff
