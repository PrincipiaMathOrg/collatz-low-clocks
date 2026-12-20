import Collatz.Community.Ledger.BalancedTailTransplant
import Collatz.Community.Ledger.SparseRow6138Meeting

/-!
# Transplanting live source tails at every large meeting grade on row 6138

For each grade g≥21, a single ternary class of meeting targets is compatible
with literal request 6138. Copying a live input's first h parities into that
class pays the request's entire binary-length test. The resulting physical
parent is at most the target, and its first synchronized meeting is at g+18.
-/

namespace CollatzConjecture.SparseRow6138Transplant

open Function BalancedTailTransplant TriplingOneFamilySparseRequests TriplingMersenneSupport
open SparseRow6138Meeting (FirstMeeting row row_at coordinates source_coordinate first_meeting)
open TriplingProfile214ThickOriginalS (T odd_run_endpoint odd_run_survives even_step odd_step)

/-- The fixed ternary modulus of the target at grade g. -/
def modulus (g : ℕ) := 3^(g+8)

/-- A target class with the two required ternary residues. -/
def Address (g r : ℕ) : Prop := ∃ a<243,
    2^(g-9)*a ≡ 329 [MOD 243] ∧ 4*r ≡ 3^(g+3)*a+3 [MOD modulus g]

private theorem split_modulus (g : ℕ) : modulus g=3^(g+3)*243 := by
  rw [modulus,show g+8=(g+3)+5 by omega,pow_add,show (3:ℕ)^5=243 by decide]

private theorem solve_mul {a q : ℕ} (co : a.Coprime q) (b : ℕ) :
    ∃ x, a*x ≡ b [MOD q] := by
  let z:=Nat.chineseRemainder co 0 b
  obtain ⟨x,hx⟩ := Nat.modEq_zero_iff_dvd.mp z.prop.1
  exact ⟨x,hx ▸ z.prop.2⟩

theorem exists_address (g : ℕ) : ∃ r < modulus g, Address g r := by
  obtain ⟨a,ha⟩ := solve_mul ((by decide : Nat.Coprime 2 243).pow_left (g-9)) 329
  let b:=a%243
  have bsmall : b<243 := Nat.mod_lt _ (by decide)
  have bp : b≡a [MOD 243] := Nat.mod_modEq _ _
  have ab : 2^(g-9)*b ≡ 329 [MOD 243] := (bp.mul_left _).trans ha
  have qp : 0 < modulus g := by unfold modulus;positivity
  obtain ⟨r,hr⟩ := solve_mul ((by decide : Nat.Coprime 4 3).pow_right (g+8)) (3^(g+3)*b+3)
  change 4*r ≡ 3^(g+3)*b+3 [MOD modulus g] at hr
  exact ⟨r%modulus g,Nat.mod_lt _ qp,b,bsmall,ab,((Nat.mod_modEq _ _).mul_left 4).trans hr⟩

/-- A single class can be used for every incoming live source at a fixed grade. -/
noncomputable def residue (g : ℕ) : ℕ := Classical.choose (exists_address g)

theorem residue_spec (g : ℕ) : residue g < modulus g ∧ Address g (residue g) :=
  Classical.choose_spec (exists_address g)

private theorem cofactor {g r t : ℕ} (addr : Address g r) (big : modulus g≤t)
    (phase : t ≡ r [MOD modulus g]) :
    ∃ w, 0<w ∧ 3^(g+3)*w+3=4*t ∧ 2^(g-9)*w ≡ 329 [MOD 243] := by
  obtain ⟨a,asmall,wa,ra⟩ := addr
  have rel := (phase.mul_left 4).trans ra
  have ap : 0<3^(g+3) := by positivity
  have f := Nat.mul_le_mul_left (3^(g+3)) asmall.le
  have aq := split_modulus g
  have qp : 1 ≤ modulus g := Nat.succ_le_of_lt (by unfold modulus;positivity)
  have lim : 3^(g+3)*a+3≤4*t := by omega
  obtain ⟨k,eqn⟩ := (Nat.modEq_iff_exists_eq_add lim).mp rel.symm
  let w:=a+243*k
  have full : 3^(g+3)*w+3=4*t := by rw [eqn,aq];dsimp only [w];ring
  have wp : 0<w := by
    by_contra! no
    have wz : w=0 := by omega
    rw [wz,Nat.mul_zero] at full
    omega
  have we : w≡a [MOD 243] := (Nat.modEq_iff_exists_eq_add (show a≤w from Nat.le_add_right _ _)).mpr ⟨k,rfl⟩ |>.symm
  exact ⟨w,wp,full,(we.mul_left _).trans wa⟩

private theorem parent_of_grade {g w : ℕ} (deep : 21≤g) (wp : 0<w)
    (req : 2^(g-9)*w ≡ 329 [MOD 243]) :
    ∃ s, 27*parent row s+7282=2^(16+g)*w := by
  have a : 2^9≤2^(g-9) := Nat.pow_le_pow_right (by decide) (by omega)
  have f := a.trans (Nat.le_mul_of_pos_right _ wp)
  obtain ⟨s,eqn⟩ := (Nat.modEq_iff_exists_eq_add (by omega : 329≤2^(g-9)*w)).mp req.symm
  refine ⟨s,?_⟩
  change 27*(408866698+301989888*s)+7282=_
  have e : 16+g=25+(g-9) := by omega
  rw [e,pow_add,Nat.mul_assoc,eqn]
  ring

private theorem growth {g : ℕ} (deep : 21≤g) : 131072*2^g ≤ 3^(g+3) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le deep
  rw [show 21+d+3=24+d by omega,pow_add 3,pow_add 2,←Nat.mul_assoc]
  exact Nat.mul_le_mul (by decide +kernel) (Nat.pow_le_pow_left (by decide) _)

private theorem space {g w t : ℕ} (deep : 21≤g) (crest : 3^(g+3)*w+3=4*t) :
    8192*(2^(g+2)*w-1)<t := by
  have charge := Nat.mul_le_mul_right w (growth deep)
  rw [Nat.mul_assoc] at charge
  rw [pow_add,show 2^g*2^2*w=4*(2^g*w) by ring]
  omega

private theorem size_bound {g r n h t w : ℕ} (ch : Chart (modulus g) r n h t)
    (crest : 3^(g+3)*w+3=4*t) : Nat.size (2^(g+2)*w-1)≤h+g+13 := by
  have ap : 0<3^(g+3) := by positivity
  have top := Nat.mul_lt_mul_of_pos_left ch.target_hi (by decide : 0<4)
  rw [split_modulus] at top
  have norm : 4*(2*(3^(g+3)*243)*2^h)=3^(g+3)*(1944*2^h) := by ring
  rw [norm] at top
  have lo : 3^(g+3)*w < 3^(g+3)*(1944*2^h) := by omega
  have sw := Nat.lt_of_mul_lt_mul_left lo
  have loose : 1944*2^h≤2048*2^h := Nat.mul_le_mul_right _ (by decide)
  have bound := Nat.mul_lt_mul_of_pos_left (sw.trans_le loose) (by positivity : 0<2^(g+2))
  apply Nat.size_le.mpr
  calc
    _ ≤ 2^(g+2)*w := Nat.sub_le _ _
    _ < _ := bound
    _ = 2^(h+g+13) := by rw [show h+g+13=(g+2)+(11+h) by omega,pow_add 2 (g+2),pow_add 2 11,show (2:ℕ)^11=2048 by decide]

private theorem physical_source {g w t : ℕ} (wp : 0<w) (space : 8192*(2^(g+2)*w-1)<t)
    (crest : 3^(g+3)*w+3=4*t) :
    (∀ i≤g+4, 2^(g+2)*w-1≤T^[i] (2^(g+2)*w-1)) ∧
    T^[g+4] (2^(g+2)*w-1)=t-1 ∧ 9*3^g*w%4=3 ∧ (27*3^g*w-1)/4=t-1 := by
  let c:=3^(g+2)*w
  have relation : 3*c+3=4*t := by
    rw [←crest,show g+3=(g+2)+1 by omega,pow_succ];dsimp only [c];ring
  let a:=c/4
  have shape : c=4*a+3 := by dsimp only [a];omega
  have endpoint := odd_run_endpoint (g+2) w wp
  change T^[g+2] (2^(g+2)*w-1)=c-1 at endpoint
  have next : T^[g+3] (2^(g+2)*w-1)=2*a+1 := by
    rw [show g+3=(g+2)+1 by omega,iterate_succ_apply',endpoint,show c-1=2*(2*a+1) by omega,even_step]
  have last : T^[g+4] (2^(g+2)*w-1)=t-1 := by
    rw [show g+4=(g+3)+1 by omega,iterate_succ_apply',next,odd_step];omega
  have cval : 9*3^g*w=c := by dsimp only [c];rw [pow_add];ring
  have aval : 27*3^g*w=3*c := by rw [←cval];ring
  refine ⟨?_,last,by rw [cval];omega,by rw [aval];omega⟩
  intro i lim
  by_cases early : i≤g+2
  · exact odd_run_survives _ _ wp i early
  have opts : i=g+3 ∨ i=g+4 := by omega
  rcases opts with rfl | rfl
  · rw [next];omega
  · rw [last];omega

/-- The row parameter and exact odd cofactor for every transplanted target.
The two arithmetic equalities identify the target and the physical parent. -/
theorem transfer_row {g r n h t : ℕ} (deep : 21≤g) (addr : Address g r)
    (ch : Chart (modulus g) r n h t) (live : drops n (Nat.size n) n=false) :
    ∃ s w, w%2=1 ∧ 3^(g+3)*w+3=4*t ∧ 27*parent row s+7282=2^(16+g)*w ∧
      S (parent row s) ∧ parent row s≤t ∧ FirstMeeting (parent row s) (g+18) (t-1) := by
  have large := (Nat.le_mul_of_pos_right (modulus g) (by positivity : 0<2^h)).trans ch.target_lo
  obtain ⟨w,wp,crest,req⟩ := cofactor addr large ch.ternary
  obtain ⟨s,chart⟩ := parent_of_grade deep wp req
  have sw := space deep crest
  have len := size_bound ch crest
  obtain ⟨head,endpoint,phase,center⟩ := physical_source wp sw crest
  have qlo : 2 ≤ modulus g := by
    unfold modulus
    exact (by decide : 2≤3^1).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have survives := complete_from_size ch qlo sw live (by omega : Nat.size (2^(g+2)*w-1)≤h+(g+4)+10)
    head endpoint
  have src := source_coordinate chart
  have sp : S (parent row s) := by
    apply sparse_of_request (List.mem_of_getElem? row_at) (by decide)
    · rw [(coordinates s).1];omega
    · rw [src];exact survives
  have cap := (coordinates s).2
  rw [←src] at sw
  have srcpos : 0<source row s := by change 0<673791+497664*s;omega
  have hit := first_meeting wp chart phase
  rw [center] at hit
  have odd : w%2=1 := by
    by_contra! no
    have ev : w=2*(w/2) := by omega
    have mul : 3^(g+3)*w=2*(3^(g+3)*(w/2)) := calc
      3^(g+3)*w = 3^(g+3)*(2*(w/2)) := congrArg (3^(g+3)*·) ev
      _ = _ := by ring
    rw [mul] at crest
    omega
  exact ⟨s,w,odd,crest,chart,sp,by omega,hit⟩

/-- Every live source in the chosen chart produces a literal sparse parent
at the original cutoff, with exactly the required first synchronized clock. -/
theorem transfer {g n h t : ℕ} (deep : 21≤g)
    (ch : Chart (modulus g) (residue g) n h t) (live : drops n (Nat.size n) n=false) :
    ∃ b, 0<b ∧ S b ∧ b≤t ∧ FirstMeeting b (g+18) (t-1) := by
  obtain ⟨s,_,_,_,_,sp,cap,hit⟩ := transfer_row deep (residue_spec g).2 ch live
  have pos : 0<parent row s := by rw [(coordinates s).1];omega
  exact ⟨parent row s,pos,sp,cap,hit⟩

#print axioms exists_address
#print axioms residue_spec
#print axioms transfer_row
#print axioms transfer
end CollatzConjecture.SparseRow6138Transplant
