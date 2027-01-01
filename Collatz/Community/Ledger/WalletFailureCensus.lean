import Collatz.Community.Ledger.WalletNaturalFare
import Collatz.Community.Ledger.WalletFirstCut
import Collatz.Community.Ledger.WalletInvoiceGap

/-! Actual failure tuples and an elementary count in a translated interval.
The invoice list is generated from WalletChartFaultTables.entry. The block
injection adapts n-76ff07de56, with separate small-buyer cutoffs, no
orientation factor, and an exact ceiling even on an empty interval. -/

namespace CollatzConjecture.WalletFailureCensus
open WalletCriticalSampleCheck (Row S axis)
open WalletChartNaturalPrice (W D Match)
open WalletLadderWords (C)
open WalletClockFailureTimes (Failure K L)
open WalletChartFaultTables (entry Mem)
open WalletChartAllMembers (Funded)
open WalletChartSlopeEquality (power)
open WalletFarClockPhysical (bval num den)
open WalletFirstCut (bot right)
open WalletPumpedContacts (clock)
open WalletDefectMultiplicity
set_option maxHeartbeats 3500000
set_option maxRecDepth 10000

abbrev Invoice := ℕ × ℕ

def rows (z : Row) : List Invoice :=
  (List.range 7).flatMap fun g =>
    let a := entry z g
    (List.range a.2.2).map fun i => (g,a.1+a.2.1*i)

def eligible (z : Row) (r : ℕ) (p : Invoice) : Bool :=
  decide ((W*axis z r + p.2) % (2^p.1*D) = (2^p.1*170422476850) % (2^p.1*D))

def invoices (z : Row) (R : ℕ) := (rows z).filter (eligible z (R%3))

theorem row_sizes : (rows .r29).length = 0 ∧ (rows .r40).length = 23 ∧
    (rows .k24).length = 64 := by decide +kernel

theorem residue_sizes :
    (invoices .r40 0).length = 8 ∧ (invoices .r40 1).length = 7 ∧
    (invoices .r40 2).length = 8 ∧
    ∀ r : Fin 3, (invoices .k24 r).length = 64 := by decide +kernel

theorem list_size (z : Row) (R : ℕ) :
    (invoices z R).length =
      (match z with
       | .r29 => 0
       | .r40 => if R%3 = 1 then 7 else 8
       | .k24 => 64) := by
  have ids : invoices z R = invoices z (R%3) := by unfold invoices;rw [Nat.mod_mod]
  rw [ids]
  have hh := residue_sizes
  cases z
  · have e := List.length_filter_le (eligible .r29 (R%3%3)) (rows .r29)
    unfold invoices
    rw [row_sizes.1] at e
    exact Nat.eq_zero_of_le_zero e
  · have h : R%3=0 ∨ R%3=1 ∨ R%3=2 := by omega
    rcases h with h|h|h <;> rw [h]
    · exact hh.1
    · exact hh.2.1
    exact hh.2.2.1
  exact hh.2.2.2 ⟨R%3,by omega⟩

theorem row_mem {z : Row} {g d : ℕ} (hit : Mem z g d) : (g,d) ∈ rows z := by
  have bound := (WalletChartFaultTables.digits hit).1
  refine List.mem_flatMap.mpr ⟨g,List.mem_range.mpr bound,?_⟩
  let a := entry z g
  change a.1 ≤ d ∧ (d-a.1)%a.2.1=0 ∧ d < a.1+a.2.1*a.2.2 at hit
  have e := Nat.mod_add_div (d-a.1) a.2.1
  rw [hit.2.1,zero_add] at e
  have within : (d-a.1)/a.2.1 < a.2.2 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=a.2.1)
    rw [e]
    omega
  refine List.mem_map.mpr ⟨_,List.mem_range.mpr within,?_⟩
  change (g,a.1+a.2.1*((d-a.1)/a.2.1))=(g,d)
  rw [e,Nat.add_sub_of_le hit.1]

theorem supports {z R g u d} (hit : Mem z g d)
    (bill : 2^g*C u = W*axis z R + d) :
    (g,d) ∈ invoices z R := by
  refine List.mem_filter.mpr ⟨row_mem hit,?_⟩
  have cap := (WalletChartFaultTables.digits hit).1
  have div : 2^g*D ∣ W*S z*3 := by
    have cases7 : ∀ j : Fin 7, 2^j.val*D ∣ W*S z*3 := by cases z <;> decide +kernel
    exact cases7 ⟨g,cap⟩
  obtain ⟨k,hk⟩ := div
  have row : W*axis z R + d = (W*axis z (R%3)+d) + 2^g*D*(k*(R/3)) := by
    unfold axis
    linear_combination (R/3)*hk - (W*S z) * Nat.mod_add_div R 3
  have donor : 2^g*C u = 2^g*170422476850 + 2^g*D*u := by
    unfold C D
    ring
  rw [row,donor] at bill
  have residue := congrArg (fun x : ℕ => x % (2^g*D)) bill
  simp only [Nat.add_mul_mod_self_left] at residue
  exact decide_eq_true residue.symm

private theorem make_pair {s l X Z : ℤ} {j k h a m F G H g : ℕ}
    (mf : 0 < F) (mg : 0 < G) (hs : 0 < H)
    (x : WalletPositiveFareFloor.Path j k X s)
    (y : WalletPositiveFareFloor.Path j h Z l)
    (link : a*(G*3^h) = m*a*(F*3^k))
    (strict : 2^g*D*a*2^j < W*H*F*3^k) :
    Pair s l X Z m (rate a H F g) (rate a H G g) j := by
  have eq : (a:ℝ)*(G*3^h) = m*(a:ℝ)*(F*3^k) := by exact_mod_cast link
  have low : (2:ℝ)^g*61917364224*a*2^j < 2^30*(H:ℝ)*F*3^k := by
    unfold W D at strict
    exact_mod_cast strict
  refine ⟨k,h,rate a H F g*2^j/3^k,x,y,?_,?_,?_⟩
  · exact div_mul_cancel₀ _ (by positivity)
  · unfold rate
    field_simp
    linear_combination eq
  unfold rate
  field_simp
  linarith only [low]

theorem link_rate {z b R j h k u g}
    (p : Match z b R j h k (u:ℕ)) (fit : Funded z b j h k g)
    (debt : W*axis z R ≤ 2^g*C u) :
    WalletChartNaturalPorts.slope z b * (3^25*3^k) =
    WalletChartNaturalPorts.slope z (!b) * (3^19*3^h) := by
  have par := WalletChartSlopeEquality.balance p fit debt
  simpa only [pow_add,WalletChartSlopeEquality.slope_pow,Nat.mul_assoc]
    using congrArg (fun v => (3:ℕ)^v) par

theorem hit40 {b R j h k u g}
    (p : Match .r40 b R j h k (u:ℕ)) (fit : Funded .r40 b j h k g)
    (debt : W*axis .r40 R ≤ 2^g*C u) : Hit40 R u g j b := by
  have link := link_rate p fit debt
  have lo := p.1
  have hi := p.2
  have s : (WalletChartNaturalPorts.owner .r40 false R:ℤ)+1=small40 R := by
    change ((40125677255+31381059609*R:ℕ):ℤ)+1=_
    unfold small40
    push_cast
    ring
  have l : (WalletChartNaturalPorts.owner .r40 true R:ℤ)+1=large40 R := by
    change ((120377031761+94143178827*R:ℕ):ℤ)+1=_
    unfold large40
    push_cast
    ring
  cases b
  · rw [s] at lo
    rw [show (!false)=true by rfl,l] at hi
    have hit := make_pair (m:=3) (a:=31381059609) (F:=3^19) (G:=3^25)
      (H:=21134460321792) (g:=g) (by decide) (by decide) (by decide) lo hi link fit.1
    simp only [Nat.cast_ofNat,Nat.cast_pow] at hit
    exact hit
  rw [l] at lo
  rw [show (!true)=false by rfl,s] at hi
  have hit := make_pair (m:=3) (a:=31381059609) (F:=3^25) (G:=3^19)
    (H:=21134460321792) (g:=g) (by decide) (by decide) (by decide) hi lo link.symm fit.2
  simp only [Nat.cast_ofNat,Nat.cast_pow] at hit
  exact hit
theorem hit24 {b R j h k u g}
    (p : Match .k24 b R j h k (u:ℕ)) (fit : Funded .k24 b j h k g)
    (debt : W*axis .k24 R ≤ 2^g*C u) : Hit24 R u g j b := by
  have link := link_rate p fit debt
  have lo := p.1
  have hi := p.2
  have s : (WalletChartNaturalPorts.owner .k24 false R:ℤ)+1=small24 R := by
    change ((1271515240688+2541865828329*R:ℕ):ℤ)+1=_
    unfold small24
    push_cast
    ring
  have l : (WalletChartNaturalPorts.owner .k24 true R:ℤ)+1=large24 R := by
    change ((2780803831384565+5559060566555523*R:ℕ):ℤ)+1=_
    unfold large24
    push_cast
    ring
  cases b
  · rw [s] at lo
    rw [show (!false)=true by rfl,l] at hi
    have hit := make_pair (m:=2187) (a:=2541865828329) (F:=3^19) (G:=3^25)
      (H:=779100745302540288) (g:=g) (by decide) (by decide) (by decide) lo hi link fit.1
    simp only [Nat.cast_ofNat,Nat.cast_pow] at hit
    exact hit
  rw [l] at lo
  rw [show (!true)=false by rfl,s] at hi
  have hit := make_pair (m:=2187) (a:=2541865828329) (F:=3^25) (G:=3^19)
    (H:=779100745302540288) (g:=g) (by decide) (by decide) (by decide) hi lo link.symm fit.2
  simp only [Nat.cast_ofNat,Nat.cast_pow] at hit
  exact hit

theorem unique_pair {z b c R i j h k a l u g}
    (p : Match z b R i h k (u:ℕ)) (fit : Funded z b i h k g)
    (q : Match z c R j a l (u:ℕ)) (other : Funded z c j a l g)
    (debt : W*axis z R ≤ 2^g*C u) : i=j ∧ b=c := by
  cases z
  · obtain ⟨d,eq⟩ := Nat.exists_eq_add_of_le debt
    exact (WalletChartFaultTables.no29 g d (WalletChartAllMembers.fault p fit eq)).elim
  · exact WalletDefectMultiplicity.row40 debt (hit40 p fit debt) (hit40 q other debt)
  exact WalletDefectMultiplicity.k24 debt (hit24 p fit debt) (hit24 q other debt)

theorem unique_failure (f t : Failure) (row : f.z = t.z)
    (buyer : f.R = t.R) (save : f.g = t.g) (donor : f.u = t.u) :
    f.b = t.b ∧ f.j = t.j := by
  rcases f with ⟨z,b,R,j,h,k,u,g,p,fit,debt⟩
  rcases t with ⟨z',c,R',i,a,l,u',g',q,other,_⟩
  dsimp only at row buyer save donor ⊢
  subst z' R' g' u'
  exact (unique_pair p fit q other debt).symm

def invoice (f : Failure) : Invoice := (f.g,2^f.g*C f.u - W*axis f.z f.R)

theorem bill_eq (f : Failure) : 2^f.g*C f.u = W*axis f.z f.R + (invoice f).2 := by
  exact (Nat.add_sub_of_le f.debt).symm

theorem listed (f : Failure) : invoice f ∈ invoices f.z f.R :=
  supports (WalletChartAllMembers.fault f.matched f.funded (bill_eq f)) (bill_eq f)

theorem same_invoice (f t : Failure) (row : f.z = t.z)
    (buyer : f.R = t.R) (bill : invoice f = invoice t) :
    f.u = t.u ∧ f.b = t.b ∧ f.j = t.j ∧ L f = L t := by
  have g : f.g = t.g := congrArg Prod.fst bill
  have v := bill_eq f
  rw [row,buyer,bill,g,←bill_eq t] at v
  have costs := Nat.mul_left_cancel (by positivity) v
  have u : f.u = t.u := by unfold C at costs;omega
  obtain ⟨b,j⟩ := unique_failure f t row buyer g u
  exact ⟨u,b,j,by unfold L; rw [j,g,row]⟩

/-- Cover the whole tuple, so the bound applies even before identifying
different invoices that happen to have the same normalized time. -/
abbrev Record := ℕ × ℕ × Bool × ℕ × ℤ

def record (f : Failure) : Record := (f.g,f.u,f.b,f.j,L f)

noncomputable def decode (z : Row) (R : ℕ) (q : Invoice) : Record := by
  classical
  exact if h : ∃ f : Failure, f.z=z ∧ f.R=R ∧ invoice f=q then
    record h.choose else (0,0,false,0,0)

noncomputable def table (z : Row) (R : ℕ) : Finset Record :=
  (invoices z R).toFinset.image (decode z R)

theorem covered (f : Failure) : record f ∈ table f.z f.R := by
  classical
  refine Finset.mem_image.mpr ⟨invoice f,List.mem_toFinset.mpr (listed f),?_⟩
  have a : ∃ t : Failure, t.z=f.z ∧ t.R=f.R ∧ invoice t=invoice f := ⟨f,rfl,rfl,rfl⟩
  unfold decode
  rw [dite_eq_left a]
  obtain ⟨z,r,i⟩ := a.choose_spec
  have g : a.choose.g = f.g := congrArg Prod.fst i
  obtain ⟨u,b,j,l⟩ := same_invoice a.choose f z r i
  unfold record
  rw [g,u,b,j,l]

theorem table_bound (z : Row) (R : ℕ) :
    (table z R).card ≤ (invoices z R).length :=
  Finset.card_image_le.trans (List.toFinset_card_le _)

theorem multiplicities (R : ℕ) :
    (table .r29 R).card = 0 ∧
    (table .r40 R).card ≤ (if R%3=1 then 7 else 8) ∧
    (table .k24 R).card ≤ 64 := by
  have h := table_bound .r29 R
  have f := table_bound .r40 R
  have g := table_bound .k24 R
  rw [list_size] at h f g
  exact ⟨Nat.eq_zero_of_le_zero h,f,g⟩

noncomputable def times (z : Row) (U : ℕ) : Finset ℤ :=
  (Finset.range U).biUnion fun R => (table z R).image (fun x => x.2.2.2.2)

theorem present (f : Failure) {U : ℕ} (lt : f.R < U) : L f ∈ times f.z U :=
  Finset.mem_biUnion.mpr ⟨f.R,Finset.mem_range.mpr lt,
    Finset.mem_image.mpr ⟨record f,covered f,rfl⟩⟩

theorem time_count (z : Row) (U w : ℕ) (bound : ∀ R, (table z R).card ≤ w) :
    (times z U).card ≤ U*w := by
  unfold times
  simpa only [Finset.card_range] using
    Finset.card_biUnion_le_card_mul (Finset.range U)
      (fun R => (table z R).image (fun x => x.2.2.2.2)) w
      (fun r _ => Finset.card_image_le.trans (bound r))

noncomputable def both (U V : ℕ) : Finset ℤ := times .r40 U ∪ times .k24 V

theorem small_bound (U V : ℕ) : (both U V).card ≤ 8*U+64*V := by
  have a := time_count .r40 U 8 (fun r => (multiplicities r).2.1.trans (by split <;> decide))
  have b := time_count .k24 V 64 (fun r => (multiplicities r).2.2)
  have t := Finset.card_union_le (times .r40 U) (times .k24 V)
  unfold both
  omega

theorem small_buyers (U : ℕ) : (both U U).card ≤ 72*U := by
  have t := small_bound U U
  omega

theorem not29 (f : Failure) : f.z ≠ .r29 := by
  intro h
  have p := covered f
  rw [h] at p
  exact (Nat.ne_of_gt (Finset.card_pos.mpr ⟨_,p⟩)) (multiplicities f.R).1

/-- A dyadic precision T is available as soon as the row's buyer
coordinate is large enough. -/
def Large (f : Failure) (T : ℕ) : Prop := right f.z * T ≤ bot f.z f.R

def Band (k l T : ℕ) : Prop := 2^l < (3:ℕ)^k ∧ T*3^k < (T+1)*2^l

theorem normalized (f : Failure) {T : ℕ} (big : Large f T) :
    Band (K f).toNat (L f).toNat T := by
  have pos := WalletInvoiceGap.first_possible f
  let c := 2^(clock f.z+10)*3^bval f.z f.b
  have d1 : num f.z f.b f.j f.g = c*2^(L f).toNat := by
    dsimp [num,c]
    rw [mul_right_comm,←pow_add]
    have eq : clock f.z + 10 + (L f).toNat = f.j + f.g := by unfold L at *;omega
    rw [eq]
  have d2 : den f.z f.h = c*3^(K f).toNat := by
    dsimp [den,c]
    rw [mul_assoc,←pow_add]
    have eq : bval f.z f.b + (K f).toNat = f.h + 9 := by unfold K at *;omega
    rw [eq]
  have fund := f.funded.1
  change 2^f.g*D*WalletChartNaturalPorts.slope f.z f.b*2^f.j <
    W*S f.z*3^19*3^f.h at fund
  rw [WalletFarClockPhysical.norm_num',WalletFarClockPhysical.norm_den,d1,d2] at fund
  have strict := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_right fund)
  have prox := WalletFirstCut.close f.matched f.funded f.debt
  rw [d1,d2,mul_left_comm (bot f.z f.R) c,mul_left_comm (_+_) c] at prox
  have near := Nat.lt_of_mul_lt_mul_left prox
  refine ⟨strict,?_⟩
  unfold Large at big
  apply Nat.lt_of_mul_lt_mul_left (a:=right f.z)
  obtain ⟨gap,eq⟩ := Nat.exists_eq_add_of_le strict.le
  rw [eq] at near ⊢
  linear_combination near + gap*big

private theorem integer_gap {x y T : ℕ} (cap : x ≤ T)
    (lo : T*x < (T+1)*y) (hi : T*y < (T+1)*x) : y=x := by
  rcases lt_trichotomy x y with a|a|a
  · have h := Nat.mul_le_mul_left T (show x+1 ≤ y by omega)
    rw [Nat.mul_add,Nat.mul_one] at h
    rw [Nat.add_mul,Nat.one_mul] at hi
    omega
  · exact a.symm
  have h := Nat.mul_le_mul_left T (show y+1 ≤ x by omega)
  rw [Nat.mul_add,Nat.mul_one] at h
  rw [Nat.add_mul,Nat.one_mul] at lo
  omega

theorem band_gap {k l K' L' d : ℕ} (first : Band k l (2^d))
    (second : Band K' L' (2^d)) (ord : l < L') : d < L'-l := by
  by_contra! close
  let e := L'-l
  let T := 2^d
  have cap : 2^e ≤ T := Nat.pow_le_pow_right (by decide) close
  have ep : 0 < e := by unfold e;omega
  have dy : (2:ℕ)^L' = 2^l*2^e := by rw [←pow_add,show l+e=L' by unfold e;omega]
  have b := second.1
  have c := second.2
  rw [dy] at b c
  have lo : T*(2^e*3^k) < (T+1)*3^K' := by
    linear_combination 2^e*first.2 + (T+1)*b
  have hi : T*3^K' < (T+1)*(2^e*3^k) := by
    linear_combination c + ((T+1)*2^e)*first.1
  have tk : k ≤ K' := by
    by_contra! more
    have lower := Nat.pow_le_pow_right (by decide : 0 < 3) (show K'+1 ≤ k by omega)
    have two : 2 ≤ 2^e := by exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ e by omega)
    rw [pow_succ] at lower
    have a := Nat.mul_le_mul_left T (Nat.mul_le_mul two lower)
    have tp : 1 ≤ T := by omega
    have u := Nat.mul_le_mul_right (3^K') tp
    rw [Nat.add_mul,Nat.one_mul] at lo
    nlinarith
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le tk
  rw [pow_add] at lo hi
  have p : T*2^e < (T+1)*3^s := by
    apply Nat.lt_of_mul_lt_mul_right (a:=3^k)
    linear_combination lo
  have q : T*3^s < (T+1)*2^e := by
    apply Nat.lt_of_mul_lt_mul_right (a:=3^k)
    linear_combination hi
  have eq := integer_gap cap p q
  have odd : Odd ((3:ℕ)^s) := (by decide : Odd (3:ℕ)).pow
  obtain ⟨w,hw⟩ := odd
  obtain ⟨e',h⟩ := Nat.exists_eq_succ_of_ne_zero ep.ne'
  rw [h,pow_succ] at eq
  omega

def row40Limit (d : ℕ) := (3 * 2^d + (2^38-1))/2^38
def k24Limit (d : ℕ) := (2^d + (3*2^46-1))/(3*2^46)

theorem outside (f : Failure) (d : ℕ)
    (miss : L f ∉ both (row40Limit d) (k24Limit d)) : Large f (2^d) := by
  have go40 (z : f.z = .r40) : row40Limit d ≤ f.R := by
    by_contra! low
    have t := present f low
    rw [z] at t
    exact miss (Finset.mem_union_left _ t)
  have go24 (z : f.z = .k24) : k24Limit d ≤ f.R := by
    by_contra! low
    have t := present f low
    rw [z] at t
    exact miss (Finset.mem_union_right _ t)
  unfold Large
  cases h : f.z with
  | r29 => exact (not29 f h).elim
  | r40 =>
    have a := go40 h
    unfold row40Limit at a
    change 3*2^d ≤ 2^38*f.R
    omega
  | k24 =>
    have a := go24 h
    unfold k24Limit at a
    change 1*2^d ≤ 3*2^46*f.R
    omega

theorem spaced (f t : Failure) (d : ℕ)
    (a : Large f (2^d)) (b : Large t (2^d)) (lt : L f < L t) :
    (d:ℤ) < L t - L f := by
  have pos := (WalletInvoiceGap.first_possible f).2
  have gap := band_gap (normalized f a) (normalized t b) (by omega)
  omega

open Finset

/-- Consecutive blocks as in n-76ff07de56, with the empty interval
and exact multiples included in the sharper ceiling. -/
theorem blocks (B:Finset ℤ) (a:ℤ) (n d:ℕ)
    (interval:∀ x∈B,a≤x ∧ x<a+n)
    (sep:∀x∈B,∀y∈B,x<y → (d:ℤ)<y-x):
    B.card ≤ (n+d)/(d+1):=by
  let bin (x:ℤ):ℕ:=(x-a).toNat/(d+1)
  have inside (x:ℤ) (hx:x∈B): ((x-a).toNat:ℤ)=x-a:=Int.toNat_of_nonneg (by have :=interval x hx;omega)
  have inj: Set.InjOn bin (B:Set ℤ):=by
    intro x hx y hy eq
    have xs:=inside x hx
    have ys:=inside y hy
    have cover (x y:ℤ) (hx:x∈B) (hy:y∈B) (ord:x<y) (eq:bin x=bin y):False:=by
      let xx:=(x-a).toNat
      let yy:=(y-a).toNat
      have q:(xx/(d+1))=(yy/(d+1)):=eq
      have low:(d+1)*(xx/(d+1))≤xx:=Nat.mul_div_le xx _
      have up:=Nat.lt_mul_div_succ yy (show 0<d+1 by omega)
      rw [←q,Nat.mul_add,Nat.mul_one] at up
      have diff:yy≤xx+d:=by omega
      have edge:=sep x hx y hy ord
      have xc:=inside x hx
      have yc:=inside y hy
      dsimp [xx,yy] at diff
      omega
    rcases lt_trichotomy x y with h|h|h
    · exact (cover x y hx hy h eq).elim
    · exact h
    · exact (cover y x hy hx h eq.symm).elim
  have sub:B.image bin⊆range ((n+d)/(d+1)):=by
    intro j hj
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hj
    have h:=interval x hx
    have xn : (x-a).toNat < n := by omega
    apply mem_range.mpr
    unfold bin
    rw [←Nat.succ_le_iff,Nat.le_div_iff_mul_le (by omega),Nat.succ_mul]
    have hq := Nat.div_mul_le_self (x-a).toNat (d+1)
    omega
  simpa only [card_image_of_injOn inj,card_range] using Finset.card_le_card sub


theorem count (A : Finset ℤ) (a : ℤ) (n d : ℕ)
    (interval : ∀ x ∈ A, a ≤ x ∧ x < a+n)
    (actual : ∀ x ∈ A, ∃ f : Failure, L f = x) :
    A.card ≤ 8*row40Limit d + 64*k24Limit d + (n+d)/(d+1) := by
  let small := both (row40Limit d) (k24Limit d)
  let rest := A \ small
  have sub : ∀ x ∈ rest, x ∈ A := fun _ h => (mem_sdiff.mp h).1
  have far : rest.card ≤ (n+d)/(d+1) := by
    apply blocks rest a n d (fun x hx => interval x (sub x hx))
    intro x hx y hy lt
    obtain ⟨f,rfl⟩ := actual x (sub x hx)
    obtain ⟨t,rfl⟩ := actual y (sub y hy)
    exact spaced f t d (outside f d (mem_sdiff.mp hx).2) (outside t d (mem_sdiff.mp hy).2) lt
  have inc : A ⊆ small ∪ rest := by
    intro x h
    by_cases low : x ∈ small
    · exact mem_union_left _ low
    exact mem_union_right _ (mem_sdiff.mpr ⟨h,low⟩)
  exact (card_le_card inc).trans ((card_union_le _ _).trans
    (Nat.add_le_add (small_bound _ _) far))

theorem requested (A : Finset ℤ) (a : ℤ) (n d : ℕ)
    (interval : ∀ x ∈ A, a ≤ x ∧ x < a+n)
    (actual : ∀ x ∈ A, ∃ f : Failure, L f = x) :
    A.card ≤ 144*(2^d+1)+n/(d+1)+1 := by
  have cmp := count A a n d interval actual
  have cover : (n+d)/(d+1) ≤ n/(d+1)+1 := by
    have h : (n+d)/(d+1) ≤ (n+(d+1))/(d+1) := Nat.div_le_div_right (by omega)
    rw [Nat.add_div_right _ (by omega : 0 < d+1)] at h
    exact h
  unfold row40Limit k24Limit at cmp
  omega

#print axioms unique_failure
#print axioms residue_sizes
#print axioms covered
#print axioms multiplicities
#print axioms small_buyers
#print axioms spaced
#print axioms count
#print axioms requested

end CollatzConjecture.WalletFailureCensus
