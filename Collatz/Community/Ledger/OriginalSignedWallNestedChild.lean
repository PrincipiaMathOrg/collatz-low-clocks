import Collatz.Community.Ledger.OriginalSignedWallJointRank

/-! # Two successive payments through genuinely sparse original parents

A second crossed ordinary comparison is compatible with the first child's
23 binary digits. On one explicit ternary class the new child is on paper
row 22, and its source reaches the original row-17311 source in 82
nonfalling steps. This transfers the full original source test.
-/

namespace CollatzConjecture.OriginalSignedWallNestedChild

open Function FullHorizonOccupancy
open OriginalSignedWallJointRank (Step)
open OriginalSinglePairReduction (Coupled Invariant upper)
open TriplingMersenneSupport (S paperRequests)
open TriplingOneFamilySparseRequests (RequestRay parent source drops sparse_of_request rank_at_sparse)
open OneFamilyChainEndToEnd (V)
open private line positive_upper from Collatz.Community.Ledger.OriginalSignedWallSingleChild
open private from_chunk from Collatz.Community.Ledger.OriginalPairSparseInheritance
open private drops_false_iff_stays from Collatz.Community.Ledger.TriplingFullHorizonSparseOccupancy
open private half_credit from Collatz.Community.Ledger.OriginalSignedWallCofactors
open private linear_class from Collatz.Community.Ledger.TowerDescentPlacement
local notation "T" => shortcutStep

private abbrev den : ℕ := 282429536481
private abbrev intercept : ℕ := 3397252502854

set_option maxRecDepth 10000 in
/-- The ordinary second edge needs only eight bits of C+6. -/
theorem edge {C D : ℕ} (dyadic : 2^8∣C+6)
    (equation : 3^24*D+3397252502854=2^38*(C+6)) :
    0<D ∧ D<C ∧ T^[4] C=T^[42] (9*D-1) ∧ T^[8] (9*C-1)=T^[46] D := by
  obtain ⟨n,cn⟩ := dyadic
  have divided : den*D+intercept=2^46*n := calc
    _ = 2^38*(C+6) := equation
    _ = 2^46*n := by rw [cn];ring
  have mod : 2^46*n ≡ intercept [MOD den] := by rw [←divided];simp [Nat.ModEq]
  have phase := mod.trans (by decide +kernel : intercept ≡ 2^46*37531469281 [MOD den])
  have cl := Nat.ModEq.cancel_left_of_coprime (by decide +kernel : den.Coprime (2^46)) phase
  have nform := Nat.mod_add_div n den
  have rem : n%den=37531469281 := cl
  rw [rem] at nform
  let t:=n/den
  have closed : n=37531469281+den*t := nform.symm
  have cform : C=9608056135930+72301961339136*t := Nat.add_right_cancel <| calc
    C+6 = 256*n := cn
    _ = 256*(37531469281+den*t) := congrArg (256*·) closed
    _ = (9608056135930+72301961339136*t)+6 := by dsimp only [den];ring
  have dform : D=9351154958330+70368744177664*t := Nat.eq_of_mul_eq_mul_left (by decide : 0<den) <|
    Nat.add_right_cancel <| calc
      den*D+intercept=2^46*n := divided
      _ = 2^46*(37531469281+den*t) := congrArg (2^46*·) closed
      _ = den*(9351154958330+70368744177664*t)+intercept := by dsimp only [den,intercept];ring
  rw [cform,dform]
  refine ⟨by positivity,Nat.add_lt_add_of_lt_of_le (by decide +kernel)
    (Nat.mul_le_mul_right t (by decide +kernel)),?_,?_⟩
  · rw [positive_upper (by decide : 0<9351154958330),line (by decide : 2^4∣72301961339136),
      line (by decide : 2^42∣9*70368744177664),
      show T^[4] 9608056135930=T^[42] (9*9351154958330-1) by decide +kernel,
      show shortcutSlope 4 9608056135930*(72301961339136/2^4)=
        shortcutSlope 42 (9*9351154958330-1)*(9*70368744177664/2^42) by decide +kernel]
  · rw [positive_upper (by decide : 0<9608056135930),line (by decide : 2^8∣9*72301961339136),
      line (by decide : 2^46∣70368744177664),
      show T^[8] (9*9608056135930-1)=T^[46] 9351154958330 by decide +kernel,
      show shortcutSlope 8 (9*9608056135930-1)*(9*72301961339136/2^8)=
        shortcutSlope 46 9351154958330*(70368744177664/2^46) by decide +kernel]

/-- The prescribed subaddress of the original mass. -/
def Incidence (B : ℕ) : Prop := B+6≡174316605257619614807752417 [MOD 3^56]

theorem refines {B : ℕ} (h : Incidence B) : OriginalSignedWallCofactors.Incidence B := by
  unfold OriginalSignedWallCofactors.Incidence
  exact ((h.of_dvd (by decide +kernel : 3^32∣3^56)).mul_left (2^26)).trans (by decide +kernel)

def row : RequestRay := ⟨69447,41472,703162,419904⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem row_mem : row∈paperRequests := from_chunk 0 20 (by decide +kernel) (by decide +kernel)

private def x (t : ℕ) := 66639465999732407840923715584+133976994055004297526658949376*t
private def c (t : ℕ) := 64857653211864376452793237498+130394703625361832089877479424*t
private def child (t : ℕ) := 63123482714692714014062215162+126908196839865312243955531776*t
private def rowIndex (t : ℕ) := 150328367233207385531125+302231454903657293676544*t
private abbrev yBase : ℕ := 6234418045895576692746885447
private abbrev yStep : ℕ := 12534142897764475283353632768

set_option maxHeartbeats 1200000 in
private theorem coordinates {B C d w : ℕ} (deep : 244≤d) (_wp : 0<w) (mass : B+6=2^d*w)
    (address : Incidence B) (first : 3^24*C+3009986450758=2^38*(B+6)) :
    ∃ t, B+6=x t ∧ C=c t := by
  let z:=2^(d-8)*w
  have val : B+6=2^8*z := by
    rw [mass,show d=8+(d-8) by omega,pow_add];dsimp only [z];rw [Nat.mul_assoc]
  unfold Incidence at address
  rw [val] at address
  have projected := address.trans (by decide +kernel : 174316605257619614807752417≡2^8*260310414061454718128608264 [MOD 3^56])
  have one := Nat.ModEq.cancel_left_of_coprime (by decide +kernel : (3^56).Coprime (2^8)) projected
  have rem : z%(3^56)=260310414061454718128608264 := one
  have div:=Nat.mod_add_div z (3^56)
  rw [rem] at div
  let t:=z/(3^56)
  have et : z=260310414061454718128608264+(3^56)*t := div.symm
  have xt : B+6=x t := by rw [val,et];dsimp only [x];ring
  have ce : den*C+3009986450758=den*c t+3009986450758 := calc
    _ = 2^38*(B+6) := first
    _ = 2^38*x t := by rw [xt]
    _ = _ := by dsimp only [x,c,den];ring
  exact ⟨t,xt,Nat.eq_of_mul_eq_mul_left (by decide : 0<den) (Nat.add_right_cancel ce)⟩

set_option maxRecDepth 10000 in
private theorem source_head (t : ℕ) :
    let Y:=source row (rowIndex t)
    (∀ i≤82, Y≤T^[i] Y) ∧ 8*(T^[82] Y+1)=x t := by
  let Y:=source row (rowIndex t)
  have y : Y=yBase+yStep*t := by
    change 69447+41472*(150328367233207385531125+302231454903657293676544*t)=yBase+yStep*t
    dsimp only [yBase,yStep];ring
  have div : 2^82∣yStep := by decide +kernel
  have ph : Y≡yBase [MOD 2^82] := by
    obtain ⟨s,eqn⟩ := div
    rw [y,eqn,show 2^82*s*t=2^82*(s*t) by ring]
    exact Nat.add_mul_mod_self_left _ _ _
  have tab : ∀ i : Fin 83, 2^i.val ≤ shortcutSlope i.val yBase := by decide +kernel
  have pref (i : ℕ) (hi : i≤82) : Y≤T^[i] Y := by
    apply prefix_no_drop (Nat.ModEq.refl Y)
    rw [slope_eq_of_modEq (ph.of_dvd (pow_dvd_pow 2 hi))]
    exact tab ⟨i,by omega⟩
  refine ⟨pref,?_⟩
  change 8*(T^[82] Y+1)=x t
  rw [y,line (by decide +kernel : 2^82∣yStep),
    show T^[82] yBase=8329933249966550980115464447 by decide +kernel,
    show shortcutSlope 82 yBase=6461081889226673298932241 by decide +kernel]
  rw [show yStep/2^82=2592 by decide +kernel]
  dsimp only [x];ring

/-- Both coordinates, the actual request, and its nonfalling path to the
original row-17311 source. -/
theorem source_bridge {B C d w : ℕ} (deep : 244≤d) (wp : 0<w) (mass : B+6=2^d*w)
    (address : Incidence B) (first : 3^24*C+3009986450758=2^38*(B+6)) :
    ∃ D t, D=parent row t ∧ D%144=10 ∧ 2^8∣C+6 ∧
      3^24*D+3397252502854=2^38*(C+6) ∧
      (∀ i≤82, source row t≤T^[i] (source row t)) ∧
      8*(T^[82] (source row t)+1)=B+6 := by
  obtain ⟨v,m,cf⟩ := coordinates deep wp mass address first
  obtain ⟨head,arrive⟩ := source_head v
  refine ⟨child v,rowIndex v,?_,?_,?_,?_,head,arrive.trans m.symm⟩
  · change child v=703162+419904*rowIndex v;dsimp only [child,rowIndex];ring
  · change (63123482714692714014062215162+126908196839865312243955531776*v)%144=10
    rw [Nat.add_mod,Nat.mul_mod,show 126908196839865312243955531776%144=0 by decide,Nat.zero_mul]
  · rw [cf];refine ⟨253350207858845220518723584+509354311036569656601083904*v,?_⟩
    dsimp only [c];ring
  · rw [cf];dsimp only [child,c];ring

private theorem full_source {Y X : ℕ} (head : ∀ i≤82, Y≤T^[i] Y) (hit : T^[82] Y=X)
    (original : ∀ i≤X.size, X≤T^[i] X) : ∀ i≤Y.size, Y≤T^[i] Y := by
  have pos := head 82 le_rfl
  rw [hit] at pos
  intro i hi
  by_cases early : i≤82
  · exact head i early
  · let k:=i-82
    have cap : k≤X.size := (show k ≤ i from Nat.sub_le _ _).trans (hi.trans (Nat.size_le_size pos))
    rw [show i=k+82 by dsimp only [k];omega,iterate_add_apply,hit]
    exact pos.trans (original k cap)

structure Next (C D : ℕ) : Prop where
  sparse : S D
  profile : D%144=10
  positive : 0<D
  smaller : D<C
  paid : V D<V C
  equation : 3^24*D+3397252502854=2^38*(C+6)
  lower : T^[4] C=T^[42] (upper D)
  upper_arm : T^[8] (upper C)=T^[46] D

theorem Next.coupled {C D : ℕ} (n : Next C D) : Coupled C D :=
  .inr ⟨⟨4,42,n.lower⟩,⟨8,46,n.upper_arm⟩⟩

/-- The two crossed comparisons compose to an ordinary comparison in
the original order, with these fixed clocks on the grandchild. -/
theorem outer {B C D : ℕ} (first : Step B C) (second : Next C D) :
    T^[4] B=T^[80] D ∧ T^[52] (upper B)=T^[128] (upper D) := by
  have l : T^[4] B=T^[42] (upper C) := first.same_pair.lower
  have r : T^[52] (upper B)=T^[90] C := first.same_pair.upper
  constructor
  · calc T^[4] B = T^[34] (T^[8] (upper C)) := l.trans (iterate_add_apply T 34 8 _)
         _ = T^[34] (T^[46] D) := congrArg (T^[34]) second.upper_arm
         _ = _ := (iterate_add_apply T 34 46 _).symm
  · calc T^[52] (upper B) = T^[86] (T^[4] C) := r.trans (iterate_add_apply T 86 4 _)
         _ = T^[86] (T^[42] (upper D)) := congrArg (T^[86]) second.lower
         _ = _ := (iterate_add_apply T 86 42 _).symm

set_option maxHeartbeats 1200000 in
/-- Transfer from the particular original paper source, with no cofactor
bound whenever its full certificate is available. -/
theorem of_request {B C d w X : ℕ} (deep : 244≤d) (wp : 0<w) (mass : B+6=2^d*w)
    (address : Incidence B) (first : Step B C) (original : 8*(X+1)=B+6)
    (survives : ∀ i≤X.size, X≤T^[i] X) : ∃ D, Next C D := by
  obtain ⟨D,t,atRow,profile,binary,eqn,head,last⟩ := source_bridge deep wp mass address first.same_pair.equation
  have positiveY : 0<source row t := Nat.add_pos_left (by decide : 0<69447) (41472*t)
  have hit : T^[82] (source row t)=X := Nat.add_right_cancel
    (Nat.eq_of_mul_eq_mul_left (by decide : 0<8) (last.trans original.symm))
  have sd : S D := by
    rw [atRow]
    apply sparse_of_request row_mem (by decide) (atRow ▸ profile)
    exact (drops_false_iff_stays _ _ _ positiveY).mpr (full_source head hit survives)
  obtain ⟨pos,smaller,low,up⟩ := edge binary eqn
  have rv : V D<V C := by
    change TriplingOneFamilySparseRequests.rank Nat.size paperRequests 196609 D <
      TriplingOneFamilySparseRequests.rank Nat.size paperRequests 196609 C
    rw [rank_at_sparse sd,rank_at_sparse first.child_sparse];exact smaller
  exact ⟨D,sd,profile,pos,smaller,rv,eqn,low,up⟩

/-- The whole refined ternary ray inside the original funded cofactor cone
admits two successive strictly cheaper sparse comparisons. -/
theorem cone {B d w : ℕ} (deep : 244≤d) (mass : B+6=2^d*w) (wp : 0<w)
    (width : w≤2^(d/2)) (address : Incidence B) : ∃ C D, Step B C ∧ Next C D := by
  have old:=refines address
  obtain ⟨C,first⟩:=OriginalSignedWallJointRank.cone deep mass wp width old
  obtain ⟨t,_,src,_⟩:=OriginalSignedWallCofactors.row_and_child deep mass wp old
  have raw : 8*(source SparseReturnClockBarrier.row t+1)=B+6 := by
    rw [src,mass,show 8*(2^(d-3)*w)=2^(3+(d-3))*w by rw [pow_add];ring,show 3+(d-3)=d by omega]
  obtain ⟨D,second⟩:=of_request deep wp mass address first raw
    (OriginalSignedWallCofactors.source_window wp src width (half_credit deep))
  exact ⟨C,D,first,second⟩

open private first_prefix from Collatz.Community.Ledger.OriginalSignedWallSevenShadows
open private child_second step from Collatz.Community.Ledger.OriginalSignedWallJointRank
open private sparse_of_stays from Collatz.Community.Ledger.OriginalSignedWallCofactors
open TriplingProfile214ThickOriginalS (odd_run_endpoint)
open OriginalSignedWallSevenShadows (seven_shadows second_window uniform_credit)

/-- Survival of the specific original request under the second, simultaneous
binary window used by the cofinal construction. -/
private theorem original_second {x d w H q r : ℕ} (deep : 244≤d) (wp : 0<w)
    (start : x+1=2^(d-3)*w) (qp : 0<q) (bound : q≤2^r) (near : 3^(d-11)*w+7=2^H*q)
    (room : 2*(d+r)+108≤H) : ∀ i≤x.size, x≤T^[i] x := by
  let h:=d-3
  have at_h : T^[h] x=3^h*w-1 := by
    rw [show x=2^h*w-1 by change x=2^(d-3)*w-1;omega,odd_run_endpoint _ _ wp]
  have a : 3^h*w=3^8*(3^(d-11)*w) := by
    change 3^(d-3)*w=_
    rw [show d-3=8+(d-11) by omega,pow_add];ring
  have terminal : T^[h+36] x=2^(H-36)*(3^21*q)-1 := by
    rw [Nat.add_comm h 36,iterate_add_apply,at_h,a]
    exact (seven_shadows (by omega) qp near).2
  have wle : w≤2^H*q := by
    have lo := Nat.le_mul_of_pos_left w (by positivity : 0<(3:ℕ)^(d-11))
    omega
  have upper : x+1≤2^(h+H)*q := calc
    _ = 2^h*w := start
    _ ≤ 2^h*(2^H*q) := Nat.mul_le_mul_left _ wle
    _ = _ := by rw [pow_add];ring
  have size : x.size≤(h+36)+(H-36)+r := Nat.size_le.mpr (by
    have lim := upper.trans (Nat.mul_le_mul_left _ bound)
    rw [←pow_add] at lim
    rw [show h+36+(H-36)+r=h+H+r by omega]
    omega)
  have credit : 2^r*(x+1)≤3^(H-36)*(3^21*q) := calc
    _ ≤ 2^r*(2^(h+H)*q) := Nat.mul_le_mul_left _ upper
    _ = 2^(h+H+r)*q := by rw [pow_add (2:ℕ) (h+H) r];ring
    _ ≤ 2^(d+H+r)*q := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<(2:ℕ))
      (by dsimp only [h];omega))
    _ ≤ 3^(H-36)*q := Nat.mul_le_mul_right _ (uniform_credit room)
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by decide))
  have first := first_prefix (h:=h) (by change 72≤d-3;omega) wp start
  exact second_window (by positivity) first terminal size credit

/-- Every compatible ternary cofactor class, at each fixed binary grade,
contains arbitrarily large cofactors with the two strict original payments. -/
theorem cofinal {d s a : ℕ} (deep : 244≤d)
    (allow : 2^d*a≡174316605257619614807752417 [MOD 3^56]) (N : ℕ) :
    ∃ w>N, Odd w ∧ w≡a [MOD 3^s] ∧ ∃ B C D,
      B+6=2^d*w ∧ Step B C ∧ Next C D := by
  obtain ⟨w,large,odd,modulo,H,q,r,qp,small,near,room⟩:=
    OriginalSignedWallSharedLift.lift d (max 56 s) a N
  let B:=2^d*w-6
  have floor : 6≤2^d*w := (by decide : 6≤2^3).trans
    ((Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 3≤d by omega)).trans (Nat.le_mul_of_pos_right _ odd.pos))
  have mass : B+6=2^d*w := Nat.sub_add_cancel floor
  have address : Incidence B := by
    unfold Incidence;rw [mass]
    exact ((modulo.of_dvd (pow_dvd_pow 3 (le_max_left 56 s))).mul_left (2^d)).trans allow
  have old := refines address
  obtain ⟨t,atRow,src,C,link⟩:=OriginalSignedWallCofactors.row_and_child deep mass odd.pos old
  have remains:=original_second deep odd.pos src qp small near room
  have original : 8*(source SparseReturnClockBarrier.row t+1)=B+6 := by
    rw [src,mass,show 8*(2^(d-3)*w)=2^(3+(d-3))*w by rw [pow_add];ring,show 3+(d-3)=d by omega]
  have sB := atRow ▸ sparse_of_stays t remains
  have sC := child_second deep mass odd.pos old link qp small near room
  have first := step sB sC link
  obtain ⟨D,second⟩ := of_request deep odd.pos mass address first original remains
  exact ⟨w,large,odd,modulo.of_dvd (pow_dvd_pow 3 (le_max_right 56 s)),B,C,D,mass,first,second⟩

theorem seed (d : ℕ) :
    ∃ w<2*3^56, Odd w ∧ 2^d*w≡174316605257619614807752417 [MOD 3^56] := by
  obtain ⟨j,jp,choose⟩:=linear_class (p:=3^56) (a:=2^(d+1)) (b:=2^d)
    (t:=174316605257619614807752417) (by positivity) ((by decide : Nat.Coprime 3 2).pow _ _)
  refine ⟨1+2*j,by omega,⟨j,by omega⟩,?_⟩
  have h:=(choose j).mpr (Nat.ModEq.refl _)
  rw [show 2^d*(1+2*j)=2^d+2^(d+1)*j by rw [pow_succ];ring]
  exact h

/-- Every large grade also has a uniformly bounded odd cofactor carrying
both payments. -/
theorem small_every_grade {d : ℕ} (deep : 244≤d) :
    ∃ w<2*3^56, Odd w ∧ ∃ B C D, B+6=2^d*w ∧ Step B C ∧ Next C D := by
  obtain ⟨w,small,odd,allow⟩ := seed d
  let B:=2^d*w-6
  have floor : 6≤2^d*w := (by decide : 6≤2^3).trans
    ((Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 3≤d by omega)).trans (Nat.le_mul_of_pos_right _ odd.pos))
  have mass : B+6=2^d*w := Nat.sub_add_cancel floor
  have inc : Incidence B := by unfold Incidence;rw [mass];exact allow
  have width := small.le.trans ((by decide +kernel : 2*3^56≤2^90).trans
    (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 90≤d/2 by omega)))
  obtain ⟨C,D,first,second⟩ := cone deep mass odd.pos width inc
  exact ⟨w,small,odd,B,C,D,mass,first,second⟩

theorem every_grade {d : ℕ} (deep : 244≤d) (N : ℕ) :
    ∃ w>N, Odd w ∧ ∃ B C D, B+6=2^d*w ∧ Step B C ∧ Next C D := by
  obtain ⟨a,_,_,allow⟩:=seed d
  obtain ⟨w,large,odd,_,tail⟩:=cofinal (s:=0) deep allow N
  exact ⟨w,large,odd,tail⟩

end CollatzConjecture.OriginalSignedWallNestedChild
