import Collatz.Community.Ledger.Tripling303MixedAtSevenSix

namespace CollatzConjecture.Tripling303MinusOneReturns
open TriplingChargedClassRank Tripling303MixedAtSevenSix TriplingTowerForkRoute
open private iter_label from Collatz.Community.Ledger.TriplingTowerForkRoute
open private halves plain lower_terminal from Collatz.Community.Ledger.Tripling303CofactorPurchase
open private two_equations odd_two from Collatz.Community.Ledger.Tripling303MixedCofactorRays

/-- Three exponent classes use a smaller paid parent on every cofactor
with the indicated binary precision. The final class uses ordinary steps. -/
def Phase (s Y : ℕ) : Prop :=
  (s%54=13 ∧ Y%2048=2047) ∨ (s%162=37 ∧ Y%4=3) ∨ (s%486=11 ∧ Y%16=15) ∨ s%1458=1

private theorem periodic {s p m a : ℕ} (period : 2^p ≡ 1 [MOD m])
    (residue : 2^(s%p) ≡ a [MOD m]) : 2^s ≡ a [MOD m] := by
  have split : (2:ℕ)^s = 2^(s%p)*(2^p)^(s/p) := by
    rw [←pow_mul, ←pow_add, Nat.mod_add_div]
  rw [split]
  simpa using residue.mul (period.pow (s/p))

private theorem ternary {h s t Y e a : ℕ} (prec : e ≤ h)
    (crest : 3^h*t=1+2^s*Y) (res : 2^s ≡ a [MOD 3^e]) : 1+a*Y ≡ 0 [MOD 3^e] := by
  have dvd : 3^e ∣ 1+2^s*Y := by
    rw [←crest]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 3 prec) t
  have congr : 1+2^s*Y ≡ 1+a*Y [MOD 3^e] := (Nat.ModEq.refl 1).add (res.mul (Nat.ModEq.refl Y))
  exact congr.symm.trans (Nat.modEq_zero_iff_dvd.mpr dvd)

private theorem coords {Y a m n : ℕ} (lo : a ≤ Y) (cop : m.Coprime n)
    (left : a ≡ Y [MOD m]) (right : a ≡ Y [MOD n]) : ∃ j, Y=a+(m*n)*j := by
  obtain ⟨j,hj⟩ := cop.mul_dvd_of_dvd_of_dvd ((Nat.modEq_iff_dvd' lo).mp left)
    ((Nat.modEq_iff_dvd' lo).mp right)
  exact ⟨j,by omega⟩

private theorem read13 {h s t Y : ℕ} (height : 7 ≤ h) (crest : 3^h*t=1+2^s*Y)
    (phase : s%54=13) (near : Y%2048=2047) : ∃ j, Y=2047+165888*j := by
  have powmod : 2^s ≡ 11 [MOD 81] :=
    periodic (p:=54) (by decide +kernel) (by rw [phase]; decide +kernel)
  have z := ternary (e:=4) (by omega) crest powmod
  have reduced : Y ≡ Y%81 [MOD 81] := Nat.mod_modEq _ _ |>.symm
  have small := ((Nat.ModEq.refl 1).add ((Nat.ModEq.refl 11).mul reduced)).symm.trans z
  have table : ∀ r : Fin 81, 1+11*r.val ≡ 0 [MOD 81] → r.val=22 := by decide +kernel
  have y3 := table ⟨Y%81,Nat.mod_lt _ (by decide)⟩ small
  exact coords (m:=2048) (n:=81) (by omega) (by decide) near.symm y3.symm

private theorem read37 {h s t Y : ℕ} (height : 7 ≤ h) (crest : 3^h*t=1+2^s*Y)
    (phase : s%162=37) (near : Y%4=3) : ∃ j, Y=67+972*j := by
  have powmod : 2^s ≡ 29 [MOD 243] :=
    periodic (p:=162) (by decide +kernel) (by rw [phase]; decide +kernel)
  have z := ternary (e:=5) (by omega) crest powmod
  have reduced : Y ≡ Y%243 [MOD 243] := Nat.mod_modEq _ _ |>.symm
  have small := ((Nat.ModEq.refl 1).add ((Nat.ModEq.refl 29).mul reduced)).symm.trans z
  have table : ∀ r : Fin 243, 1+29*r.val ≡ 0 [MOD 243] → r.val=67 := by decide +kernel
  have y3 := table ⟨Y%243,Nat.mod_lt _ (by decide)⟩ small
  change Y%243=67 at y3
  have lo := Nat.mod_le Y 243
  exact coords (m:=4) (n:=243) (by omega) (by decide) near.symm y3.symm

private theorem read1 {h s t Y : ℕ} (height : 7 ≤ h) (crest : 3^h*t=1+2^s*Y)
    (phase : s%1458=1) : 2187 ∣ 2*Y+1 := by
  have powmod : 2^s ≡ 2 [MOD 2187] :=
    periodic (p:=1458) (by decide +kernel) (by rw [phase]; decide)
  simpa [Nat.add_comm] using Nat.modEq_zero_iff_dvd.mp (ternary (e:=7) (by omega) crest powmod)

private theorem read11 {h s t Y : ℕ} (height : 7 ≤ h) (crest : 3^h*t=1+2^s*Y)
    (phase : s%486=11) (near : Y%16=15) : ∃ j, Y=1951+11664*j := by
  have powmod : 2^s ≡ 590 [MOD 729] :=
    periodic (p:=486) (by decide +kernel) (by rw [phase]; decide +kernel)
  have z := ternary (e:=6) (by omega) crest powmod
  have reduced : Y ≡ Y%729 [MOD 729] := Nat.mod_modEq _ _ |>.symm
  have small := ((Nat.ModEq.refl 1).add ((Nat.ModEq.refl 590).mul reduced)).symm.trans z
  have table : ∀ x : Fin 729, 1+590*x.val ≡ 0 [MOD 729] → x.val=493 := by decide +kernel
  have y3 := table ⟨Y%729,Nat.mod_lt _ (by decide)⟩ small
  change Y%729=493 at y3
  have start : 1951≤Y := by
    by_contra! bad
    have alt : Y=493 ∨ Y=1222 := by omega
    rcases alt with eq|eq <;> omega
  exact coords (m:=16) (n:=729) start (by decide) near.symm y3.symm

private theorem low_window {k h s t Y : ℕ} (window : 16*3^h ≤ 2^(h+s))
    (physical : 2^h*t=308+486*k) (crest : 3^h*t=1+2^s*Y) : 16*Y<308+486*k := by
  have factor : 2^(h+s)*t = 2^s*(308+486*k) := by
    rw [pow_add, show 2^h*2^s*t=2^s*(2^h*t) by ring,physical]
  have upper := Nat.mul_le_mul_right t window
  rw [factor, show 16*3^h*t=16*(3^h*t) by ring,crest] at upper
  by_contra! bad
  have impossible := Nat.mul_le_mul_left (2^s) bad
  nlinarith only [upper,impossible]

/-- One original-rank purchase sends every Z=1951+11664j to (Z+1)/16.
The equivalence itself requires only the original Below. -/
theorem paid_contraction {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {bl : List (ℕ × ℕ)} (pB : permit bl (91,144)=true) (p118 : permit bl (118,288)=true)
    (k j : ℕ) (bound : 16*(1951+11664*j)<308+486*k)
    (below : TriplingAgreementBelowWith (rank bl) P (91+144*k)) :
    rank bl (6166+36864*j)<rank bl (91+144*k) ∧ 38*(122+729*j)<91+144*k ∧
      (P (1951+11664*j) ↔ P (122+729*j)) := by
  have bf := permit_free pB k
  change Free bl (91+144*k) at bf
  have cf := permit_free p118 (21+128*j)
  change Free bl (118+288*(21+128*j)) at cf
  rw [show 118+288*(21+128*j)=6166+36864*j by ring] at cf
  have cost : rank bl (6166+36864*j)<rank bl (91+144*k) := by
    rw [rank_free cf,rank_free bf]
    omega
  have paid := below (6166+36864*j) (by omega) (by omega) cost
  rw [show 9*(6166+36864*j)-1=55493+331776*j by omega] at paid
  have top := plain hp "OHHHOHHH" (55493,331776) (1951,11664) (by decide +kernel) j
  have bot := plain hp "HOOHOHHOHHHH" (6166,36864) (122,729) (by decide +kernel) j
  exact ⟨cost,by omega,top.symm.trans (paid.symm.trans bot)⟩

/-- A cofactor reached later on the upper arm may use the same original
Below whenever the physical wallet still exceeds sixteen times that cofactor. -/
theorem cofactor_terminal {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {bl : List (ℕ × ℕ)} {tree : TriplingLowClockTree.NCover}
    (safe : gSafe bl 38 38 tree 2 1=true) (pB : permit bl (91,144)=true)
    (p46 : permit bl (46,144)=true) (p10 : permit bl (10,144)=true) (p118 : permit bl (118,288)=true)
    {k h s t Y : ℕ} (height : 7 ≤ h) (crest : 3^h*t=1+2^s*Y)
    (bound : 16*Y<308+486*k) (phase : Phase s Y) (below : TriplingAgreementBelowWith (rank bl) P (91+144*k)) :
    P Y ↔ P 1 := by
  have bf := permit_free pB k
  change Free bl (91+144*k) at bf
  have br := rank_free bf
  have fee (x : ℕ) (pos : 0<x) (cost : 38*x < 91+144*k) : P x ↔ P 1 :=
    interval_of safe hp (prices bl) below pos (by rw [br]; exact cost)
  have fund (C : ℕ) (free : Free bl C) (pos : 0<C) (adm : C%9=1)
      (cost : C<91+144*k) : P C ↔ P (9*C-1) :=
    below C pos adm (by rw [rank_free free,br]; exact cost)
  rcases phase with ⟨phase,near⟩|⟨phase,near⟩|⟨phase,near⟩|phase
  · obtain ⟨j,rfl⟩ := read13 height crest phase near
    have cf := permit_free p46 (6+512*j)
    change Free bl (46+144*(6+512*j)) at cf
    rw [show 46+144*(6+512*j)=910+73728*j by ring] at cf
    have paid := fund (910+73728*j) cf (by omega) (by omega) (by omega)
    rw [show 9*(910+73728*j)-1=8189+663552*j by omega] at paid
    have y := plain hp "O" (2047,165888) (3071,248832) (by decide +kernel) j
    have lift := plain hp "OHH" (8189,663552) (3071,248832) (by decide +kernel) j
    have exit := plain hp "HOOOHOHOHOHOH" (910,73728) (244,19683) (by decide +kernel) j
    exact y.trans (lift.symm.trans (paid.symm.trans
      (exit.trans (fee (244+19683*j) (by omega) (by omega)))))
  · obtain ⟨j,rfl⟩ := read37 height crest phase near
    have cf := permit_free p10 j
    change Free bl (10+144*j) at cf
    have paid := fund (10+144*j) cf (by omega) (by omega) (by omega)
    rw [show 9*(10+144*j)-1=89+1296*j by omega] at paid
    have upperPath := plain hp "OH" (89,1296) (67,972) (by decide +kernel) j
    have exit := plain hp "H" (10,144) (5,72) (by decide +kernel) j
    exact upperPath.symm.trans (paid.symm.trans (exit.trans (fee (5+72*j) (by omega) (by omega))))
  · obtain ⟨j,rfl⟩ := read11 height crest phase near
    obtain ⟨_,cost,label⟩ := paid_contraction hp pB p118 k j bound below
    exact label.trans (fee _ (by omega) cost)
  · obtain ⟨r,hr⟩ := read1 height crest phase
    have rpos : 0<r := by omega
    have seven := iter_label hp (adaptive_odd_shift 7 r rpos)
    change P (128*r-1) ↔ P (2187*r-1) at seven
    rw [show 2187*r-1=2*Y by omega] at seven
    have half := halves hp 1 Y
    change P (2*Y) ↔ P Y at half
    exact half.symm.trans (seven.symm.trans (fee _ (by omega) (by omega)))

private theorem close_from_upper {bl : List (ℕ × ℕ)} {tree : TriplingLowClockTree.NCover}
    (safe : gSafe bl 38 38 tree 2 1=true) (pB : permit bl (91,144)=true)
    {k h s t Y : ℕ} (height : 31 ≤ h) (physical : 2^h*t=308+486*k) (crest : 3^h*t=1+2^s*Y)
    (upper : ∀ P : ℕ→Prop, (∀ n, P n ↔ P (shortcutStep n)) → TriplingAgreementBelowWith (rank bl) P (91+144*k) →
      (P Y ↔ P 1)) : Callback (rank bl) k := by
  intro P hp below
  have bf := permit_free pB k
  change Free bl (91+144*k) at bf
  have br := rank_free bf
  have ht : 0<t := by
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero,Nat.mul_zero] at physical
    omega
  have owns := upper P hp below
  have rise := iter_label hp (adaptive_odd_shift h t ht)
  rw [physical,crest,show 308+486*k-1=307+486*k by omega, show 1+2^s*Y-1=2^s*Y by omega] at rise
  have v := rise.trans ((halves hp s Y).trans owns)
  obtain ⟨x,pos,cost,lower⟩ := lower_terminal hp k h t height physical
  have l1 := interval_of safe hp (prices bl) below pos (by rw [br]; exact cost)
  have result := (lower.trans l1).trans v.symm
  have route := plain hp "HOH" (818,1296) (307,486) (by decide +kernel) k
  change P (818+1296*k) ↔ P (307+486*k) at route
  rw [show 9*(91+144*k)-1=818+1296*k by omega]
  exact ⟨result,result.trans route.symm⟩

/-- Both procured parents are strictly below the physical B at its original
rank. Every call to the interval also uses the original Below at B. -/
theorem at_original_rank {bl : List (ℕ × ℕ)} {tree : TriplingLowClockTree.NCover}
    (safe : gSafe bl 38 38 tree 2 1=true) (pB : permit bl (91,144)=true)
    (p46 : permit bl (46,144)=true) (p10 : permit bl (10,144)=true) (p118 : permit bl (118,288)=true)
    {k h s t Y : ℕ} (height : 31 ≤ h) (window : 16*3^h ≤ 2^(h+s))
    (physical : 2^h*t=308+486*k) (crest : 3^h*t=1+2^s*Y) (phase : Phase s Y) :
    Callback (rank bl) k := by
  apply close_from_upper safe pB height physical crest
  intro P hp below
  exact cofactor_terminal hp safe pB p46 p10 p118 (by omega) crest (low_window window physical crest) phase below

theorem helper_permits :
    (permit TriplingJoint224225Seven.marks (46,144)=true ∧ permit TriplingJoint224225Seven.marks (10,144)=true) ∧
    (permit TriplingJoint224225Six.marks (46,144)=true ∧ permit TriplingJoint224225Six.marks (10,144)=true) ∧
    (permit fiveMarks (46,144)=true ∧ permit fiveMarks (10,144)=true) := by decide +kernel

theorem contraction_permits : permit TriplingJoint224225Seven.marks (118,288)=true ∧
    permit TriplingJoint224225Six.marks (118,288)=true ∧ permit fiveMarks (118,288)=true := by decide +kernel

theorem at_seven_six {k h s t Y : ℕ} (height : 31 ≤ h) (window : 16*3^h ≤ 2^(h+s))
    (physical : 2^h*t=308+486*k) (crest : 3^h*t=1+2^s*Y) (phase : Phase s Y) :
    Callback TriplingJoint224225Seven.rank k ∧
      (TriplingJoint224225Six.Certified → Callback TriplingJoint224225Six.rank k) := by
  constructor
  · exact at_original_rank TriplingJoint224225SevenInterval.checked literal_permits.1
      helper_permits.1.1 helper_permits.1.2 contraction_permits.1 height window physical crest phase
  · rintro ⟨tree,checked⟩
    exact at_original_rank checked literal_permits.2.1 helper_permits.2.1.1
      helper_permits.2.1.2 contraction_permits.2.1 height window physical crest phase

/-- Every sufficiently large prescribed odd s is the least qualifying odd
length at some height above any prescribed lower bound H. -/
theorem least_window_hit (H s : ℕ) (room : 6+2*H ≤ s) (odd : Odd s) :
    ∃ h : ℕ, H<h ∧ 16*3^h ≤ 2^(h+s) ∧ 2^(h+s) < 64*3^h ∧
      ∀ r : ℕ, Odd r → r<s → 2^(h+r) < 16*3^h := by
  have exists_h : ∃ h : ℕ, (2:ℕ)^(h+s)<64*3^h := by
    refine ⟨2*s,?_⟩
    have x : (2:ℕ)^(2*s+s)=8^s := by rw [show 2*s+s=3*s by omega,pow_mul]; norm_num
    have y : (3:ℕ)^(2*s)=9^s := by rw [pow_mul]; norm_num
    have diff := Nat.pow_le_pow_left (by decide : (8:ℕ) ≤ 9) s
    have pos : (0:ℕ)<9^s := by positivity
    rw [x,y]
    omega
  let h := Nat.find exists_h
  have hi : (2:ℕ)^(h+s)<64*3^h := Nat.find_spec exists_h
  have tall : H<h := by
    by_contra! small
    have a := Nat.pow_le_pow_left (by decide : (3:ℕ) ≤ 4) H
    have b : 2^(6+2*H)=64*4^H := by rw [pow_add,pow_mul]; norm_num
    have c := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) room
    have e := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show s ≤ h+s by omega)
    have f := Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) small
    omega
  have bad := Nat.find_min exists_h (show h-1<h by omega)
  change ¬ (2:ℕ)^(h-1+s)<64*3^(h-1) at bad
  have pow2 : (2:ℕ)^(h+s)=2^(h-1+s)*2 := by
    rw [show h+s=(h-1+s)+1 by omega,pow_succ]
  have pow3 : (3:ℕ)^h=3^(h-1)*3 := by
    conv_lhs => rw [show h=(h-1)+1 by omega,pow_succ]
  refine ⟨h,tall,by omega,hi,?_⟩
  intro r od lt
  obtain ⟨i,hi'⟩ := odd
  obtain ⟨j,hj'⟩ := od
  have l := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show h+r+2 ≤ h+s by omega)
  rw [pow_add (2:ℕ) (h+r) 2] at l
  norm_num at l
  omega

private theorem cofactor_rays (h s m L u : ℕ) (height : 31 ≤ h) (odd_s : Odd s) :
    ∃ a d : ℕ, 0<d ∧ ∀ z : ℕ, ∃ t j : ℕ, 3^m ∣ a+d*z ∧ t%2=1 ∧
      2^h*t=308+486*(a+d*z) ∧ 3^h*t=1+2^s*(1+3*u+3*2^L*j) := by
  obtain ⟨g,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  obtain ⟨i,hi⟩ := odd_s
  have hs : s=1+2*i := by omega
  obtain ⟨v,hv⟩ := odd_two i
  let e := 1+2*u+v*(1+3*u)
  have target : 3*e=1+2^s*(1+3*u) := by dsimp only [e]; rw [hs,hv]; ring
  let A : ℕ := 2^g
  let D : ℕ := 3^g
  let M : ℕ := 3^(5+m)
  let N : ℕ := 2^(s+(L))
  have ad : A.Coprime D := ((by decide : Nat.Coprime 2 3).pow_left g).pow_right g
  have cop : (A*N).Coprime (D*M) := by
    dsimp only [A,N,D,M]
    rw [←pow_add,←pow_add]
    exact ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  obtain ⟨seed,p,j,at0,dt0⟩ := two_equations A D N M 154 e
    (by dsimp [A]; positivity) (by dsimp [D]; positivity) (by dsimp [N]; positivity)
    (by dsimp [M]; positivity) ad cop
  have ms : M=243*3^m := by dsimp [M]; rw [pow_add]; rfl
  have ns : N=2^s*2^(L) := by dsimp [N]; rw [pow_add]
  refine ⟨3^m*p,3^m*A*N,by dsimp [A,N]; positivity,?_⟩
  intro z
  let t := seed+N*M*z
  let j' := j+D*M*z
  let Y := 1+3*u+3*2^(L)*j'
  have at' : A*t=154+M*(p+A*N*z) := by dsimp only [t]; rw [Nat.mul_add,at0]; ring
  have dt' : D*t=e+N*j' := by dsimp only [t,j']; rw [Nat.mul_add,dt0]; ring
  have physical : 2^(g+1)*t=308+486*(3^m*p+3^m*A*N*z) := by
    rw [show (2:ℕ)^(g+1)*t=2*(A*t) by dsimp [A]; ring,at',ms]
    ring
  have cut : 3^(g+1)*t=1+2^s*Y := by
    dsimp only [Y]
    rw [show (3:ℕ)^(g+1)*t=3*(D*t) by dsimp [D]; ring,dt',Nat.mul_add,target,ns]
    ring
  have even : (2:ℕ)^s%2=0 := by rw [hs,pow_add]; simp
  have odd_t : t%2=1 := by
    by_contra bad
    have zero : t%2=0 := by omega
    have d0 : (3^(g+1)*t)%2=0 := by rw [Nat.mul_mod,zero]; simp
    have d1 : (1+2^s*Y)%2=1 := by rw [Nat.add_mod,Nat.mul_mod (2^s) _ 2,even]; simp
    rw [cut,d1] at d0
    contradiction
  exact ⟨t,j',⟨p+A*N*z,by ring⟩,odd_t,physical,cut⟩

/-- At a fixed physical window the missed residues themselves contain an
entire progression for every prescribed binary and ternary precision. -/
theorem missed_rays (h s m q : ℕ) (height : 31 ≤ h) (odd_s : Odd s) :
    ∃ a d : ℕ, 0<d ∧ ∀ z : ℕ, ∃ t Y : ℕ, 3^m ∣ a+d*z ∧ t%2=1 ∧
      2^h*t=308+486*(a+d*z) ∧ 3^h*t=1+2^s*Y ∧ 2^(q+1) ∣ Y+1 := by
  obtain ⟨u,hu⟩ := odd_two (q+1)
  obtain ⟨a,d,dp,ray⟩ := cofactor_rays h s m (q+1) u height odd_s
  refine ⟨a,d,dp,?_⟩
  intro z
  obtain ⟨t,j,dvd,odd,physical,crest⟩ := ray z
  refine ⟨t,1+3*u+3*2^(q+1)*j,dvd,odd,physical,crest,?_⟩
  rw [show 1+3*u+3*2^(q+1)*j+1=2^(1+2*(q+1))+2^(q+1)*(3*j) by rw [hu]; ring]
  exact dvd_add (pow_dvd_pow 2 (by omega)) (dvd_mul_right _ _)

private theorem second_window (q r : ℕ) (room : 2+2*q ≤ r) :
    ∃ J : ℕ, q<J ∧ 4*3^J < 3*2^(J+r) ∧ 2^(J+r) ≤ 2*3^J := by
  have ex : ∃ J : ℕ, (2:ℕ)^(J+r) ≤ 2*3^J := by
    refine ⟨2*r,?_⟩
    have x : (2:ℕ)^(2*r+r)=8^r := by rw [show 2*r+r=3*r by omega,pow_mul]; norm_num
    have y : (3:ℕ)^(2*r)=9^r := by rw [pow_mul]; norm_num
    have diff := Nat.pow_le_pow_left (by decide : (8:ℕ) ≤ 9) r
    rw [x,y]
    omega
  let J := Nat.find ex
  have hi : (2:ℕ)^(J+r)≤2*3^J := Nat.find_spec ex
  have tall : q<J := by
    by_contra! small
    have a := Nat.pow_le_pow_left (by decide : (3:ℕ) ≤ 4) q
    have b : 2^(2+2*q)=4*4^q := by rw [pow_add,pow_mul]; norm_num
    have c := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) room
    have e := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show r ≤ J+r by omega)
    have f := Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) small
    have pos : 0<(3:ℕ)^q := by positivity
    omega
  have bad := Nat.find_min ex (show J-1<J by omega)
  change ¬ (2:ℕ)^(J-1+r)≤2*3^(J-1) at bad
  have pow2 : (2:ℕ)^(J+r)=2^(J-1+r)*2 := by
    rw [show J+r=(J-1+r)+1 by omega,pow_succ]
  have pow3 : (3:ℕ)^J=3^(J-1)*3 := by
    conv_lhs => rw [show J=(J-1)+1 by omega,pow_succ]
  exact ⟨J,tall,by omega,hi⟩

/-- The second ordinary return strictly decreases the cofactor. The new
value still exceeds the original 38-interval under the first window. -/
theorem smaller_return {k h s t Y J r u Z : ℕ} (physical : 2^h*t=308+486*k)
    (outer : 3^h*t=1+2^s*Y) (old_hi : 2^(h+s)<64*3^h)
    (high : 7≤J) (rlen : 2≤r) (pos : 0<u)
    (inner : 2^J*u=Y+1) (crest : 3^J*u=1+2^r*Z)
    (lo : 4*3^J<3*2^(J+r)) (hi : 2^(J+r)≤2*3^J) :
    Z<Y ∧ Y<2*Z ∧ 91+144*k<38*Z ∧
      ∀ P : ℕ→Prop, (∀ n, P n ↔ P (shortcutStep n)) → (P Y ↔ P Z) := by
  have pf : 2^(J+r)*u=2^r*(Y+1) := by
    rw [pow_add,show 2^J*2^r*u=2^r*(2^J*u) by ring,inner]
  have a := Nat.mul_lt_mul_of_pos_right lo pos
  rw [show 4*3^J*u=4*(3^J*u) by ring, show 3*2^(J+r)*u=3*(2^(J+r)*u) by ring,crest,pf] at a
  have b := Nat.mul_le_mul_right u hi
  rw [show 2*3^J*u=2*(3^J*u) by ring,crest,pf] at b
  have zr : 4*Z<3*(Y+1) := by
    by_contra! bad
    have no := Nat.mul_le_mul_left (2^r) bad
    nlinarith only [a,no]
  have lower : Y<2*Z := by
    by_contra! bad
    have no := Nat.mul_le_mul_left (2^r) (show 2*Z+1≤Y+1 by omega)
    have len := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) rlen
    norm_num at len
    nlinarith only [b,no,len]
  have ylarge : 4≤Y := by
    have p := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) high
    have d := Nat.le_mul_of_pos_right (2^J) pos
    norm_num at p
    omega
  have tpos : 0<t := by
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero,Nat.mul_zero] at physical
    omega
  have f : 2^(h+s)*t=2^s*(308+486*k) := by
    rw [pow_add,show 2^h*2^s*t=2^s*(2^h*t) by ring,physical]
  have b0 := Nat.mul_lt_mul_of_pos_right old_hi tpos
  rw [f,show 64*3^h*t=64*(3^h*t) by ring,outer] at b0
  have w : 308+486*k<64*(Y+1) := by
    by_contra! bad
    have d := Nat.mul_le_mul_left (2^s) bad
    have power : 0<(2:ℕ)^s := by positivity
    nlinarith only [b0,d,power]
  refine ⟨by omega,lower,by omega,?_⟩
  intro P hp
  have rise := iter_label hp (adaptive_odd_shift J u pos)
  rw [inner,crest,show Y+1-1=Y by omega,show 1+2^r*Z-1=2^r*Z by omega] at rise
  exact rise.trans (halves hp r Z)

/-- The data at each physical index of a nested progression, including the
strict decrease above the original input interval. Both odd cofactors record
exact binary heights. -/
def Nested (h s m J r k : ℕ) : Prop := ∃ t Y u j : ℕ,
    3^m ∣ k ∧ t%2=1 ∧ 2^h*t=308+486*k ∧ 3^h*t=1+2^s*Y ∧
    u%2=1 ∧ 2^J*u=Y+1 ∧ 3^J*u=1+2^r*(1951+11664*j) ∧
    1951+11664*j<Y ∧ Y<2*(1951+11664*j) ∧ 91+144*k<38*(1951+11664*j) ∧
    91+144*k<38*(6166+36864*j) ∧ 6166+36864*j<91+144*k

private theorem nested_point {bl : List (ℕ × ℕ)} {tree : TriplingLowClockTree.NCover}
    (safe : gSafe bl 38 38 tree 2 1=true) (pB : permit bl (91,144)=true) (p118 : permit bl (118,288)=true)
    {k h s m J r : ℕ} (height : 31≤h) (window : 16*3^h ≤ 2^(h+s))
    (point : Nested h s m J r k) : Callback (rank bl) k := by
  obtain ⟨t,Y,u,j,_,_,physical,outer,odd,inner,crest,smaller,_,_,_,_⟩ := point
  apply close_from_upper safe pB height physical outer
  intro P hp below
  have l := low_window window physical outer
  obtain ⟨_,cost,label⟩ := paid_contraction hp pB p118 k j (by omega) below
  have bf := permit_free pB k
  change Free bl (91+144*k) at bf
  have terminal := interval_of safe hp (prices bl) below (n:=122+729*j) (by omega)
    (by rw [rank_free bf]; exact cost)
  have rise := iter_label hp (adaptive_odd_shift J u (by omega))
  rw [inner,crest,show Y+1-1=Y by omega,show 1+2^r*(1951+11664*j)-1=2^r*(1951+11664*j) by omega] at rise
  exact rise.trans ((halves hp r _).trans (label.trans terminal))

/-- Every initial physical height and window, including those outside all
four direct phases, has paid progressions arbitrarily deep in the missed
binary branch and at arbitrary original ternary precision. -/
theorem nested_seven_six (h s m q : ℕ) (height : 31≤h) (odd : Odd s)
    (lo : 16*3^h ≤ 2^(h+s)) (hi : 2^(h+s)<64*3^h) :
    ∃ J r a d : ℕ, q<J ∧ r%486=11 ∧ 0<d ∧ ∀ z : ℕ, Nested h s m J r (a+d*z) ∧
      Callback TriplingJoint224225Seven.rank (a+d*z) ∧
      (TriplingJoint224225Six.Certified → Callback TriplingJoint224225Six.rank (a+d*z)) := by
  have choose : ∃ r J : ℕ, q<J ∧ 7≤J ∧ 2≤r ∧ r%486=11 ∧
      4*3^J<3*2^(J+r) ∧ 2^(J+r)≤2*3^J := by
    by_cases first : q<18
    · exact ⟨11,18,first,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩
    · let r := 11+486*((2*max q 7+476)/486)
      have phase : r%486=11 := by dsimp [r]; omega
      obtain ⟨J,tall,bot,top⟩ := second_window (max q 7) r (by dsimp [r]; omega)
      exact ⟨r,J,(Nat.le_max_left q 7).trans_lt tall,(Nat.le_max_right q 7).trans (Nat.le_of_lt tall),
        by dsimp [r]; omega,phase,bot,top⟩
  obtain ⟨r,J,requested,high,len,phase,bot,top⟩ := choose
  let A : ℕ := 2^J
  let D : ℕ := 3^J
  let N : ℕ := 2^(r+4)
  have ad : A.Coprime D := ((by decide : Nat.Coprime 2 3).pow_left J).pow_right J
  have cop : (A*N).Coprime (D*3) := by
    dsimp only [A,N,D]
    rw [←pow_add,←pow_succ]
    exact ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  obtain ⟨seed,p,j,at0,dt0⟩ := two_equations A D N 3 2 (1+15*2^r)
    (by dsimp [A]; positivity) (by dsimp [D]; positivity) (by dsimp [N]; positivity)
    (by decide) ad cop
  obtain ⟨a,d,dp,ray⟩ := cofactor_rays h s m (J+(r+4)) p height odd
  refine ⟨J,r,a,d,requested,phase,dp,?_⟩
  intro z
  obtain ⟨t,n,trit,todd,physical,outer⟩ := ray z
  let u := seed+3*N*n
  let Y := 1+3*p+3*2^(J+(r+4))*n
  let Z := 15+16*j+48*D*n
  have ns : N=2^r*16 := by dsimp only [N]; rw [pow_add]; rfl
  have inner : 2^J*u=Y+1 := by
    change A*(seed+3*N*n)=1+3*p+3*2^(J+(r+4))*n+1
    rw [Nat.mul_add,at0,pow_add]
    dsimp only [A,N]
    ring
  have crest : 3^J*u=1+2^r*Z := by
    change D*(seed+3*N*n)=1+2^r*(15+16*j+48*D*n)
    rw [Nat.mul_add,dt0,ns]
    ring
  have even : (2:ℕ)^r%2=0 := by
    have dvd : 2^1 ∣ (2:ℕ)^r := pow_dvd_pow 2 (by omega)
    exact Nat.mod_eq_zero_of_dvd (by simpa using dvd)
  have uodd : u%2=1 := by
    by_contra bad
    have zero : u%2=0 := by omega
    have d0 : (3^J*u)%2=0 := by rw [Nat.mul_mod,zero]; simp
    have d1 : (1+2^r*Z)%2=1 := by rw [Nat.add_mod,Nat.mul_mod (2^r) _ 2,even]; simp
    rw [crest,d1] at d0
    contradiction
  obtain ⟨zlo,zhi,above,_⟩ := smaller_return physical outer hi high len (by omega) inner crest bot top
  have near : Z%16=15 := by
    dsimp only [Z]
    rw [show 48*D*n=16*(3*(D*n)) by ring]
    omega
  obtain ⟨j0,hz⟩ := read11 high crest phase near
  rw [hz] at zlo zhi above crest
  have budget := low_window lo physical outer
  change 16*Y<308+486*(a+d*z) at budget
  have point : Nested h s m J r (a+d*z) :=
    ⟨t,Y,u,j0,trit,todd,physical,outer,uodd,inner,crest,zlo,zhi,above,by omega,by omega⟩
  refine ⟨point,nested_point TriplingJoint224225SevenInterval.checked literal_permits.1
    contraction_permits.1 height lo point,?_⟩
  rintro ⟨tree,checked⟩
  exact nested_point checked literal_permits.2.1 contraction_permits.2.1 height lo point

#print axioms paid_contraction
#print axioms contraction_permits
#print axioms cofactor_terminal
#print axioms at_original_rank
#print axioms helper_permits
#print axioms at_seven_six
#print axioms least_window_hit
#print axioms missed_rays
#print axioms smaller_return
#print axioms nested_seven_six
end CollatzConjecture.Tripling303MinusOneReturns
