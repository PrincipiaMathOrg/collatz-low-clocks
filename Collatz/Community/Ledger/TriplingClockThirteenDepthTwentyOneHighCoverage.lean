import Mathlib
import Collatz.Community.Ledger.TriplingTowerForkRoute
import Collatz.Community.Ledger.TriplingInitialInterval38

import Collatz.Community.Ledger.TriplingClockThirteenParentBudget

namespace CollatzConjecture.TriplingClockThirteenDepthTwentyOneHighRun
open Function
set_option maxHeartbeats 1000000
set_option maxRecDepth 30000

private theorem track {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (j n : ℕ) : P n↔P (shortcutStep^[j] n) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem slopeJoin (i j a : ℕ) : shortcutSlope (i+j) a = shortcutSlope i a * shortcutSlope j (shortcutStep^[i] a) := by
  induction i generalizing a with
  | zero => simp [shortcutSlope]
  | succ i ih => rw [Nat.succ_add,shortcutSlope,shortcutSlope,ih,iterate_succ_apply]; ac_rfl

private theorem stitch {i j a b c f g : ℕ} (hi : shortcutStep^[i] a=b ∧ shortcutSlope i a=f) (hj : shortcutStep^[j] b=c ∧ shortcutSlope j b=g) : shortcutStep^[i+j] a=c ∧ shortcutSlope (i+j) a=f*g := by
  constructor
  · rw [Nat.add_comm i j,iterate_add_apply,hi.1,hj.1]
  · rw [slopeJoin,hi.1,hi.2,hj.2]

private theorem seed : shortcutStep^[34] 388222156781=236377869812 ∧ shortcutSlope 34 388222156781=3^21 := by
  have b0 : shortcutStep^[6] 388222156781=163781222393 ∧ shortcutSlope 6 388222156781=27 := by decide +kernel
  have b1 : shortcutStep^[6] 163781222393=207285609593 ∧ shortcutSlope 6 163781222393=81 := by decide +kernel
  have b2 : shortcutStep^[6] 207285609593=262345849643 ∧ shortcutSlope 6 207285609593=81 := by decide +kernel
  have b3 : shortcutStep^[6] 262345849643=332031465956 ∧ shortcutSlope 6 262345849643=81 := by decide +kernel
  have b4 : shortcutStep^[5] 332031465956=93383849801 ∧ shortcutSlope 5 332031465956=9 := by decide +kernel
  have b5 : shortcutStep^[5] 93383849801=236377869812 ∧ shortcutSlope 5 93383849801=81 := by decide +kernel
  exact stitch b0 (stitch b1 (stitch b2 (stitch b3 (stitch b4 b5))))

theorem release {u v q : ℕ} (physical : 3^24*u=1+8192*v) (width : v+1=4*q) : shortcutStep^[34] (27*(2^19*u)-19)=q := by
  have factor : 3^24*u+8191=32768*q := by rw [physical]; clear * - width; omega
  have diff : 3^24*u+8191 ≡ 3^24*27425+8191 [MOD 32768] := by
    rw [factor]; change (32768*q)%32768=0; exact Nat.mul_mod_right _ _
  have modU : u%32768=27425 := Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 32768 (3^24)) (Nat.ModEq.add_right_cancel' 8191 diff)
  let j := u/32768
  have ueq : u=27425+32768*j := by
    have z := Nat.mod_add_div u 32768
    rw [modU] at z
    exact z.symm
  have qe : q=236377869812+3^24*j := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 32768)
    rw [←factor,ueq]; ring
  have f : 27*(2^19*u)-19=388222156781+2^34*(27*j) := by rw [ueq]; clear * - j; omega
  rw [f,shortcutIterate_add_pow,seed.1,seed.2,qe]; ring

theorem price_iff {u v h t : ℕ} (hu : 0 < u) (physical : 3^24*u=1+8192*v) (width : v+1=2^h*t) : 38*t < 2^21*u ↔ 10 ≤ h := by
  have eq : 8192*(2^h*t)=3^24*u+8191 := by rw [←width,physical]; ring
  constructor
  · intro price
    by_contra! small
    have pw : 2^h ≤ (512:ℕ) := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show h ≤ 9 by omega)
    have bd := Nat.mul_le_mul_left 8192 (Nat.mul_le_mul_right t pw)
    rw [eq] at bd
    norm_num at bd price ⊢
    nlinarith only [bd,price,hu]
  · intro high
    have pw : 1024 ≤ (2:ℕ)^h := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) high
    have bd := Nat.mul_le_mul_left 8192 (Nat.mul_le_mul_right t pw)
    rw [eq] at bd
    norm_num at bd ⊢
    nlinarith only [bd,hu]
private theorem gateCost {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W) (c : ℕ) (bin : c%16=14) (cc : c%27=19) : W c ≤ c := by
  have light : extendedTriplingWeight c=c := by
    have p : c%8192≠2031 := by clear * -bin; omega
    have p0 : c%1099511627776≠0 := by clear * -bin; omega
    have p1 : c%1099511627776≠1099511627775 := by clear * -bin; omega
    have p8 : c%1099511627776≠1099511627768 := by clear * -bin; omega
    have p17 : c%1099511627776≠1099511627759 := by clear * -bin; omega
    have t1 : c%4782969≠1 := by clear * -cc; omega
    have t17 : c%4782969≠4782952 := by clear * -cc; omega
    simp [extendedTriplingWeight,p,p0,p1,p8,p17,t1,t17,bin]
  exact hw.2.2 c light (Or.inl (by clear * -bin; omega)) (by clear * -bin; omega)

private theorem farZ {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W) {z B : ℕ} (big : 2 ≤ z) (ze : z%16=0) (eq : B=4*z) (adm : B%9=1) (below : TriplingAgreementBelowWith W P B) : P (z-1) ↔ P (27*z-19) := by
  let c := 3*z-2
  have zz : (4*z)%9=1 := eq ▸ adm
  have cc : c%27=19 := by dsimp [c]; clear * -big zz; omega
  have bin : c%16=14 := by dsimp [c]; clear * -big ze; omega
  have c9 : c%9=1 := by clear * -cc; omega
  have cb : c < B := by dsimp [c]; clear * -big eq; omega
  have cp : 0 < c := by dsimp [c]; clear * -big; omega
  have paid := gateCost hw c bin cc
  have g := below c cp c9 (paid.trans_lt (cb.trans_le ((extendedTriplingWeight_ge _).trans (hw.1 _))))
  have join : shortcutStep (z-1)=shortcutStep c := by
    dsimp only [c]; clear * -ze big
    unfold shortcutStep
    split_ifs <;> simp_all only [Nat.even_iff] <;> omega
  have same : P (z-1) ↔ P c := (hp _).trans (by rw [join]; exact (hp c).symm)
  have form : 9*c-1=27*z-19 := by dsimp [c]; clear * -big; omega
  rw [form] at g
  exact same.trans g

private theorem posZ (u : ℕ) (hu : 0 < u) : 2 ≤ 2^19*u := by change 2 ≤ 524288*u; omega
private theorem modZ (u : ℕ) : (2^19*u)%16=0 := by exact Nat.dvd_iff_mod_eq_zero.mp ⟨32768*u,by ring⟩
private theorem eqZ (u : ℕ) : 2^21*u=4*(2^19*u) := by ring
private theorem divZ (u : ℕ) : 2^21*u/4=2^19*u := by rw [eqZ]; exact Nat.mul_div_cancel_left _ (by decide)

private theorem farLabel {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W) {u v : ℕ} (hu : 0 < u) (adm : (2^21*u)%9=1) (odd : Odd v) (physical : 3^24*u=1+8192*v) (below : TriplingAgreementBelowWith W P (2^21*u)) : P (9*(2^21*u)-1) ↔ P (27*(2^19*u)-19) := by
  have upper := TriplingClockThirteenParentBudget.upper_iff_quarter hp (d:=21) (by decide) hu odd physical
  rw [divZ] at upper
  exact upper.trans (farZ hp hw (posZ u hu) (modZ u) (eqZ u) adm below)

theorem upperAtWidth {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W) {u v h t : ℕ} (hu : 0 < u) (adm : (2^21*u)%9=1) (odd : Odd v) (physical : 3^24*u=1+8192*v) (hh : 2 ≤ h) (width : v+1=2^h*t) (below : TriplingAgreementBelowWith W P (2^21*u)) : P (9*(2^21*u)-1) ↔ P t := by
  let q := 2^(h-2)*t
  have eq : v+1=4*q := by
    calc v+1=2^h*t := width
         _ = (2^2*2^(h-2))*t := by rw [←pow_add,show 2+(h-2)=h by omega]
         _ = 4*q := by dsimp [q]; ring
  have land := track hp 34 (27*(2^19*u)-19)
  rw [release physical eq] at land
  have finish := track hp (h-2) q
  change P q ↔ P (shortcutStep^[h-2] (2^(h-2)*t)) at finish
  rw [shortcutFork_halvings] at finish
  exact (farLabel hp hw hu adm odd physical below).trans (land.trans finish)

theorem lowerAt {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W) {u : ℕ} (hu : 0 < u) (below : TriplingAgreementBelowWith W P (2^21*u)) : P (2^21*u) ↔ P 1 := by
  have hl := track hp 21 (2^21*u)
  rw [shortcutFork_halvings] at hl
  exact hl.trans (TriplingInitialInterval38.initial_interval hp hw below hu ((by clear * -hu; omega : 38*u < 2^21*u).trans_le ((extendedTriplingWeight_ge _).trans (hw.1 _))))

theorem highAgreement {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W) {u v h t : ℕ} (adm : (2^21*u)%9=1) (odd : Odd v) (physical : 3^24*u=1+8192*v) (hh : 10 ≤ h) (width : v+1=2^h*t) (below : TriplingAgreementBelowWith W P (2^21*u)) : P (2^21*u) ↔ P (9*(2^21*u)-1) := by
  have hu : 0 < u := by
    clear * - adm
    by_contra! z
    simp [show u=0 by omega] at adm
  have ht : 0 < t := by
    clear * - width
    by_contra! z
    rw [show t=0 by omega,mul_zero] at width
    omega
  have floor := (extendedTriplingWeight_ge (2^21*u)).trans (hw.1 _)
  have cheap := TriplingInitialInterval38.initial_interval hp hw below ht (((price_iff hu physical width).mpr hh).trans_le floor)
  exact (lowerAt hp hw hu below).trans ((upperAtWidth hp hw hu adm odd physical (by clear * -hh; omega) width below).trans cheap).symm
end CollatzConjecture.TriplingClockThirteenDepthTwentyOneHighRun

namespace CollatzConjecture.TriplingClockThirteenDepthTwentyOneHighCoverage
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
open TriplingAffineRoute TriplingTowerForkRoute
open private follow pay finish finish_sound follow_label from Collatz.Community.Ledger.TriplingTowerForkRoute

private inductive Tree
  | leaf (word : String)
  | split (even odd : Tree)

private def left (x : Form) : Form := (x.1,2*x.2)
private def right (x : Form) : Form := (x.1+x.2,2*x.2)

private def check : Tree → Form → Form → Bool
  | .leaf word,b,x => finish b.1 b.2 38 (follow (pay b.1 b.2) x (digits word))
  | .split l r,b,x => check l (left b) (left x) && check r (right b) (right x)

private theorem applyTree {P : ℕ→Prop} {W : ℕ→ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (tr : Tree) (b x : Form) (j : ℕ) (ok : check tr b x=true)
    (below : TriplingAgreementBelowWith W P (value b j)) : P (value x j) ↔ P 1 := by
  induction tr generalizing b x j with
  | leaf word =>
    obtain ⟨z,walk,pos,lt⟩ := finish_sound ok j
    have price := (extendedTriplingWeight_ge (value b j)).trans (hw.1 _)
    exact (follow_label hp hw price below walk).trans
      (TriplingInitialInterval38.initial_interval hp hw below pos (lt.trans_le price))
  | split l r il ir =>
    obtain ⟨lok,rok⟩ := Bool.and_eq_true_iff.mp ok
    let t := j/2
    rcases (show j=2*t ∨ j=2*t+1 by dsimp [t];omega) with h|h
    · have ev (f : Form) : value (left f) t=value f j := by simp [left,value,h];ring
      exact ev x ▸ il _ _ t lok ((ev b).symm ▸ below)
    · have od (f : Form) : value (right f) t=value f j := by simp [right,value,h];ring
      exact od x ▸ ir _ _ t rok ((od b).symm ▸ below)

private def tree (i : Fin 4) : Tree := match i.val with
  | 0 => .split (.split (.leaf "OHODDIIDDIDDIIDIDDIIIDDIIRHHOHHOHHI") (.leaf "OHHIDIDIDIDDIDDIIDDIDDIIIDDIIDDIIIRHHHIII")) (.split (.leaf "ORH") (.split (.leaf "ORH") (.split (.split (.leaf "ORH") (.leaf "OOOOHHIDIIIIDIDIDDIIDROOOOHOOHHHH")) (.split (.split (.leaf "ORH") (.split (.split (.leaf "ORH") (.split (.split (.leaf "ORH") (.split (.split (.leaf "ORH") (.split (.leaf "ORH") (.split (.leaf "ORH") (.split (.split (.split (.split (.leaf "ORH") (.leaf "DDDDIIIDIIDIDDIDIDIIIDIIDIIDIIDIIDIDDIRHOOOOOOOOOOOOOOOOOOHOHHOOHOHHOOHHOOOOOHOOHHOOHHOHHOHHHHHHIIIIII")) (.leaf "ORH")) (.leaf "ORH")) (.leaf "ORH"))))) (.leaf "ORH"))) (.leaf "ORH"))) (.leaf "ORH"))) (.leaf "ORH")))))
  | 1 => .leaf "ODDIDDIDDIIDIDDIIIDDIIRHHOHHOHHI"
  | 2 => .leaf "IDDIDIDDIIDIDGOHOHOHHOHHHHHHI"
  | _ => .leaf "DIDDIDIDDIDDIIDDIDDIIIDDIIDDIIIRHHHIII"

private def scale (i : Fin 4) : ℕ := 2^(6+i.val)
private def u₀ (i : Fin 4) : ℕ := match i.val with
  | 0 => 5139233 | 1 => 9857825 | 2 => 19295009 | _ => 420641
private def t₀ (i : Fin 4) : ℕ := match i.val with
  | 0 => 2768461597553 | 1 => 2655163712941 | 2 => 2598514770635 | _ => 28324471153
private def base (i : Fin 4) : Form := (2^21*u₀ i,309237645312*scale i)
private def head (i : Fin 4) : Form := (t₀ i,5083731656658)
private def Valid (i : Fin 4) : Prop :=
  Odd (t₀ i) ∧ 3^24*u₀ i+8191=8192*scale i*t₀ i ∧ (2^21*u₀ i)%9=1 ∧
  Nat.Coprime (16384*scale i) (3^24) ∧ Nat.Coprime 9 (16384*scale i) ∧
  u₀ i < 147456*scale i ∧ check (tree i) (base i) (head i)=true
private instance (i : Fin 4) : Decidable (Valid i) := by unfold Valid;infer_instance
set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem certificates : ∀ i : Fin 4,Valid i := by decide +kernel

private theorem coordinate (i : Fin 4) {u v t : ℕ} (adm : (2^21*u)%9=1)
    (physical : 3^24*u=1+8192*v) (width : v+1=scale i*t) (odd : Odd t) :
    ∃ j : ℕ, value (base i) j=2^21*u ∧ value (head i) j=t := by
  obtain ⟨odd₀,seed,adm₀,cop1,cop2,small,_⟩ := certificates i
  have eq : 3^24*u+8191=8192*scale i*t := by clear * -physical width; rw [physical,Nat.mul_assoc,←width];omega
  have bit : t ≡ t₀ i [MOD 2] := (Nat.odd_iff.mp odd).trans (Nat.odd_iff.mp odd₀).symm
  have bin : 8192*scale i*t ≡ 8192*scale i*t₀ i [MOD 16384*scale i] := by
    rw [show 16384*scale i=(8192*scale i)*2 by ring]
    exact bit.mul_left' _
  rw [←eq,←seed] at bin
  have ub := (Nat.ModEq.add_right_cancel' 8191 bin).cancel_left_of_coprime cop1
  have ut : u ≡ u₀ i [MOD 9] :=
    Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 9 (2^21)) (adm.trans adm₀.symm)
  have ur : u%(147456*scale i)=u₀ i := by
    have both := (Nat.modEq_and_modEq_iff_modEq_mul cop2).mp ⟨ut,ub⟩
    change u%(9*(16384*scale i))=u₀ i%(9*(16384*scale i)) at both
    rw [show 9*(16384*scale i)=147456*scale i by ring,Nat.mod_eq_of_lt small] at both
    exact both
  let j := u/(147456*scale i)
  have eu : u₀ i+(147456*scale i)*j=u := by rw [←ur];exact Nat.mod_add_div _ _
  refine ⟨j,?_,?_⟩
  · change 2^21*u₀ i+309237645312*scale i*j=2^21*u
    rw [←eu];ring
  · change t₀ i+5083731656658*j=t
    have same : (8192*scale i)*(t₀ i+5083731656658*j)=(8192*scale i)*t := by
      rw [←eq,←eu]
      nlinarith only [seed]
    exact Nat.eq_of_mul_eq_mul_left (by dsimp [scale];positivity) same

/-- Each of the four exact heights 6, 7, 8, 9 has its odd cofactor funded
at every physical index, using only the genuine parent rank W(2^21*u). -/
theorem paidCofactors {P : ℕ→Prop} {W : ℕ→ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {u v h t : ℕ} (adm : (2^21*u)%9=1) (physical : 3^24*u=1+8192*v)
    (hlo : 6 ≤ h) (hhi : h ≤ 9) (width : v+1=2^h*t) (odd : Odd t)
    (below : TriplingAgreementBelowWith W P (2^21*u)) : P t ↔ P 1 := by
  let i : Fin 4 := ⟨h-6,by omega⟩
  have sc : scale i=2^h := by unfold scale;congr 1;dsimp [i];omega
  obtain ⟨j,b,x⟩ := coordinate i adm physical (sc.symm ▸ width) odd
  have result := applyTree hp hw (tree i) (base i) (head i) j
    (certificates i).2.2.2.2.2.2 (b.symm ▸ below)
  rwa [x] at result

#print axioms paidCofactors
end CollatzConjecture.TriplingClockThirteenDepthTwentyOneHighCoverage



namespace CollatzConjecture.TriplingClockThirteenDepthTwentyOneHighCoverage
open TriplingClockThirteenDepthTwentyOneHighRun

theorem fullHeight {P : ℕ→Prop} {W : ℕ→ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {u v h t : ℕ} (adm : (2^21*u)%9=1) (ov : Odd v) (physical : 3^24*u=1+8192*v)
    (hh : 6 ≤ h) (width : v+1=2^h*t) (ot : Odd t)
    (below : TriplingAgreementBelowWith W P (2^21*u)) :
    P (2^21*u) ↔ P (9*(2^21*u)-1) := by
  by_cases hi : 10 ≤ h
  · exact highAgreement hp hw adm ov physical hi width below
  have hu : 0 < u := by clear * -adm;by_contra! z;simp [show u=0 by omega] at adm
  have low := lowerAt hp hw hu below
  have top := upperAtWidth hp hw hu adm ov physical (by omega) width below
  exact low.trans (top.trans (paidCofactors hp hw adm physical hh (by omega) width ot below)).symm

/-- The entire original-W family v≡63 mod 64, including all valuations and all odd parts. -/
theorem entireSixtyFour {P : ℕ→Prop} {W : ℕ→ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {u v : ℕ} (adm : (2^21*u)%9=1) (ov : Odd v) (physical : 3^24*u=1+8192*v)
    (congr : 64∣v+1) (below : TriplingAgreementBelowWith W P (2^21*u)) :
    P (2^21*u) ↔ P (9*(2^21*u)-1) := by
  obtain ⟨q,hq⟩ := congr
  have hqpos : q ≠ 0 := by clear * - hq; omega
  obtain ⟨a,t,ot,fac⟩ := Nat.exists_eq_two_pow_mul_odd hqpos
  have factor : v+1 = 2^(6+a)*t := by
    rw [hq,fac,pow_add]
    ring
  exact fullHeight (h:=6+a) (t:=t) hp hw adm ov physical (Nat.le_add_right _ _) factor ot below

#print axioms entireSixtyFour
end CollatzConjecture.TriplingClockThirteenDepthTwentyOneHighCoverage
