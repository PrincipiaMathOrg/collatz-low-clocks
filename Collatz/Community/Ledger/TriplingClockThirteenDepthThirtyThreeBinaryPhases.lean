import Collatz.Community.Ledger.TriplingClockThirteenHundredAdaptiveThirty
import Collatz.Community.Ledger.TriplingClockFourCofactors

/-! One light gate carries the original upper arm to a signed middle head.
Separate original-budget routes pay the two possible neighbors. -/
namespace CollatzConjecture.TriplingClockThirteenAdaptiveInterval
open TriplingAffineRoute

structure Row where
  parent : EarlySignedAffine
  child : EarlySignedAffine
  head : EarlySignedAffine
  incoming : ℕ×ℕ
  middleClock : ℕ×ℕ
  leftWord : String
  rightWord : String

private def form (x : EarlySignedAffine) : Form := (x.seed,x.stride)
private def crest (m : ℕ) (x : EarlySignedAffine) : EarlySignedAffine := ⟨m*x.seed-1,m*x.stride⟩
private def digits (w : String) := w.toList.map (fun c =>
  match c with
  | 'D' => 0 | 'H' => 1 | 'O' => 2 | 'I' => 3 | 'G' => 4 | 'R' => 5 | _ => 6)

def Row.Valid (r : Row) : Prop :=
  0<r.parent.seed ∧ r.parent.seed%64=0 ∧ r.parent.stride%64=0 ∧ 0<r.head.seed ∧
  0<r.child.seed ∧ r.child.seed%9=1 ∧ r.child.stride%9=0 ∧
  r.child.seed<r.parent.seed ∧ r.child.stride≤r.parent.stride ∧ light (form r.child)=true ∧
  earlySignedCheck r.parent r.child 0 r.incoming (crest 9 r.parent) []=true ∧
  earlySignedCheck r.parent (crest 3 r.head) 0 r.middleClock (crest 9 r.child) []=true ∧
  TriplingClockFourCofactors.checkRelativeRoute (form r.parent) (form (crest 1 r.head)) 38 (digits r.leftWord)=true ∧
  TriplingClockFourCofactors.checkRelativeRoute (form r.parent) (form (crest 9 r.head)) 38 (digits r.rightWord)=true
instance (r : Row) : Decidable r.Valid := by unfold Row.Valid;infer_instance

private theorem coords (m : ℕ) (x : EarlySignedAffine) (xp : 0<x.seed) (mp : 0 < m) (j : ℕ) :
    (crest m x).value j=m*x.value j-1 := by
  dsimp [crest,EarlySignedAffine.value]
  rw [Nat.mul_add,←Nat.mul_assoc]
  have := Nat.mul_pos mp xp
  omega

private theorem strip {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (e u : ℕ) : P (2^e*u) ↔ P u := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ',Nat.mul_assoc];exact (hp _).trans (by simpa [shortcutStep] using ih)

/-- Both signed phases give the complete agreement at the original parent. -/
theorem funded {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {r : Row} (ok : r.Valid) (j : ℕ)
    (below : TriplingAgreementBelowWith W P (r.parent.value j)) :
    P (r.parent.value j) ↔ P (9*r.parent.value j-1) := by
  obtain ⟨bp,bs,bt,ap,cp,cs,ct,small,le,light,pre,post,l,rh⟩ := ok
  let B:=r.parent.value j
  have rank : B≤W B := (extendedTriplingWeight_ge _).trans (hw.1 _)
  have Bpos : 0<B := bp.trans_le (Nat.le_add_right _ _)
  have div : B%64=0 := by change (r.parent.seed+r.parent.stride*j)%64=0;rw [Nat.add_mod,Nat.mul_mod,bs,bt];simp
  have bshape : B=2^6*(B/64) := by clear * - div;omega
  have lower : P B ↔ P 1 := by
    have eq := strip hp 6 (B/64)
    rw [←bshape] at eq
    exact eq.trans (TriplingInitialInterval38.initial_interval hp hw below
      (by clear * - Bpos bshape;omega : 0<B/64)
      ((by clear * - Bpos bshape;omega : 38*(B/64)<B).trans_le rank))
  have pos : 0<r.child.value j := cp.trans_le (Nat.le_add_right _ _)
  have adm : r.child.value j%9=1 := by
    unfold EarlySignedAffine.value;rw [Nat.add_mod,Nat.mul_mod,ct,zero_mul,Nat.zero_mod,add_zero,cs]
  have cheap : W (r.child.value j)≤r.child.value j := light_sound hw light j
  have cost := cheap.trans_lt ((Nat.add_lt_add_of_lt_of_le small (Nat.mul_le_mul_right j le)).trans_le rank)
  have paid := below _ pos adm cost
  have a := earlySignedCheck_sound hp hw pre j le_rfl below
  have b := earlySignedCheck_sound hp hw post j le_rfl below
  rw [coords 9 _ bp (by decide)] at a
  rw [coords 9 _ cp (by decide),coords 3 _ ap (by decide)] at b
  have top := a.trans (paid.trans b)
  have side {m : ℕ} (mp : 0 < m) {w : String}
      (pass : TriplingClockFourCofactors.checkRelativeRoute (form r.parent) (form (crest m r.head)) 38 (digits w)=true) :
      P (m*r.head.value j-1) ↔ P 1 := by
    obtain ⟨y,yp,fee,labels⟩ := TriplingClockFourCofactors.relative_route_sound hp hw pass j below
    change P ((crest m r.head).value j) ↔ P y at labels
    rw [coords m _ ap mp] at labels
    exact labels.trans (TriplingInitialInterval38.initial_interval hp hw below yp (fee.trans_le rank))
  have left : P (r.head.value j-1) ↔ P 1 := by simpa using side (by decide : 0<1) l
  have right := side (by decide : 0<9) rh
  have p : 0<r.head.value j := ap.trans_le (Nat.le_add_right _ _)
  obtain ⟨k,w,odd,shape⟩ := Nat.exists_eq_two_pow_mul_odd p.ne'
  have choice := TriplingClockThirteenHundredAdaptiveThirty.signedThreeChoice hp shape odd
  apply lower.trans
  apply Iff.symm
  apply top.trans
  by_cases phase : (3^k*w)%4=3
  · exact (choice.1 phase).trans left
  · exact (choice.2 phase).trans right
#print axioms funded
end CollatzConjecture.TriplingClockThirteenAdaptiveInterval

namespace CollatzConjecture.TriplingClockThirteenDepthThirtyThreeBinaryPhases
open TriplingClockThirteenAdaptiveInterval

/-- The physical parent on the remaining charge at depth thirty-three. -/
def parent (j : ℕ) := 218804622787260448768+18174862186417659838464*j

/-- The normalized paid-gate upper head. -/
def nativeHead (j : ℕ) := 106699671896639092753+8862938119652501095929*j

private def row0 : Row := ⟨⟨72918253368457899802624,145398897491341278707712⟩,⟨36459126684228949901308,72699448745670639353856⟩,⟨4444806518813330434559,8862938119652501095929⟩,(47,46),(49,0),
  "DDDIIDIIDIDIDIIDIIIDIIDIIDIIDIIDIIDIIDIIDIIDIIIDDIDIDIDDDIIDDIIIRHHHOOOOOOOOHOHHOOHHHHHHHHHHHHHHHHHHHHHHHHHHHHHHOOHHOOHHOHHHOOOHH",
  "IDDIIDIDDIIIDDIDIIIDIIDIIDIIDIIDIIDIIDIIDIIDIIDDDDDIDIIIIIIIIIIIIIIIII"⟩

private def row1 : Row := ⟨⟨127442839927710879318016,145398897491341278707712⟩,⟨63721419963855439659004,72699448745670639353856⟩,⟨2589469437894339448511,2954312706550833698643⟩,(47,46),(49,0),
  "",
  "IIDDDDDDDIDDIIDIDIIIIIIIIIIIIIIIIII"⟩

private def row2 : Row := ⟨⟨54743391182040239964160,290797794982682557415424⟩,⟨27371695591020119982076,145398897491341278707712⟩,⟨5005408880785151696352,26588814358957503287787⟩,(47,46),(50,0),
  "DDIDIDIIDDDDDDDIIIDIIIRHHHOHHHHHHOOHHHHHOHHHH",
  "IIDDIDIDDIRDIDIDDIDIIIIIIIIIIIII"⟩

set_option maxHeartbeats 1500000 in
private theorem checks : row0.Valid ∧ row1.Valid ∧ row2.Valid := by decide +kernel

/-- These three classes include all native heads divisible by eight, one
odd class modulo eight, and the 12 modulo 16 valuation-two phase. -/
theorem depthThirtyThreePaidHeadPhases {P : ℕ→Prop} {W : ℕ→ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (j : ℕ) (below : TriplingAgreementBelowWith W P (parent j))
    (guard : nativeHead j%8=0 ∨ nativeHead j%8=5 ∨ nativeHead j%16=12) :
    P (parent j) ↔ P (9*parent j-1) := by
  obtain ⟨ok0,ok1,ok2⟩ := checks
  have nu8 : nativeHead j%8=(1+j)%8 := by
    unfold nativeHead;rw [Nat.add_mod,Nat.mul_mod];norm_num
  have nu16 : nativeHead j%16=(1+9*j)%16 := by
    unfold nativeHead;rw [Nat.add_mod,Nat.mul_mod];norm_num
  rcases guard with g|g|g
  · have res : j%8=7 := by rw [nu8] at g; clear * - g;omega
    have coord : row1.parent.value (j/8)=parent j := by
      have div:=Nat.mod_add_div j 8
      rw [res] at div
      dsimp only [row1,parent,EarlySignedAffine.value];rw [←div];omega
    rw [←coord] at below ⊢
    exact funded hp hw ok1 _ below
  · have res : j%8=4 := by rw [nu8] at g; clear * - g;omega
    have coord : row0.parent.value (j/8)=parent j := by
      have div:=Nat.mod_add_div j 8
      rw [res] at div
      dsimp only [row0,parent,EarlySignedAffine.value];rw [←div];omega
    rw [←coord] at below ⊢
    exact funded hp hw ok0 _ below
  · have res : j%16=3 := by rw [nu16] at g; clear * - g;omega
    have coord : row2.parent.value (j/16)=parent j := by
      have div:=Nat.mod_add_div j 16
      rw [res] at div
      dsimp only [row2,parent,EarlySignedAffine.value];rw [←div];omega
    rw [←coord] at below ⊢
    exact funded hp hw ok2 _ below

/-- Original physical coordinates for the residual on which the signed
phase comparison is applied. -/
theorem depthThirtyThreePhysicalPhases {P : ℕ→Prop} {W : ℕ→ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {B u v : ℕ} (base : B=2^33*u) (physical : 3^35*u=1+2^13*v) (odd : Odd v)
    (charge : B%129140163=48427570)
    (guard : let X:=nativeHead (B/18174862186417659838464)
             X%8=0 ∨ X%8=5 ∨ X%16=12)
    (below : TriplingAgreementBelowWith W P B) : P B ↔ P (9*B-1) := by
  have eq : 3^35*u ≡ 3^35*5779 [MOD 16384] := by
    change (3^35*u)%16384=8193
    rw [physical]
    obtain ⟨t,ht⟩ := odd
    clear * - ht;omega
  have ue := Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 16384 (3^35)) eq
  have bin : B ≡ 218804622787260448768 [MOD 140737488355328] := by
    rw [base]
    exact (ue.mul_left' (2^33)).trans (by decide)
  have tri : B ≡ 218804622787260448768 [MOD 129140163] := charge
  have comb := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 140737488355328 129140163)).mp ⟨bin,tri⟩
  change B%18174862186417659838464=218804622787260448768 at comb
  let j:=B/18174862186417659838464
  have coord : B=parent j := by unfold parent j;rw [←comb,Nat.mod_add_div]
  rw [coord] at below ⊢
  exact depthThirtyThreePaidHeadPhases hp hw j below guard

#print axioms depthThirtyThreePhysicalPhases

#print axioms depthThirtyThreePaidHeadPhases
end CollatzConjecture.TriplingClockThirteenDepthThirtyThreeBinaryPhases
