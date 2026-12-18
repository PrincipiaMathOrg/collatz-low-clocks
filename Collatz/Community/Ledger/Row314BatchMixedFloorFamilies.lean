import Collatz.Community.Ledger.Row314BatchMixedFloorBudget
import Collatz.Community.Ledger.Row314BatchMixedFloorContacts
import Collatz.Ledger.GapTwoSignedCorner

namespace CollatzConjecture.Row314BatchMixedFloorFamilies

open Function
open Row314SmallerTransfers (Meets)
open Row314BatchRetainedShield (stock K)
open Row314BatchFloorDoubling (M)
open private signedRun upper laps ones from Collatz.Community.Ledger.Row314BatchMixedFloorContacts
open private shortcutIterate_alternating from Collatz.Ledger.AlternatingExit
open private weaverGate_allOdd from Collatz.Ledger.WeaverGateAlternates
open private on_ray unit gap from Collatz.Community.Ledger.Row314BatchMixedFloorBudget
open private gapTwoSignedStep_natCast gapTwoSignedIterate_natCast from Collatz.Ledger.GapTwoSignedCorner

set_option maxRecDepth 80000
set_option maxHeartbeats 3000000

/-- A finite parity certificate for the signed trajectory from −n to −m. -/
structure Entry (j o n m : ℕ) : Prop where
  size : n ≤ 2^j
  out : m ≤ 3^o
  value : shortcutStep^[j] (2^j-n) = 3^o-m
  slope : shortcutSlope j (2^j-n) = 3^o

private abbrev scale (u v : ℕ) := 2^u*3^v

private theorem expand (z u v k : ℕ) : z*scale (u+k) v=z*scale u v*2^k := by
  simp only [scale,pow_add]
  ac_rfl

private theorem Entry.run {j o n m : ℕ} (e : Entry j o n m) (i v q : ℕ) (hq : 0<q) :
    shortcutStep^[j] (scale (j+i) v*q-n) = scale i (o+v)*q-m :=
  signedRun e.size e.out e.value e.slope i v q hq

/-- A complete block of signed cycle laps buys any prescribed multiplicative margin. -/
theorem lap_margin (p r s n : ℕ) (h : 2*2^(p*s) ≤ 3^(r*s)) :
    2^n*2^(p*(s*n)) ≤ 3^(r*(s*n)) := by
  simpa only [Nat.mul_assoc, mul_pow, ← pow_mul] using Nat.pow_le_pow_left h n

private structure Port (m : ℕ) where
  center : ℕ
  j : ℕ
  o : ℕ
  t : ℕ
  h : ℕ
  p : ℕ
  r : ℕ
  s : ℕ
  lower : Entry j o center m
  higher : Entry t h (9*center+1) 1
  cycle : ∀ k w : ℕ, 0<w → shortcutStep^[p*k] ((2^p)^k*w-m)=(3^r)^k*w-m
  gain : 2*2^(p*s) ≤ 3^(r*s)
  donor : ∀ u v q : ℕ, 128 ≤ u → 8 ≤ v → 0<q → Row314DirectSupport.Donors (scale u v*q-center)
  clock : t ≤ 128

private theorem dividesScale {t h u v d : ℕ} (ht : t≤u) (hv : h≤v) (hd : d=scale t h) :
    d ∣ scale u v := by
  rw [hd]
  exact Nat.mul_dvd_mul (pow_dvd_pow _ ht) (pow_dvd_pow _ hv)

private theorem baseScale {u v : ℕ} (hu : 128≤u) (hv : 8≤v) : scale 128 8 ≤ scale u v :=
  Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hu) (Nat.pow_le_pow_right (by decide) hv)

private def one : Port 1 where
  center := 1418422137038
  j := 118
  o := 49
  t := 118
  h := 47
  p := 1
  r := 1
  s := 2
  lower := ⟨by decide,by decide,by decide +kernel,by decide +kernel⟩
  higher := ⟨by decide,by decide,by decide +kernel,by decide +kernel⟩
  cycle := fun k w hw => by simpa only [one_mul,pow_one] using weaverGate_allOdd k w hw
  gain := by decide
  clock := by decide
  donor u v q hu hv hq := by
    obtain ⟨z,eq⟩ := on_ray (s:=scale u v) (r:=31129325362) (a:=1418422137038) (d:=19327352832)
      hq ((by decide : 1418422137038+31129325362 ≤ scale 128 8).trans (baseScale hu hv))
      (by decide) (dividesScale (t:=31) (h:=2) (by omega) (by omega) (by decide))
    rw [eq]
    exact Row314DirectSupport.Donors.gate0 z

private def five : Port 5 where
  center := 258780967118
  j := 102
  o := 42
  t := 87
  h := 29
  p := 3
  r := 2
  s := 6
  lower := ⟨by decide,by decide,by decide +kernel,by decide +kernel⟩
  higher := ⟨by decide,by decide,by decide +kernel,by decide +kernel⟩
  cycle := shortcutIterate_alternating
  gain := by decide
  clock := by decide
  donor u v q hu hv hq := by
    obtain ⟨z,eq⟩ := on_ray (s:=scale u v) (r:=31129325362) (a:=258780967118) (d:=19327352832)
      hq ((by decide : 258780967118+31129325362 ≤ scale 128 8).trans (baseScale hu hv))
      (by decide) (dividesScale (t:=31) (h:=2) (by omega) (by omega) (by decide))
    rw [eq]
    exact Row314DirectSupport.Donors.gate0 z

private def seventeen : Port 17 where
  center := 2722724785358
  j := 99
  o := 39
  t := 111
  h := 42
  p := 11
  r := 7
  s := 11
  lower := ⟨by decide,by decide,by decide +kernel,by decide +kernel⟩
  higher := ⟨by decide,by decide,by decide +kernel,by decide +kernel⟩
  cycle := shortcutIterate_minusSeventeenBlocks
  gain := by decide
  clock := by decide
  donor u v q hu hv hq := by
    obtain ⟨z,eq⟩ := on_ray (s:=scale u v) (r:=524270490418) (a:=2722724785358) (d:=463856467968)
      hq ((by decide : 2722724785358+524270490418 ≤ scale 128 8).trans (baseScale hu hv))
      (by decide) (dividesScale (t:=34) (h:=3) (by omega) (by omega) (by decide))
    rw [eq]
    exact Row314DirectSupport.Donors.gate11 z

private structure Leg (n e : ℕ) where
  u : ℕ
  v : ℕ
  x : ℕ
  y : ℕ
  i : ℕ
  c : ℕ
  affordable : 2*K*scale x y ≤ scale u v
  donor : ∀ q, 0<q → Row314DirectSupport.Donors (scale x y*q-c)
  enter : ∀ q, 0<q → Meets (scale u (v+e)*q-n) (scale x y*q-c)
  leave : ∀ q, 0<q → Meets (9*(scale x y*q-c)-1) (M*(2^i*q)-1)

private theorem affine_leg {j o n m : ℕ} (entry : Entry j o n m) (e : ℕ) (b : Port m) :
    Nonempty (Leg n e) := by
  let a := 2*K * scale (192+b.j) (8+e+o)
  obtain ⟨blocks,hblocks⟩ : ∃ blocks : ℕ, a≤2^blocks :=
    ⟨Nat.log 2 a+1,(Nat.lt_pow_succ_log_self (by decide : 1<2) a).le⟩
  let k := b.s*blocks
  let u := j+192
  let v := b.o+b.r*k+8
  let x := 192+b.j+b.p*k
  let y := 8+e+o
  let f := x-b.t
  let l := b.h+y+2-6
  have ht := b.clock
  have fx : b.t+f=x := by dsimp [f,x]; omega
  have l6 : l+6=b.h+(y+2) := by dsimp [l,y]; omega
  have fl : 60≤l+f := by dsimp [l,f,x]; omega
  refine ⟨⟨u,v,x,y,l+f-60,b.center,?_,?_,?_,?_⟩⟩
  · have fac : 2*K*scale x y = a*2^(b.p*k) := expand _ _ _ _
    rw [fac]
    apply (Nat.mul_le_mul_right _ hblocks).trans
    apply (lap_margin b.p b.r b.s blocks b.gain).trans
    have vp : b.r*k≤v := by dsimp [v]; omega
    exact (Nat.pow_le_pow_right (by decide : 0<3) vp).trans (Nat.le_mul_of_pos_left _ (by positivity))
  · intro q hq
    exact b.donor x y q (by dsimp [x]; omega) (by dsimp [y]; omega) hq
  · intro q hq
    refine ⟨j,b.p*k+b.j,?_⟩
    have bx : b.j+(b.p*k+192)=x := by dsimp [x]; omega
    have sy : b.r*k+(b.o+y)=o+(v+e) := by dsimp [v,y]; omega
    rw [entry.run 192 (v+e) q hq,iterate_add_apply,← bx,b.lower.run _ _ _ hq]
    exact ((laps b.cycle k 192 (b.o+y) q hq).trans (by rw [sy])).symm
  · intro q hq
    refine ⟨b.t,l,?_⟩
    rw [upper,← fx,b.higher.run _ _ _ hq]
    rw [← l6]
    exact (ones l f q hq fl).symm

private theorem reserve (bill debit : ℕ) : ∃ w : ℕ, bill*2^w + debit < 3^w := by
  let n := Nat.log 2 (bill+debit+1)+1
  refine ⟨2*n,?_⟩
  have h : (bill+debit+1)*2^(2*n) ≤ 3^(2*n) := by
    apply (Nat.mul_le_mul_right _ (Nat.lt_pow_succ_log_self (by decide : 1<2) (bill+debit+1)).le).trans
    simpa only [Nat.one_mul] using
      (show 2^n*2^(2*n) ≤ 3^(2*n) by
        simpa only [Nat.one_mul,mul_pow,← pow_mul] using
          Nat.pow_le_pow_left (by decide : 2*2^2 ≤ (3:ℕ)^2) n)
  have d := Nat.le_mul_of_pos_right debit (by positivity : 0<2^(2*n))
  have p : 0<2^(2*n) := by positivity
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul] at h
  omega

private theorem absorb {x i u v q : ℕ} (hq : 0<q)
    (contact : Meets x (M*(2^i*(scale u v*q))-1)) :
    Meets x (M*(2^(i+u+v)*q)-1) := by
  obtain ⟨r,s,h⟩ := contact
  refine ⟨r,s+v,?_⟩
  rw [iterate_add_apply,show M*(2^(i+u+v)*q)=2^v*(M*(2^(i+u)*q)) by rw [pow_add]; ac_rfl,
    weaverGate_allOdd _ _ (by unfold M; positivity)]
  have z : 3^v*(M*(2^(i+u)*q))=M*(2^i*(scale u v*q)) := by
    simp only [scale,pow_add]
    ac_rfl
  rw [z]
  exact h

private abbrev cap (i j : ℕ) := max 75 (58+max i j)

private theorem price {A D S n q : ℕ} (twice : 2*K*D≤A)
    (reserve : n<S) (hD : 0<D) (hq : 0<q) :
    K*(D*S*q) < A*S*q-n := by
  have kk : 0<K := Nat.succ_pos _
  have h := Nat.mul_le_mul_right S twice
  have d : S ≤ K*D*S := Nat.le_mul_of_pos_left _ (Nat.mul_pos kk hD)
  have eqn : 2*K*D*S = K*D*S+K*D*S := by ring
  rw [eqn] at h
  have g := gap (p:=K*D*S) (s:=A*S) (a:=n) (by omega) hq
  simpa only [Nat.mul_assoc] using g

private theorem smoothPair {b : ℕ} (l : Leg b 0) (r : Leg (9*b+1) 2) :
    ∃ A : ℕ, (∃ u v, A=scale u v) ∧ b<A ∧ ∀ q, 0<q → Row314BatchMixedPrice.Covered (A*q-b) := by
  let a := scale l.u l.v*scale r.u r.v
  let d := scale l.x l.y*scale r.u r.v
  let f := scale r.x r.y*scale l.u l.v
  let i := l.i+r.u+r.v
  let j := r.i+l.u+l.v
  let bill := M*2^(cap i j)
  obtain ⟨w,room⟩ := reserve bill (b+l.c+1)
  have ha : 0<a := by dsimp [a,scale]; positivity
  have hd : 0<d := by dsimp [d,scale]; positivity
  have hf : 0<f := by dsimp [f,scale]; positivity
  have wpos : 0<3^w := by positivity
  have rb : b<3^w := by omega
  have dc : 2*K*d≤a := by
    simpa only [a,d,← Nat.mul_assoc] using Nat.mul_le_mul_right (scale r.u r.v) l.affordable
  have fc : 2*K*f≤a := by
    have z := Nat.mul_le_mul_right (scale l.u l.v) r.affordable
    calc 2*K*f = (2*K*scale r.x r.y)*scale l.u l.v := by dsimp [f]; ac_rfl
         _ ≤ scale r.u r.v*scale l.u l.v := z
         _ = a := Nat.mul_comm _ _
  have smooth : a*3^w=scale (l.u+r.u) (l.v+r.v+w) := by
    simp only [a,scale,pow_add]
    ac_rfl
  refine ⟨a*3^w,⟨_,_,smooth⟩,rb.trans_le (Nat.le_mul_of_pos_left _ ha),?_⟩
  intro q hq
  let ql := scale r.u (r.v+w)*q
  let qr := scale l.u (l.v+w)*q
  have qlp : 0<ql := by dsimp [ql,scale]; positivity
  have qrp : 0<qr := by dsimp [qr,scale]; positivity
  let C := scale l.x l.y*ql-l.c
  let E := scale r.x r.y*qr-r.c
  have cform : C=d*3^w*q-l.c := by dsimp only [C,d,ql,scale]; rw [pow_add]; congr 1; ac_rfl
  have eform : E=f*3^w*q-r.c := by dsimp only [E,f,qr,scale]; rw [pow_add]; congr 1; ac_rfl
  obtain ⟨cp,cm,cs⟩ := unit (l.donor ql qlp)
  obtain ⟨ep,em,es⟩ := unit (r.donor qr qrp)
  change stock C=C at cs
  change stock E=E at es
  have enter : Meets (a*3^w*q-b) C := by
    have eqn : a*3^w*q=scale l.u (l.v+0)*ql := by
      simp only [a,ql,scale,Nat.add_zero,pow_add]
      ac_rfl
    rw [eqn]
    exact l.enter ql qlp
  have exit : Meets (9*(a*3^w*q-b)-1) E := by
    have eqn : 9*(a*3^w*q-b)-1=scale r.u (r.v+2)*qr-(9*b+1) := by
      rw [Nat.mul_sub,Nat.sub_sub]
      congr 1
      dsimp only [a,qr,scale]
      simp only [pow_add,show (3:ℕ)^2=9 by decide]
      ac_rfl
    exact eqn ▸ r.enter qr qrp
  have left : Meets (9*C-1) (M*(2^(i+w)*q)-1) := by
    simpa only [i,Nat.add_assoc] using absorb hq (l.leave ql qlp)
  have right : Meets (9*E-1) (M*(2^(j+w)*q)-1) := by
    simpa only [j,Nat.add_assoc] using absorb hq (r.leave qr qrp)
  refine ⟨C,E,q,i+w,j+w,cp,cm,ep,em,hq,?_,?_,?_,enter,exit,left,right⟩
  · rw [cs,cform]
    exact (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans_lt (price dc rb hd hq)
  · rw [es,eform]
    exact (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans_lt (price fc rb hf hq)
  · rw [cs,cform]
    have capLe : cap (i+w) (j+w) ≤ cap i j+w := by dsimp [cap]; omega
    have billLe : M*2^(cap (i+w) (j+w)) ≤ bill*2^w := by
      calc M*2^(cap (i+w) (j+w)) ≤ M*2^(cap i j+w) :=
             Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) capLe)
           _ = bill*2^w := by rw [pow_add]; exact (Nat.mul_assoc _ _ _).symm
    have bigger : 3^w ≤ d*3^w := Nat.le_mul_of_pos_left _ hd
    exact (Nat.mul_le_mul_right q billLe).trans
      (gap (s:=d*3^w) (a:=l.c) (p:=bill*2^w) (by omega) hq).le

private theorem pair {b : ℕ} (l : Leg b 0) (r : Leg (9*b+1) 2) :
    ∃ A : ℕ, b<A ∧ ∀ q, 0<q → Row314BatchMixedPrice.Covered (A*q-b) := by
  obtain ⟨A,_,funded⟩ := smoothPair l r
  exact ⟨A,funded⟩

/-- A finite entry certificate on both arms produces a full positive progression
    for which both Floor helpers and their normalized comparison are funded. -/
theorem covered_family {b j o t h : ℕ}
    (entries : (Entry j o b 5 ∧ Entry t h (9*b+1) 17) ∨
               (Entry j o b 17 ∧ Entry t h (9*b+1) 5)) :
    ∃ A : ℕ, b<A ∧ ∀ q, 0<q → Row314BatchMixedPrice.Covered (A*q-b) := by
  rcases entries with ⟨lo,hi⟩ | ⟨lo,hi⟩
  · exact pair (affine_leg lo 0 five).some (affine_leg hi 2 seventeen).some
  · exact pair (affine_leg lo 0 seventeen).some (affine_leg hi 2 five).some

/-- A funded progression preserving the center modulo a prescribed chart modulus. -/
def Funded (b d : ℕ) : Prop :=
    ∃ A : ℕ, b<A ∧ d ∣ A ∧ ∀ q, 0<q →
      (A*q-b)%576=82 ∧ Row314BatchMixedPrice.Covered (A*q-b) ∧
      ∀ (extra P : ℕ → Prop) (_ : ∀ x, P x ↔ P (shortcutStep x)),
        Row314CommonRank.Below (Row314BatchShieldCrossed.cost extra) P (A*q-b) →
        ThreeLowPairRank.Q P (A*q-b)

private theorem fund {b d : ℕ} (h1 : b%576=494) (hd : 0<d)
    (family : ∃ A : ℕ, b<A ∧ ∀ q, 0<q → Row314BatchMixedPrice.Covered (A*q-b)) :
    Funded b d := by
  obtain ⟨s,hs,fam⟩ := family
  have pos : 0<576*d := by positivity
  refine ⟨s*(576*d),hs.trans_le (Nat.le_mul_of_pos_right _ pos),dvd_mul_of_dvd_right (dvd_mul_left _ _) _,?_⟩
  intro q hq
  have paid := fam (576*d*q) (Nat.mul_pos pos hq)
  rw [← Nat.mul_assoc] at paid
  have bound : b<s*(576*d)*q := hs.trans_le ((Nat.le_mul_of_pos_right _ pos).trans
    (Nat.le_mul_of_pos_right _ hq))
  have eqn : s*(576*d)*q=576*(s*d*q) := by ac_rfl
  have mod_rule (t : ℕ) (big : b<576*t) : (576*t-b)%576=82 := by omega
  have residue : (s*(576*d)*q-b)%576=82 := eqn ▸ mod_rule _ (eqn ▸ bound)
  exact ⟨residue,paid,fun _ _ inv => Row314BatchMixedPrice.pay inv residue paid⟩

/-- Either orientation of the two distinct basin entries pays at all same-stock promotions. -/
theorem pay_family {b j o t h : ℕ} (h1 : b%576=494) (d : ℕ) (hd : 0<d)
    (entries : (Entry j o b 5 ∧ Entry t h (9*b+1) 17) ∨
               (Entry j o b 17 ∧ Entry t h (9*b+1) 5)) : Funded b d :=
  fund h1 hd (covered_family entries)

/-- A landing of the literal signed shortcut trajectory. -/
def Hits (b m : ℕ) : Prop := ∃ j, gapTwoSignedStep^[j] (-(b:ℤ)) = -(m:ℤ)

private theorem castSlope (n x : ℕ) : shortcutSlope n x=3^gapTwoSignedOddCount n (x:ℤ) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have he : (x:ℤ)%2=0 ↔ Even x := by rw [Nat.even_iff]; omega
    simp only [shortcutSlope,gapTwoSignedOddCount,he,gapTwoSignedStep_natCast,ih,pow_add]
    split_ifs <;> simp

private theorem certified {b m t : ℕ} (hit : Hits b m) (ht : 0<t)
    (cycle : gapTwoSignedStep^[t] (-(m:ℤ))= -(m:ℤ)) :
    ∃ j o, Entry j o b m := by
  obtain ⟨k,hk⟩ := hit
  have loop (n : ℕ) : gapTwoSignedStep^[t*n] (-(m:ℤ))= -(m:ℤ) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.mul_succ,iterate_add_apply,cycle,ih]
  let j := t*b+k
  have lands : gapTwoSignedStep^[j] (-(b:ℤ))= -(m:ℤ) := by
    dsimp [j]
    rw [iterate_add_apply,hk,loop]
  have lower : b≤j := (Nat.le_mul_of_pos_left _ ht).trans (Nat.le_add_right _ _)
  have hs := lower.trans (Nat.lt_two_pow_self (n:=j)).le
  let o := gapTwoSignedOddCount j (-(b:ℤ))
  let x := 2^j-b
  have hx : (x:ℤ) = -(b:ℤ)+(2:ℤ)^j*1 := by
    dsimp only [x]
    rw [Int.ofNat_sub hs]
    push_cast
    ring
  obtain ⟨od,ev⟩ := gapTwoSignedIterate_add_pow j (-(b:ℤ)) 1
  rw [← hx] at od ev
  rw [gapTwoSignedIterate_natCast,lands] at ev
  have endpoint : (shortcutStep^[j] x:ℤ) + (m:ℤ)=(3:ℤ)^o := by
    dsimp only [o]
    linarith
  have value : shortcutStep^[j] x + m=3^o := by exact_mod_cast endpoint
  refine ⟨j,o,⟨hs,by omega,?_,(castSlope j x).trans (congrArg ((3:ℕ)^·) od)⟩⟩
  change shortcutStep^[j] x=3^o-m
  omega

private theorem hits_leg {b : ℕ} (e : ℕ) (hit : Hits b 5 ∨ Hits b 17) : Nonempty (Leg b e) := by
  rcases hit with h|h
  · obtain ⟨j,o,cert⟩ := certified h (t:=3) (by decide) (by decide)
    exact affine_leg cert e five
  · obtain ⟨j,o,cert⟩ := certified h (t:=11) (by decide) (by decide)
    exact affine_leg cert e seventeen

/-- Each signed arm may land in either of the two negative cycles, independently. -/
theorem signed_pay_family {b : ℕ} (h1 : b%576=494) (d : ℕ) (hd : 0<d)
    (lower : Hits b 5 ∨ Hits b 17) (upperArm : Hits (9*b+1) 5 ∨ Hits (9*b+1) 17) :
    Funded b d :=
  fund h1 hd (pair (hits_leg 0 lower).some (hits_leg 2 upperArm).some)

/-- The three standard strictly negative signed shortcut cycles. -/
def KnownCycle (b : ℕ) : Prop := Hits b 1 ∨ Hits b 5 ∨ Hits b 17

private theorem known_leg {b : ℕ} (e : ℕ) (hit : KnownCycle b) : Nonempty (Leg b e) := by
  rcases hit with h|h
  · obtain ⟨j,o,cert⟩ := certified h (t:=1) (by decide) (by decide)
    exact affine_leg cert e one
  · exact hits_leg e h

/-- All nine ordered choices of signed entry cycles pay on whole positive
    progressions at the physical height-one price. -/
theorem known_cycles_pay_family {b : ℕ} (h1 : b%576=494) (d : ℕ) (hd : 0<d)
    (lower : KnownCycle b) (upperArm : KnownCycle (9*b+1)) : Funded b d :=
  fund h1 hd (pair (known_leg 0 lower).some (known_leg 2 upperArm).some)

/-- Every sufficiently deep binary and ternary level at the signed center
    pays. All positive cofactors are allowed at each pair of levels. -/
theorem known_cycles_deep {b : ℕ} (h1 : b%576=494)
    (lower : KnownCycle b) (upperArm : KnownCycle (9*b+1)) :
    ∃ U V : ℕ, ∀ H p q : ℕ, U≤H → V≤p → 0<q →
      let B := 2^H*3^p*q-b
      B%576=82 ∧ Row314BatchMixedPrice.Covered B ∧
      ∀ (extra P : ℕ → Prop) (_ : ∀ x, P x ↔ P (shortcutStep x)),
        Row314CommonRank.Below (Row314BatchShieldCrossed.cost extra) P B → ThreeLowPairRank.Q P B := by
  obtain ⟨A,⟨u,v,eq⟩,size,family⟩ := smoothPair (known_leg 0 lower).some (known_leg 2 upperArm).some
  refine ⟨max 6 u,max 2 v,?_⟩
  intro H p q hH hp hq
  have big : 0<scale H p := by unfold scale; positivity
  have div : A ∣ scale H p := dividesScale (by omega) (by omega) eq
  have bound : b<scale H p*q := size.trans_le ((Nat.le_of_dvd big div).trans (Nat.le_mul_of_pos_right _ hq))
  obtain ⟨z,hz⟩ := div
  have zp : 0<z := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hz
  have funded := family (z*q) (Nat.mul_pos zp hq)
  rw [← Nat.mul_assoc,← hz] at funded
  have div576 : 576 ∣ scale H p := dividesScale (t:=6) (h:=2) (by omega) (by omega) (by decide)
  obtain ⟨k,hk⟩ := dvd_mul_of_dvd_left div576 q
  have mod_rule (t : ℕ) (big : b<576*t) : (576*t-b)%576=82 := by omega
  have res : (scale H p*q-b)%576=82 := hk ▸ mod_rule _ (hk ▸ bound)
  exact ⟨res,funded,fun _ _ inv => Row314BatchMixedPrice.pay inv res funded⟩

#print axioms covered_family
#print axioms pay_family
#print axioms signed_pay_family
#print axioms known_cycles_pay_family
#print axioms known_cycles_deep

end CollatzConjecture.Row314BatchMixedFloorFamilies
