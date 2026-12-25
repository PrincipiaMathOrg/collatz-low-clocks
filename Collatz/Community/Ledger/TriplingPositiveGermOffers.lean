import Collatz.Community.Ledger.TriplingPositiveGermAlignment
import Collatz.Community.Ledger.TriplingIntervalGermFrame
import Mathlib.Data.Nat.ModEq

/-! Affine upper-arm frames and extraction of affordable forward gates, reverse gates, and ordinary intervals. -/

namespace CollatzConjecture.TriplingMixedFork.Affine
open Function MixedPositiveShadow

theorem fork_upper_eval (c : Frame) (a s : ℕ) :
    eval c (2*a+1,2*s) = scale 2 (eval c (a,s)) := by
  ext <;> simp [eval,scale] <;> ring

/-- The arithmetic progressions on the lower continuation of a lawful fork
agree with the lower mixed state, including the integer division. -/
theorem fork_lower_eval (c : Frame) {a s : ℕ} (aodd : a%2=1) (seven : s%2=0) :
    eval c ((a-1)/2,s/2) = lower (eval c (a,s)) := by
  have h : eval c (a,s) = scale 2 (eval c ((a-1)/2,s/2)) := by
    convert fork_upper_eval c ((a-1)/2) (s/2) using 2
    congr 1 <;> omega
  rw [h]; ext <;> simp [scale,lower]

end CollatzConjecture.TriplingMixedFork.Affine

namespace CollatzConjecture.TriplingMixedFork.Affine.Upper
open Function MixedPositiveShadow

private theorem upper_unit (p b : ℕ) (odd : p%2=1) : p*3^b%2=1 := by
  have powodd : 3^b%2=1 := by
    induction b with
    | zero => decide
    | succ i ih => rw [pow_succ,Nat.mul_mod,ih]
  rw [Nat.mul_mod,odd,powodd]

/-- Every finite binary/ternary subdivision of an upper-arm profile
contains a leaf compatible with its mixed point. -/
theorem selected_leaf (h p : ℕ) (odd : p%2=1) {leaf : ℕ → ℕ → ℕ → Prop}
    (tree : Partition leaf 0 0 0) : ∃ a b t, leaf a b t ∧ Selected h p a b t :=
  selected_descendant h p odd tree ⟨0,h,by simp,by simp⟩

def frame (p a b l z : ℕ) : Frame :=
  ⟨p*(3:ℤ)^b,-(z:ℤ),-(l:ℚ)/(2:ℚ)^a,1/(2*(p:ℚ)*(2:ℚ)^a*(3:ℚ)^b)⟩

theorem frame_odd (p a b l z : ℕ) (hp : p%2=1) : (frame p a b l z).q%2=1 := by
  change ((p:ℤ)*3^b)%2=1; exact_mod_cast upper_unit p b hp

theorem frame_identity {h p a b l z t N : ℕ} (hp : 0<p) (hN : N+1=2*h)
    (ht : t=3^b*l) (hc : h+p*t=2^a*z) (x : Form) :
    ((frame p a b l z).q:ℚ) * ((eval (frame p a b l z) x).ter -
      ((N:ℚ)+1)*(eval (frame p a b l z) x).slope) = (eval (frame p a b l z) x).bin := by
  subst t
  have hc' : (h:ℚ)+p*((3:ℚ)^b*l)=(2:ℚ)^a*z := by exact_mod_cast hc
  have hN' : (N:ℚ)+1=2*h := by exact_mod_cast hN
  have pn : (p:ℚ)≠0 := by positivity
  have same : ((p:ℚ)*3^b)*(-(l:ℚ)/2^a-((N:ℚ)+1)*(1/(2*p*2^a*3^b))) = -(z:ℚ) := by
    field_simp [pn]
    linear_combination -2 * hc' - hN'
  obtain ⟨A,S⟩ := x
  simp [frame,eval]
  linear_combination (S:ℚ)*same

def seed (N p a b t : ℕ) : Form := (N+2*p*t,2*p*(2^a*3^b))

theorem physical_seed {h p a b l z t N : ℕ} (hp : 0<p) (hN : N+1=2*h)
    (ht : t=3^b*l) (hc : h+p*t=2^a*z) :
    eval (frame p a b l z) (seed N p a b t) = ⟨0,(N:ℚ)+1,1⟩ := by
  have identity := frame_identity hp hN ht hc (seed N p a b t)
  subst t
  have pn : (p:ℚ)≠0 := by positivity
  have ter : (eval (frame p a b l z) (seed N p a b (3^b*l))).ter=(N:ℚ)+1 := by
    simp [frame,eval,seed]; field_simp; ring
  have sl : (eval (frame p a b l z) (seed N p a b (3^b*l))).slope=1 := by
    simp [frame,eval,seed]; field_simp
  ext
  · rw [ter,sl] at identity; simpa using identity.symm
  · exact ter
  · exact sl

theorem integral (p a b l z : ℕ) (x : Form) :
    ThreeIntegral ((eval (frame p a b l z) x).ter-1) := TriplingIntervalGermTree.integral a b l z x

theorem modEq {p a b l z A S y r : ℕ} (hs : 3^r ∣ S)
    (hy : (eval (frame p a b l z) (A,S)).ter-1=y) :
    Nat.ModEq (3^r) y A := by
  have ar : (2:ℚ)^a*y + S*l = 2^a*A := by
    simp [frame,eval] at hy
    field_simp at hy
    linarith only [hy]
  have an : 2^a*y+S*l=2^a*A := by exact_mod_cast ar
  have residue : Nat.ModEq (3^r) (S*l) 0 :=
    (dvd_mul_of_dvd_left hs l).modEq_zero_nat
  have eqm : Nat.ModEq (3^r) (2^a*A) (2^a*y) := by
    rw [←an]
    simpa using residue.add_left (2^a*y)
  have cp : Nat.Coprime (3^r) (2^a) :=
    ((by decide : Nat.Coprime 3 2).pow_left r).pow_right a
  exact Nat.ModEq.cancel_left_of_coprime cp eqm.symm


/-- The checker compares both intercepts and slopes. Equality of slopes
preserves the strict intercept inequality even at the virtual index, whose
real value can be negative. The offset handles reverse gates (9c−1). -/
theorem budget {p a b l z t A S fee offset B₀ Bₛ : ℕ} (hp : 0<p)
    (ht : t=3^b*l) (intercept : fee*A+offset<B₀+Bₛ*t) (linear : fee*S≤Bₛ*(2^a*3^b)) :
    let v := eval (frame p a b l z) (A,S)
    2*(p:ℚ)*fee*v.slope≤Bₛ ∧
    (2*(p:ℚ)*fee*v.slope=(Bₛ:ℚ) → (fee:ℚ)*(v.ter-1)+offset<B₀) := by
  dsimp only
  have pn : (p:ℚ)≠0 := by positivity
  have m : (0:ℚ)<2^a*3^b := by positivity
  have same : 2*(p:ℚ)*fee*(eval (frame p a b l z) (A,S)).slope =
      (fee:ℚ)*S/(2^a*3^b) := by
    simp [frame,eval]; field_simp [pn]
  rw [same]
  constructor
  · apply (div_le_iff₀ m).mpr
    exact_mod_cast linear
  · intro equality
    have e := (div_eq_iff (ne_of_gt m)).mp equality
    subst t
    have lim : (fee:ℚ)*A+offset<B₀+Bₛ*((3:ℚ)^b*l) := by exact_mod_cast intercept
    have shifted : (fee:ℚ)*((eval (frame p a b l z) (A,S)).ter-1) =
        fee*A-(Bₛ:ℚ)*((3:ℚ)^b*l) := by
      simp [frame,eval]
      field_simp
      linear_combination -(l:ℚ)*e
    rw [shifted]
    linarith only [lim]

/-- A universally admitted reverse endpoint gives (y+1−9)/81 integral
at the ternary shadow. The statement covers other residue tests as well. -/
theorem divided_integral {p a b l z A S m r : ℕ} (hm : LT.lt 0 m)
    (base : A%m=r) (step : S%m=0) :
    ThreeIntegral (((eval (frame p a b l z) (A,S)).ter-(r+1:ℕ))/(m:ℚ)) := by
  have ha := Nat.mod_add_div A m
  have hs := Nat.mod_add_div S m
  rw [base] at ha
  rw [step,zero_add] at hs
  have ec : (r:ℚ)+m*(A/m:ℕ) = A := by exact_mod_cast ha
  have sc : (m:ℚ)*(S/m:ℕ)=S := by exact_mod_cast hs
  have e : ((eval (frame p a b l z) (A,S)).ter-(r+1:ℕ))/(m:ℚ) =
      (eval (frame p a b l z) (A/m,S/m)).ter-1 := by
    apply (div_eq_iff (by positivity : (m:ℚ)≠0)).mpr
    simp [eval]
    linear_combination -ec - (frame p a b l z).ternaryParameter * sc
  rw [e]; exact integral _ _ _ _ _ _

/-- At binary center y₂=−1 the base c of a reverse gate y=9c−1 is
zero in the binary coordinate. Its affine form cannot uniformly avoid
the charged class 0 mod 128, irrespective of how early the cover splits. -/
theorem reverse_hits_charge {p a b l z C K : ℕ} (odd : p%2=1) (pos : 0<C)
    (center : (eval (frame p a b l z) (9*C-1,9*K)).bin=0) :
    K.gcd 128 ∣ C := by
  have e : (9*C-1:ℕ)+1=9*C := by omega
  have ei : ((9*C-1:ℕ):ℤ)+1=9*(C:ℤ) := by exact_mod_cast e
  have eq : ((p:ℤ)*3^b)*(C:ℤ)=K*z := by
    simp only [frame,eval,Nat.cast_mul,Nat.cast_ofNat] at center
    rw [ei] at center
    linarith only [center]
  have en : p*3^b*C=K*z := by exact_mod_cast eq
  have cp : Nat.Coprime 128 (p*3^b) := by
    change Nat.Coprime (2^7) (p*3^b)
    apply Nat.Coprime.pow_left
    exact Nat.prime_two.coprime_iff_not_dvd.mpr (by
      have := upper_unit p b odd
      omega)
  apply (cp.coprime_dvd_left (Nat.gcd_dvd_right K 128)).dvd_of_dvd_mul_left
  rw [en]
  exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left K 128) z

end CollatzConjecture.TriplingMixedFork.Affine.Upper

namespace CollatzConjecture.ProfileBudget
open TriplingMixedFork Affine

def wallet (P : MixedFreeProfiles.Profile) (L a b t : ℕ) : Form :=
  (P.parent+L*t,L*(2^a*3^b))

inductive Opportunity (W : Form) : Form → Prop
  | interval {A S : ℕ} : 38*A<W.1 → 38*S≤W.2 → Opportunity W (A,S)
  | forward {A S : ℕ} : A%9=1 → S%9=0 → A<W.1 → S≤W.2 → Opportunity W (A,S)
  | reverse {A S : ℕ} : A%81=8 → S%81=0 → (A+1)/9<W.1 → S/9≤W.2 →
      ((S/9).gcd 128 ∣ (A+1)/9 → 152*((A+1)/9)<W.1 ∧ 152*(S/9)≤W.2) →
      Opportunity W (A,S)
end CollatzConjecture.ProfileBudget

namespace CollatzConjecture.ProfileBudget

open TriplingMixedFork Affine MixedAlignment MixedFreeProfiles

private structure Price (P : Profile) (y : TriplingMixedFork.State) (f w offset : ℕ) : Prop where
  slope : (f:ℚ)*P.denominator*y.slope≤(w:ℚ)*P.numerator
  atEqual : (f:ℚ)*P.denominator*y.slope=(w:ℚ)*P.numerator →
    (f:ℚ)*(y.ter-1)+offset<(w:ℚ)*P.parent

private theorem price {P : Profile} {p a b t l z L A S f w offset : ℕ}
    (pp : 0<p) (den : 0<P.denominator) (scale : 2*p*P.numerator=L*P.denominator)
    (ht : t=3^b*l) (first : f*A+offset<w*(wallet P L a b t).1)
    (step : f*S≤w*(wallet P L a b t).2) :
    Price P (eval (Upper.frame p a b l z) (A,S)) f w offset := by
  let y := eval (Upper.frame p a b l z) (A,S)
  have st : f*S≤(w*L)*(2^a*3^b) := by simpa [wallet,Nat.mul_assoc] using step
  have int : f*A+offset<w*P.parent+(w*L)*t := by simpa [wallet,Nat.mul_add,Nat.mul_assoc] using first
  obtain ⟨bound,tie⟩ := Upper.budget (z:=z) pp ht int st
  change 2*(p:ℚ)*f*y.slope≤(w*L:ℕ) at bound
  change 2*(p:ℚ)*f*y.slope=(w*L:ℕ) → (f:ℚ)*(y.ter-1)+offset<(w*P.parent:ℕ) at tie
  push_cast at bound tie
  have sc : 2*(p:ℚ)*P.numerator=(L:ℚ)*P.denominator := by exact_mod_cast scale
  have pn : 0<2*(p:ℚ) := by positivity
  have dp : 0<(P.denominator:ℚ) := by exact_mod_cast den
  have eq₁ : 2*(p:ℚ)*((f:ℚ)*P.denominator*y.slope) = P.denominator*(2*p*f*y.slope) := by ring
  have eq₂ : 2*(p:ℚ)*((w:ℚ)*P.numerator) = P.denominator*(w*L) := by linear_combination (w:ℚ)*sc
  constructor
  · apply (mul_le_mul_iff_right₀ pn).mp
    rw [eq₁,eq₂]
    exact mul_le_mul_of_nonneg_left bound dp.le
  · intro equality
    apply tie
    apply (mul_right_inj' (ne_of_gt dp)).mp
    rw [←eq₁,←eq₂,equality]

private theorem raw_interval {P : Profile} {y : TriplingMixedFork.State} (np : 0<P.numerator)
    (pr : Price P y 38 1 0) {m : ℕ} (ht : y.ter=(m:ℚ)+1) : RawPay P m y.slope := by
  have bound : 38*(P.denominator:ℚ)*y.slope≤P.numerator := by simpa using pr.slope
  have pos : 0<(P.numerator:ℚ) := by exact_mod_cast np
  have tie (eq : 38*(P.denominator:ℚ)*y.slope=P.numerator) : 38*m<P.parent := by
    have hh := pr.atEqual (by simpa using eq)
    exact_mod_cast (show (38:ℚ)*m<P.parent by simpa [ht] using hh)
  unfold RawPay
  by_cases rev : m%81=8
  · have strict : 38*(P.denominator:ℚ)*y.slope<P.numerator*342 := by linarith only [bound,pos]
    simpa [rate,cap,rev] using
      (show 38*(P.denominator:ℚ)*y.slope≤P.numerator*342 ∧
        (38*(P.denominator:ℚ)*y.slope<P.numerator*342 ∨ constantOK P m=true) from
        ⟨strict.le,Or.inl strict⟩)
  by_cases fwd : m%9=1
  · have strict : 38*(P.denominator:ℚ)*y.slope<P.numerator*38 := by linarith only [bound,pos]
    simpa [rate,cap,rev,fwd] using
      (show 38*(P.denominator:ℚ)*y.slope≤P.numerator*38 ∧
        (38*(P.denominator:ℚ)*y.slope<P.numerator*38 ∨ constantOK P m=true) from
        ⟨strict.le,Or.inl strict⟩)
  simpa [rate,cap,constantOK,rev,fwd] using
    (show 38*(P.denominator:ℚ)*y.slope≤P.numerator ∧
      (38*(P.denominator:ℚ)*y.slope<P.numerator ∨ 38*m<P.parent) from
      ⟨bound,(lt_or_eq_of_le bound).imp_right tie⟩)

private theorem raw_forward {P : Profile} {y : TriplingMixedFork.State}
    (pr : Price P y 1 1 0) {m : ℕ} (ht : y.ter=(m:ℚ)+1) (res : m%9=1) :
    RawPay P m y.slope := by
  have bound : (P.denominator:ℚ)*y.slope≤P.numerator := by simpa using pr.slope
  have nrev : m%81≠8 := by omega
  have both : (P.denominator:ℚ)*y.slope<P.numerator ∨ m<P.parent := by
    rcases lt_or_eq_of_le bound with less|same
    · exact Or.inl less
    · right
      have hh := pr.atEqual (by simpa using same)
      exact_mod_cast (show (m:ℚ)<P.parent by simpa [ht] using hh)
  simp [RawPay,rate,cap,constantOK,nrev,res]
  constructor
  · linarith only [bound]
  · exact both.imp_left (fun h => by linarith only [h])

private theorem raw_reverse {P : Profile} {y : TriplingMixedFork.State}
    (pr : Price P y 1 9 1) {m : ℕ} (ht : y.ter=(m:ℚ)+1) (res : m%81=8) :
    RawPay P m y.slope := by
  have bound : (P.denominator:ℚ)*y.slope≤9*P.numerator := by simpa using pr.slope
  have both : (P.denominator:ℚ)*y.slope<9*P.numerator ∨ m+1<9*P.parent := by
    rcases lt_or_eq_of_le bound with less|same
    · exact Or.inl less
    · right
      have hh := pr.atEqual (by simpa using same)
      exact_mod_cast (show (m:ℚ)+1<9*P.parent by simpa [ht] using hh)
  simp [RawPay,rate,cap,constantOK,res]
  constructor
  · linarith only [bound]
  · exact both.imp_left (fun h => by linarith only [h])

theorem offered {P : Profile} {p a b t l z L : ℕ}
    (pp : 0<p) (odd : p%2=1) (den : 0<P.denominator) (num : 0<P.numerator)
    (scale : 2*p*P.numerator=L*P.denominator) (ht : t=3^b*l)
    {x : Form} (opp : Opportunity (wallet P L a b t) x) :
    OfferedRank P (eval (Upper.frame p a b l z) x) := by
  have pos : 0<(P.numerator:ℚ) := by exact_mod_cast num
  cases opp with
  | @interval A S intercept coefficient =>
    have pr := price (w:=1) (f:=38) (offset:=0) (z:=z) pp den scale ht
      (by simpa using intercept) (by simpa using coefficient)
    let y := eval (Upper.frame p a b l z) (A,S)
    have bound : 38*((P.denominator:ℚ)*y.slope)≤P.numerator := by simpa [y,mul_assoc] using pr.slope
    refine ⟨⟨Upper.integral _ _ _ _ _ _,?_,fun m e =>raw_interval num pr e⟩,Or.inl ?_⟩
    all_goals change _*y.slope≤_; linarith only [pos,bound]
  | @forward A S base step intercept coefficient =>
    have pr := price (w:=1) (f:=1) (offset:=0) (z:=z) pp den scale ht
      (by simpa using intercept) (by simpa using coefficient)
    have bound : (P.denominator:ℚ)*(eval (Upper.frame p a b l z) (A,S)).slope≤P.numerator := by
      simpa using pr.slope
    refine ⟨⟨Upper.integral _ _ _ _ _ _,by linarith only [bound,pos],?_⟩,Or.inl bound⟩
    intro m eq
    apply raw_forward pr eq
    have congr := Upper.modEq (p:=p) (z:=z) (l:=l) (a:=a) (b:=b) (A:=A) (S:=S) (r:=2)
      (Nat.dvd_of_mod_eq_zero step) (by rw [eq]; ring)
    exact Eq.trans congr base
  | @reverse A S base step intercept coefficient charge =>
    let C := (A+1)/9
    let K := S/9
    have as : A+1=9*C := by dsimp [C]; omega
    have ss : S=9*K := by dsimp [K]; omega
    have w₁ : A+1<9*(wallet P L a b t).1 := by rw [as]; exact Nat.mul_lt_mul_of_pos_left intercept (by decide)
    have w₂ : S≤9*(wallet P L a b t).2 := by rw [ss]; exact Nat.mul_le_mul_left 9 coefficient
    have pr := price (w:=9) (f:=1) (offset:=1) (z:=z) pp den scale ht
      (by simpa using w₁) (by simpa using w₂)
    refine ⟨⟨Upper.integral _ _ _ _ _ _,by simpa using pr.slope,?_⟩,Or.inr ⟨?_,?_⟩⟩
    · intro m eq
      apply raw_reverse pr eq
      have congr := Upper.modEq (p:=p) (z:=z) (l:=l) (a:=a) (b:=b) (A:=A) (S:=S) (r:=4)
        (Nat.dvd_of_mod_eq_zero step) (by rw [eq]; ring)
      exact Eq.trans congr base
    · exact Upper.divided_integral (by decide : 0<81) base step
    · intro zero
      have cp : 0<C := by omega
      have as' : 9*C-1=A := by omega
      have charged : K.gcd 128∣C := Upper.reverse_hits_charge (a:=a) (b:=b) (l:=l) (z:=z) odd cp
        (by rwa [as',←ss])
      obtain ⟨cost,slopeCost⟩ := charge charged
      have w₁' : 152*A+152<9*(wallet P L a b t).1 := by
        have less := Nat.mul_lt_mul_of_pos_left cost (by decide : 0<9)
        change 9*(152*C)<_ at less
        omega
      have w₂' : 152*S≤9*(wallet P L a b t).2 := by
        have less := Nat.mul_le_mul_left 9 slopeCost
        change 9*(152*K)≤_ at less
        omega
      have hot := price (w:=9) (f:=152) (offset:=152) (z:=z) pp den scale ht w₁' w₂'
      exact hot.slope

end CollatzConjecture.ProfileBudget
