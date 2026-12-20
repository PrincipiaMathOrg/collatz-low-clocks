import Collatz.Community.Ledger.TriplingChargedClassRank

/-! # Positive convergent germs after a paid rational-affine prefix

The ordinary positive cycle used here is the one in Sven Ullrich's
`TriplingConvergentDyadicGerms`. The coordinate identity records the power of
two lost along an arbitrary rational-affine path. Each fork arm has its own
loss and slope, while the input, comparison parent, budget and height
coordinate are shared. -/

namespace CollatzConjecture.TriplingRationalConvergentFork
open Function TriplingAffineRoute TriplingChargedClassRank TriplingTowerForkRoute
open private follow iter_label from Collatz.Community.Ledger.TriplingTowerForkRoute
open private g_label from Collatz.Community.Ledger.TriplingChargedClassRank

/-- Data of one positive convergent endpoint in a common dyadic coordinate. -/
structure Arm where
  seed : ℕ
  steps : ℕ
  laps : ℕ
  loss : ℕ
  unit : ℕ
  multiplier : ℕ
  num : ℕ
  den : ℕ

def Arm.height (b : Arm) : ℕ := b.loss+(b.steps+2*b.laps)

/-- The linear bound is relative to the original input. The unit in the
coordinate identity may contain any odd denominator accumulated by the path. -/
structure Arm.Fits (b : Arm) (n y Z : ℕ) : Prop where
  hit : shortcutStep^[b.steps] b.seed=1
  above : b.seed≤y
  oddUnit : Nat.Coprime 2 b.unit
  coordinate : 2^b.loss*(b.unit*(y-b.seed))=b.multiplier*Z
  cap : b.den*(y-b.seed)≤b.num*(n-1)
  contracts : b.num*shortcutSlope b.steps b.seed*3^b.laps < b.den*2^b.steps*4^b.laps

private theorem positive_cycle (l z : ℕ) : shortcutStep^[2*l] (1+4^l*z)=1+3^l*z := by
  induction l generalizing z with
  | zero => simp
  | succ l ih =>
    have two (t : ℕ) : shortcutStep^[2] (1+4*t)=1+3*t := by
      calc
        _ = shortcutStep^[2] 1+shortcutSlope 2 1*t := shortcutIterate_add_pow 2 1 t
        _ = _ := by rw [show shortcutStep^[2] 1=1 by decide, show shortcutSlope 2 1=3 by decide]
    rw [Nat.mul_succ,iterate_add_apply,pow_succ,show 4^l*4*z=4*(4^l*z) by ring,two,
      show 3*(4^l*z)=4^l*(3*z) by ring,ih,pow_succ]
    ring

/-- A computable logarithmic choice of extra positive laps. For concrete
branches any smaller number satisfying the slope test suffices. -/
def sufficientLaps (t : ℕ) : ℕ := 3*(Nat.log2 t+1)

theorem sufficientLaps_spec (N s D m : ℕ) (hD : 0<D) :
    N*s*3^(sufficientLaps (N*s)) < D*2^m*4^(sufficientLaps (N*s)) := by
  let h := Nat.log2 (N*s)+1
  change N*s*3^(3*h)<D*2^m*4^(3*h)
  have bits : N*s<2^h := by
    by_cases hzero : N*s=0
    · rw [hzero]; positivity
    · exact (Nat.log2_lt hzero).mp (Nat.lt_succ_self _)
  calc
    _ < 2^h*3^(3*h) := Nat.mul_lt_mul_of_pos_right bits (by positivity)
    _ = (2*3^3)^h := by rw [mul_pow,pow_mul]
    _ ≤ (4^3)^h := Nat.pow_le_pow_left (by decide : 2*3^3≤4^3) h
    _ = 4^(3*h) := (pow_mul ..).symm
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)


/-- Both the comparison and its divisibility follow from the modular
coordinate once the modulus is larger than the subtracted constant. -/
theorem coordinate_of_mod {T b H : ℕ} (small : b<2^H) (cong : T%2^H=b%2^H) :
    b≤T ∧ 2^H∣T-b := by
  rw [Nat.mod_eq_of_lt small] at cong
  have h := Nat.mod_add_div T (2^H)
  rw [cong] at h
  exact ⟨by omega,⟨T/2^H,by omega⟩⟩

/-- A uniform choice of all slope data from the rational coordinate
D*(y-c)=M*(a*n+p-b), with D=2^loss*u and u odd. -/
def automatic (c m loss u M a p : ℕ) : Arm :=
  let N := M*(2*a+p)
  ⟨c,m,sufficientLaps (N*shortcutSlope m c),loss,u,M,N,2^loss*u⟩

theorem automatic_fits {c m loss u M a p b n y : ℕ} (hn : 1<n)
    (hu : Nat.Coprime 2 u) (hit : shortcutStep^[m] c=1) (sign : b≤a*n+p)
    (eqn : (2^loss*u)*y+M*b=(2^loss*u)*c+M*(a*n+p)) :
    (automatic c m loss u M a p).Fits n y (a*n+p-b) := by
  let D := 2^loss*u
  have pu : 0<u := by
    by_contra! h
    have he : u=0 := by omega
    rw [he] at hu
    norm_num at hu
  have pd : 0<D := by dsimp [D]; positivity
  have sum : M*(a*n+p)=M*(a*n+p-b)+M*b := by
    rw [←Nat.mul_add,Nat.sub_add_cancel sign]
  change D*y+M*b=D*c+M*(a*n+p) at eqn
  rw [sum] at eqn
  have delta : D*y=D*c+M*(a*n+p-b) := by omega
  have larger : c≤y := by
    by_contra! h
    have := Nat.mul_lt_mul_of_pos_left h pd
    omega
  have coord : D*(y-c)=M*(a*n+p-b) := by
    rw [Nat.mul_sub,delta,Nat.add_sub_cancel_left]
  have bound : a*n+p-b≤(2*a+p)*(n-1) := calc
    _ ≤ a*n+p := Nat.sub_le .. 
    _ ≤ a*(2*(n-1))+p*(n-1) := Nat.add_le_add (Nat.mul_le_mul_left _ (by omega))
      (by simpa using Nat.mul_le_mul_left p (show 1≤n-1 by omega))
    _ = _ := by ring
  refine ⟨hit,larger,hu,?_,?_,sufficientLaps_spec _ _ _ _ pd⟩
  · change 2^loss*(u*(y-c))=M*(a*n+p-b)
    simpa [D,Nat.mul_assoc] using coord
  · change D*(y-c)≤(M*(2*a+p))*(n-1)
    rw [coord,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ bound

#print axioms coordinate_of_mod
#print axioms automatic_fits

/-- An explicit original-input modulus which also handles a positive
rational centre, including every input where the coordinate vanishes. -/
def commonHeight (b : ℕ) (L R : Arm) := max (Nat.log2 b+1) (max L.height R.height)

theorem commonHeight_spec {T b : ℕ} {L R : Arm}
    (cong : T%2^(commonHeight b L R)=b%2^(commonHeight b L R)) :
    b≤T ∧ 2^(max L.height R.height)∣T-b := by
  have bits : b<2^(commonHeight b L R) := by
    by_cases hb : b=0
    · rw [hb]; positivity
    · exact (Nat.log2_lt hb).mp ((Nat.lt_succ_self _).trans_le (le_max_left ..))
  obtain ⟨sg,high⟩ := coordinate_of_mod bits cong
  exact ⟨sg,(pow_dvd_pow 2 (le_max_right ..)).trans high⟩

#print axioms commonHeight_spec

/-- The endpoint follows ordinary steps to a positive integer below the
original input, including when the coordinate vanishes. -/
theorem Arm.descends {b : Arm} {n y Z : ℕ} (fit : b.Fits n y Z) (hn : 1<n)
    (height : 2^b.height ∣ Z) :
    ∃ e : ℕ, 0<e ∧ e<n ∧ shortcutStep^[2*b.laps+b.steps] y=e := by
  let m := b.steps
  let l := b.laps
  let s := shortcutSlope b.steps b.seed
  let h := m+2*l
  obtain ⟨v,hv⟩ := height
  have units : b.unit*(y-b.seed) = 2^h*(b.multiplier*v) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<2^b.loss by positivity)
    rw [fit.coordinate,hv]
    change b.multiplier*(2^(b.loss+h)*v)=_
    rw [pow_add]
    ring
  have dyadic : 2^h ∣ y-b.seed :=
    (fit.oddUnit.pow_left h).dvd_of_dvd_mul_left ⟨_,units⟩
  obtain ⟨t,ht⟩ := dyadic
  have scale : 2^h=2^m*4^l := by change 2^(m+2*l)=_; rw [pow_add,pow_mul]; rfl
  rw [scale] at ht
  have hy : y=b.seed+2^m*(4^l*t) := by
    rw [←Nat.mul_assoc,←ht]
    exact (Nat.add_sub_of_le fit.above).symm
  have traj : shortcutStep^[2*l+m] y=1+3^l*(s*t) := by
    rw [hy,iterate_add_apply,shortcutIterate_add_pow,fit.hit]
    change shortcutStep^[2*l] (1+s*(4^l*t))=_
    rw [show s*(4^l*t)=4^l*(s*t) by ring,positive_cycle]
  refine ⟨1+3^l*(s*t),by omega,?_,traj⟩
  by_cases hz : t=0
  · simpa [hz] using hn
  · have strict := Nat.mul_lt_mul_of_pos_right fit.contracts (Nat.pos_of_ne_zero hz)
    have bounded : b.num*(3^l*(s*t)) < b.num*(n-1) := calc
      _ = (b.num*s*3^l)*t := by ring
      _ < (b.den*2^m*4^l)*t := strict
      _ = b.den*((2^m*4^l)*t) := by ring
      _ ≤ _ := ht ▸ fit.cap
    have lower := Nat.lt_of_mul_lt_mul_left bounded
    omega

/-- All three finite segments use one original 38-times-input budget. -/
abbrev PaidPath (bl : List (ℕ × ℕ)) (a s : ℕ) (x : Form) (w : List ℕ) (y : Form) : Prop :=
  follow (pay bl (38*a) (38*s)) x w=some y

/-- Take a legal prefix to a fork and legal continuations to two convergent
germs in the same height coordinate. The maximum of their loss-adjusted
heights suffices, at the same original rank and parent on both arms. -/
theorem paid_fork {P : ℕ → Prop} (hp : ∀ x,P x ↔ P (shortcutStep x))
    {bl : List (ℕ × ℕ)} {V : ℕ → ℕ} (price : Prices bl V)
    {a s k B Z : ℕ} (hn : 1<a+s*k) (budget : 38*(a+s*k)≤V B)
    (below : TriplingAgreementBelowWith V P B)
    {f u v e g : Form} {wp wu wv : List ℕ} {L R : Arm}
    (pre : PaidPath bl a s (a,s) wp f)
    (left : PaidPath bl a s u wu e) (right : PaidPath bl a s v wv g)
    (odd : value f k%2=1) (hl : value u k=(value f k-1)/2) (hr : value v k=2*value f k+1)
    (lf : L.Fits (a+s*k) (value e k) Z) (rf : R.Fits (a+s*k) (value g k) Z)
    (height : 2^(max L.height R.height)∣Z) :
    ∃ z, 0<z ∧ z<a+s*k ∧ (P (a+s*k) ↔ P z) := by
  have wallet : 38*a+38*s*k≤V B := by simpa only [Nat.mul_add,Nat.mul_assoc] using budget
  have initial : P (a+s*k) ↔ P (value f k) := g_label hp price wallet below pre
  rcases tower_fork hp odd with jump|jump
  · obtain ⟨z,pz,sz,route⟩ := L.descends lf hn ((pow_dvd_pow 2 (le_max_left ..)).trans height)
    have suffix := g_label hp price wallet below left
    rw [hl] at suffix
    exact ⟨z,pz,sz,initial.trans (jump.trans (suffix.trans (iter_label hp route)))⟩
  · obtain ⟨z,pz,sz,route⟩ := R.descends rf hn ((pow_dvd_pow 2 (le_max_right ..)).trans height)
    have suffix := g_label hp price wallet below right
    rw [hr] at suffix
    exact ⟨z,pz,sz,initial.trans (jump.trans (suffix.trans (iter_label hp route)))⟩

#print axioms sufficientLaps_spec
#print axioms Arm.descends
#print axioms paid_fork

/-- Finite convergence and affine coefficients supplied by one branch. -/
structure PrefixData where
  seed : ℕ
  steps : ℕ
  loss : ℕ
  unit : ℕ
  multiplier : ℕ

def PrefixData.arm (x : PrefixData) (a p : ℕ) : Arm :=
  automatic x.seed x.steps x.loss x.unit x.multiplier a p

structure PrefixData.Realizes (x : PrefixData) (a p b n y : ℕ) : Prop where
  oddUnit : Nat.Coprime 2 x.unit
  hit : shortcutStep^[x.steps] x.seed=1
  affine : (2^x.loss*x.unit)*y+x.multiplier*b=
    (2^x.loss*x.unit)*x.seed+x.multiplier*(a*n+p)

/-- A fully effective common height for arbitrary signed rational-affine
preimages of positive convergent seeds. No slope or large-cofactor
hypothesis is required beyond the actual affine prefix identities. -/
theorem effective_paid_fork {P : ℕ → Prop} (hp : ∀ x,P x ↔ P (shortcutStep x))
    {bl : List (ℕ × ℕ)} {V : ℕ → ℕ} (price : Prices bl V)
    {a s k B A p b : ℕ} (hn : 1<a+s*k) (budget : 38*(a+s*k)≤V B)
    (below : TriplingAgreementBelowWith V P B)
    {f u v e g : Form} {wp wu wv : List ℕ} {L R : PrefixData}
    (pre : PaidPath bl a s (a,s) wp f)
    (left : PaidPath bl a s u wu e) (right : PaidPath bl a s v wv g)
    (odd : value f k%2=1) (hl : value u k=(value f k-1)/2) (hr : value v k=2*value f k+1)
    (lf : L.Realizes A p b (a+s*k) (value e k)) (rf : R.Realizes A p b (a+s*k) (value g k))
    (height : (A*(a+s*k)+p)%2^(commonHeight b (L.arm A p) (R.arm A p))=
      b%2^(commonHeight b (L.arm A p) (R.arm A p))) :
    ∃ z, 0<z ∧ z<a+s*k ∧ (P (a+s*k) ↔ P z) := by
  obtain ⟨sign,high⟩ := commonHeight_spec height
  exact paid_fork hp price hn budget below pre left right odd hl hr
    (L:=L.arm A p) (R:=R.arm A p)
    (automatic_fits hn lf.oddUnit lf.hit sign lf.affine)
    (automatic_fits hn rf.oddUnit rf.hit sign rf.affine) high

#print axioms effective_paid_fork
end CollatzConjecture.TriplingRationalConvergentFork
