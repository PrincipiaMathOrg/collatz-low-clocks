import Collatz.Community.Ledger.DeepTowerSignedWallet

/-!
# A dyadic obstruction at price B on the physical row 303

On each dyadic chart containing the 2-adic point k = −52/81, a finite word of
ordinary shortcut identifications and two-way binary comparisons of index at
most B = 91+144k cannot take the physical upper arm to the interval
8(n+1) ≤ 9B or to an earlier physical Three bottom callback. The word must
be uniform on the chart. A factor of 3 in the chart modulus changes this
hypothesis.

At the signed point the upper argument 9B−1 is −14 and reaches −5.
The numerator of any signed value is integral in units of 1/81. The proof
extends the integer −5 component of `DeepTowerSignedWallet` to those four
possible powers of 3 in the denominator.
-/

namespace CollatzConjecture.ThreeRow303DyadicWall

open DeepTowerSignedWallet (Aff Ordinary Forward val upper lower)
open private InComponent InComponent.before InComponent.phase5 step Good potential
  envelope square_le component_after phase_exponent component_excludes foreign
  flight9 flight_exponent free_fork halve_scale third_scale cofinal_affine
  from Collatz.Community.Ledger.DeepTowerSignedWallet

set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

private abbrev S := Int × Int

private def next (s : S) : S :=
  if s.1%2=0 then (s.1/2,s.2-2) else ((3*s.1-81)/2,s.2+1)

private def embed (s : Nat × Int) : S := (81*(s.1:Int),s.2)

private theorem commutes (s : Nat × Int) : next (embed s) = embed (step s) := by
  rcases s with ⟨n,e⟩
  by_cases even : n%2=0
  · have ev : (81*(n:Int))%2=0 := by omega
    simp [next,embed,step,even,ev]
    omega
  · have ev : (81*(n:Int))%2≠0 := by omega
    simp [next,embed,step,even,ev]
    omega

private inductive Center : S → Prop
  | core (s : Nat × Int) : InComponent s → Center (embed s)
  | before (s : S) : Center (next s) → Center s

private theorem after {s} (h : Center s) : Center (next s) := by
  cases h with
  | core s hs => rw [commutes]; exact .core _ (component_after hs)
  | before _ hs => exact hs

private theorem integral_part {s} (h : Center s) :
    ∀ z : Nat × Int, s=embed z → InComponent z := by
  induction h with
  | core v hv =>
    intro z eqn
    rcases v with ⟨v,e⟩; rcases z with ⟨z,f⟩
    simp only [embed,Prod.mk.injEq] at eqn
    obtain rfl : v=z := by omega
    obtain rfl : e=f := eqn.2
    exact hv
  | before s _ ih =>
    intro z eqn
    subst s
    exact InComponent.before (ih _ (commutes z))

private theorem positive {s} (h : Center s) : 81≤ s.1 := by
  induction h with
  | core s hs =>
    obtain ⟨bound,_⟩ := envelope hs
    change 81≤81*(s.1:Int)
    omega
  | before s _ ih =>
    rcases s with ⟨p,e⟩
    by_cases par : p%2=0 <;> simp [next,par] at ih <;> omega

private def grade (p : Int) : Nat :=
  if p%81=0 then 0 else if p%27=0 then 1 else if p%9=0 then 2 else if p%3=0 then 3 else 4

private theorem grade_le (p : Int) : grade p ≤ 4 := by unfold grade; split_ifs <;> decide

private theorem grade_double (p : Int) : grade (2*p)=grade p := by
  unfold grade; split_ifs <;> omega

private theorem grade_odd {p q : Int} (eqn : 3*p=2*q+81) (fractional : p%81≠0) :
    grade p=grade q+1 := by unfold grade; split_ifs <;> omega

private def Bound (s : S) : Prop :=
  ∃ k : Nat, s.2+(grade s.1:Int)=k ∧ s.1*s.1≤164025*(2^k:Nat)

private theorem integral_bound {z} (hz : InComponent z) : Bound (embed z) := by
  obtain ⟨_,k,he,hk⟩ := envelope hz
  obtain ⟨n,e⟩ := z
  have hs := (square_le n).trans hk
  have gb : grade (81*(n:Int))=0 := by simp [grade]
  refine ⟨k,?_,?_⟩
  · simpa [embed,gb] using he
  · change (81*(n:Int))*(81*(n:Int))≤164025*((2^k:Nat):Int)
    exact_mod_cast (show (81*n)*(81*n)≤164025*2^k by nlinarith)

private theorem bounds {s} (h : Center s) : Bound s := by
  induction h with
  | core s hs => exact integral_bound hs
  | before s hs ih =>
    rcases s with ⟨p,e⟩
    have hp := positive (Center.before (p,e) hs)
    change 81≤p at hp
    by_cases integral : p%81=0
    · have eqn : (p,e)=embed ((p/81).toNat,e) := by
        apply Prod.ext
        · change p=81*((p/81).toNat:Int); omega
        · rfl
      exact eqn ▸ integral_bound (integral_part (Center.before (p,e) hs) _ eqn)
    by_cases par : p%2=0
    · simp only [next,par,ite_true,Bound] at ih
      obtain ⟨k,eqn,bound⟩ := ih
      have rep : p=2*(p/2) := by omega
      have g : grade p=grade (p/2) := by conv_lhs => rw [rep,grade_double]
      refine ⟨k+2,?_,?_⟩
      · change e+(grade p:Int)=(k+2:Nat); rw [g]; omega
      · change p*p≤164025*((2^(k+2):Nat):Int)
        have factor : ((2^(k+2):Nat):Int)=((2^k:Nat):Int)*4 := by
          exact_mod_cast (show (2:Nat)^(k+2)=2^k*4 by rw [Nat.pow_add])
        rw [factor]
        calc
          _ = 4*((p/2)*(p/2)) := (congrArg (fun z:Int => z*z) rep).trans (by ring)
          _ ≤ 4*(164025*((2^k:Nat):Int)) := mul_le_mul_of_nonneg_left bound (by decide)
          _ = _ := by ring
    · let q := (3*p-81)/2
      have eqn : 3*p=2*q+81 := by dsimp [q]; omega
      have g := grade_odd eqn integral
      change Bound (next (p,e)) at ih
      simp only [next,par,ite_false,Bound] at ih
      obtain ⟨k,he,hq⟩ := ih
      change (e+1)+(grade q:Int)=k at he
      change q*q≤_ at hq
      refine ⟨k,?_,?_⟩
      · change e+(grade p:Int)=k; rw [g]; omega
      · change p*p≤_; exact (mul_self_le_mul_self (by omega) (by omega : p≤q)).trans hq

private def scan : Nat → S → Bool
  | 0,_ => true
  | n+1,s => decide (s.1≠81 ∧ s.1≠1377 ∧ (s.1=405 → s.2=0) ∧ 0≤ s.2+(grade s.1:Int)) &&
      scan n (next s)

private theorem scan_true {s} (h : Center s) (n : Nat) : scan n s=true := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [scan,Bool.and_eq_true_iff,decide_eq_true_eq]
    refine ⟨⟨?_,?_,?_,?_⟩,ih (after h)⟩
    · intro v
      have a := integral_part h (1,s.2) (by ext <;> simp [embed,v])
      exact component_excludes a (Or.inl rfl)
    · intro v
      have a := integral_part h (17,s.2) (by ext <;> simp [embed,v])
      exact component_excludes a (Or.inr (Or.inl rfl))
    · intro v
      have a := integral_part h (5,s.2) (by ext <;> simp [embed,v])
      exact (phase_exponent a).1 rfl
    · obtain ⟨k,eqn,_⟩ := bounds h; omega

/-- A dyadic progression k = 2^D t + r containing the 2-adic point −52/81.
The identity records the signed value of its local parameter as −q/81. -/
structure Chart where
  D : Nat
  r : Nat
  q : Nat
  address : 81*r+52=2^D*q

/-- The physical parent as an affine function of the local parameter. -/
def parent (C : Chart) : Aff := ⟨144*2^C.D,-(91+144*(C.r:Int))⟩

/-- The ordinary upper argument 9B−1 corresponding to shifted start 9B. -/
def nine (c : Aff) : Aff := ⟨9*c.m,9*c.p+1⟩

/-- The index of each binary letter must fit on the positive tail of the chart. -/
def Fits (C : Chart) (u : Aff) : Prop :=
  ∃ N : Nat, ∀ t : Nat, N≤t → val u t≤val (parent C) t

/-- Finite uniform identifications on one chart. Both orientations of an
ordinary or affordable binary comparison are available. -/
inductive Word (C : Chart) : Aff → Aff → Prop
  | nil (x) : Word C x x
  | ordinary {x y z} : Word C x y → Ordinary y z → Word C x z
  | reverse {x y z} : Word C x z → Ordinary y z → Word C x y
  | down {x} (u : Aff) : Word C x (upper u) → Fits C u → Word C x (lower u)
  | up {x} (u : Aff) : Word C x (lower u) → Fits C u → Word C x (upper u)

private def shadow (C : Chart) (x : Aff) : Int := (C.q:Int)*x.m+81*x.p

private def weight (C : Chart) (a b : Nat) : Int := 2*(a:Int)+3*b-2*C.D-17

private def Projects (C : Chart) (x : Aff) : Prop :=
  ∃ a b : Nat, x.m=2^a*3^b ∧ Center (shadow C x,weight C a b)

private theorem parent_shadow (C : Chart) : shadow C (parent C)=117 := by
  have adr : 81*(C.r:Int)+52=(2^C.D:Nat)*(C.q:Int) := by exact_mod_cast C.address
  simp only [shadow,parent,Nat.cast_mul,Nat.cast_ofNat]
  nlinarith

private theorem binary_shadows (C : Chart) (u : Aff) :
    shadow C (lower u)=4*shadow C u+81 ∧ shadow C (upper u)=8*shadow C u+81 := by
  simp only [shadow,lower,upper,Nat.cast_mul,Nat.cast_ofNat]
  constructor <;> ring

private theorem nine_shadow (C : Chart) (c : Aff) : shadow C (nine c)=9*shadow C c+81 := by
  simp only [shadow,nine,Nat.cast_mul,Nat.cast_ofNat]
  ring

private theorem dom {x y : Aff} (h : ∃ N:Nat, ∀ t:Nat, N≤t → val x t≤val y t) : x.m≤y.m := by
  obtain ⟨N,h⟩ := h
  have f := cofinal_affine x.m (-x.p) y.m (-y.p) ⟨N,fun t ht => by simpa [val,sub_eq_add_neg] using h t ht⟩
  omega

private theorem next_even (p e : Int) : next (2*p,e)=(p,e-2) := by simp [next]
private theorem next_odd (p e : Int) : next (2*p+81,e)=(3*p+81,e+1) := by
  simp [next]
  omega

private theorem ordinary_projects {C x y} (h : Ordinary x y) : Projects C x ↔ Projects C y := by
  cases h with
  | even m q =>
    have sc : shadow C ⟨2*m,2*q⟩=2*shadow C ⟨m,q⟩ := by simp [shadow]; ring
    constructor
    · rintro ⟨a,b,hm,hs⟩
      obtain ⟨j,rfl,hj⟩ := halve_scale m a b hm
      rw [sc] at hs
      have f := after hs
      rw [next_even] at f
      exact ⟨j,b,hj,by convert f using 2; simp [weight]; omega⟩
    · rintro ⟨a,b,hm,hs⟩
      refine ⟨a+1,b,?_,?_⟩
      · change 2*m=2^(a+1)*3^b; change m=_ at hm; rw [hm,Nat.pow_succ]; ring
      · rw [sc]; apply Center.before; rw [next_even]
        convert hs using 2; simp [weight]; omega
  | odd m q =>
    let p : Int := (C.q:Int)*m+81*q
    have lo : shadow C ⟨2*m,2*q+1⟩=2*p+81 := by simp [shadow,p]; ring
    have hi : shadow C ⟨3*m,3*q+1⟩=3*p+81 := by simp [shadow,p]; ring
    constructor
    · rintro ⟨a,b,hm,hs⟩
      obtain ⟨j,rfl,hj⟩ := halve_scale m a b hm
      rw [lo] at hs
      have f := after hs
      rw [next_odd] at f
      refine ⟨j,b+1,?_,?_⟩
      · change 3*m=2^j*3^(b+1); rw [hj,Nat.pow_succ]; ring
      · rw [hi]; convert f using 2; simp [weight]; omega
    · rintro ⟨a,b,hm,hs⟩
      obtain ⟨j,rfl,hj⟩ := third_scale m a b hm
      refine ⟨a+1,j,?_,?_⟩
      · change 2*m=2^(a+1)*3^j; rw [hj,Nat.pow_succ]; ring
      · rw [lo]; apply Center.before; rw [next_odd,←hi]
        convert hs using 2; simp [weight]; omega

private theorem square_weight (a b : Nat) : (2:Nat)^(2*a+3*b) ≤ (2^a*3^b)*(2^a*3^b) := by
  have h8 : (8:Nat)^b≤(9:Nat)^b := Nat.pow_le_pow_left (by decide) b
  calc
    _ = (2^a*2^a)*8^b := by rw [show 2*a=a+a by omega,Nat.pow_add,Nat.pow_add,Nat.pow_mul]
    _ ≤ (2^a*2^a)*9^b := Nat.mul_le_mul_left _ h8
    _ = _ := by rw [show (9:Nat)^b=3^b*3^b by rw [← Nat.mul_pow]]; ring

private theorem small_weight {D a b cap j : Nat} (hm : 2^a*3^b≤cap*2^D) (hc : cap*cap<2^j) :
    2*a+3*b<2*D+j := by
  have pl := square_weight a b
  have pr : (cap*2^D)*(cap*2^D)<2^(2*D+j) := calc
    _ = (2^D*2^D)*(cap*cap) := by ring
    _ < (2^D*2^D)*2^j := Nat.mul_lt_mul_of_pos_left hc (by positivity)
    _ = _ := by rw [show 2*D=D+D by omega,Nat.pow_add,Nat.pow_add]
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp ((pl.trans (Nat.mul_le_mul hm hm)).trans_lt pr)

private def listed (p e : Int) (s : Nat) : Prop :=
  (p=549 ∧ e=1 ∧ s=576) ∨ (p=1017 ∧ e=3 ∧ s=1152) ∨
  (p=1098 ∧ e=3 ∧ s=1152) ∨ (p=783 ∧ e=2 ∧ s=864)
deriving instance Decidable for listed

private theorem finite_scan : ∀ (a : Fin 12) (b : Fin 4) (q : Fin 57),
    let s := 2^a.val*3^b.val
    let e : Int := 2*(a.val:Int)+3*b.val-17
    let p : Int := 81*(q.val:Int)+(52*s%81:Nat)
    3 ≥ e → -4 ≤ e → s≤1296 → p*p≤164025*(2^((e+4).toNat):Nat) →
      scan 32 (p,e)=true → listed p e s := by decide +kernel

private theorem fractional {C x a b} (hm : x.m=2^a*3^b)
    (hs : Center (shadow C x,weight C a b)) (price : x.m≤1296*2^C.D) (fr : shadow C x%81≠0) :
    ∃ z : Nat, x.m=2^C.D*z ∧ listed (shadow C x) (weight C a b) z := by
  have w := small_weight (hm ▸ price) (by decide : 1296*1296<2^21)
  have wh : weight C a b≤3 := by unfold weight; omega
  obtain ⟨j,je,pq⟩ := bounds hs
  change weight C a b+(grade (shadow C x):Int)=j at je
  have gl := grade_le (shadow C x)
  have wl : -4≤weight C a b := by omega
  have bl : b≤3 := by
    by_contra! large
    obtain ⟨i,rfl⟩ : ∃ i,b=4+i := ⟨b-4,by omega⟩
    rw [shadow,hm,Nat.pow_add] at fr
    push_cast at fr
    norm_num at fr
    exfalso; apply fr
    ring_nf
    omega
  let d := a-C.D
  have ad : a=C.D+d := by dsimp [d]; unfold weight at wl; omega
  have ed : weight C a b=2*(d:Int)+3*b-17 := by unfold weight; omega
  let s := 2^d*3^b
  have sf : x.m=2^C.D*s := by conv_lhs => rw [hm,ad,Nat.pow_add,Nat.mul_assoc]
  have sp : s≤1296 := Nat.le_of_mul_le_mul_left (by simpa [sf,Nat.mul_comm] using price) (by positivity : 0<2^C.D)
  have residue : shadow C x%81=(52*s%81:Nat) := by
    have adr : (C.q:Int)*((2^C.D:Nat):Int)=81*C.r+52 := by exact_mod_cast (Nat.mul_comm _ _).trans C.address.symm
    simp only [shadow,sf,Nat.cast_mul,←mul_assoc,adr]
    push_cast
    have eqn : (81*(C.r:Int)+52)*(s:Int)+81*x.p=81*((C.r:Int)*s+x.p)+52*s := by ring
    rw [eqn]; omega
  have pos := positive hs
  change 81≤ shadow C x at pos
  have ub : shadow C x<4617 := by
    change shadow C x*shadow C x≤_ at pq
    have jl : j≤7 := by omega
    have p2 := Nat.pow_le_pow_right (by decide : 0<2) jl
    norm_num at p2
    have p2i : ((2^j:Nat):Int)≤128 := by exact_mod_cast p2
    by_contra! large
    have sq := mul_self_le_mul_self (by decide : (0:Int)≤4617) large
    nlinarith only [pq,p2i,sq]
  have ray := finite_scan ⟨d,by omega⟩ ⟨b,by omega⟩ ⟨(shadow C x/81).toNat,by omega⟩
  have addr : 81*(((shadow C x/81).toNat:Int))+((52*s%81:Nat):Int)=shadow C x := by omega
  dsimp only at ray
  change (2*(d:Int)+3*b-17≤3 → -4≤2*(d:Int)+3*b-17 → s≤1296 →
    _ → _ → _) at ray
  rw [←ed,addr] at ray
  refine ⟨s,sf,ray wh wl sp ?_ (scan_true hs 32)⟩
  have je4 : j≤(weight C a b+4).toNat := by omega
  have po := Nat.pow_le_pow_right (by decide : 0<2) je4
  change shadow C x*shadow C x≤_ at pq
  exact pq.trans (by exact_mod_cast Nat.mul_le_mul_left 164025 po)

private theorem core_at {p e : Int} (h : Center (p,e)) (ip : p%81=0) :
    ∃ n : Nat, p=81*(n:Int) ∧ InComponent (n,e) := by
  have pos := positive h
  refine ⟨(p/81).toNat,?_,?_⟩
  · change 81≤p at pos; omega
  · apply integral_part h
    apply Prod.ext
    · change 81≤p at pos; change p=81*((p/81).toNat:Int); omega
    · rfl

private theorem int_cap {p : Nat} {e : Int} (h : InComponent (p,e)) (l : Nat) (le : e≤l) :
    5≤p ∧ p*p≤25*2^l := by
  obtain ⟨hp,j,eqn,hj⟩ := envelope h
  exact ⟨hp,(square_le p).trans (hj.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))))⟩

private def iterate : Nat → S → S
  | 0,s => s
  | n+1,s => iterate n (next s)

private theorem lift {s n} (h : iterate n s=embed (5,0)) : Center s := by
  induction n generalizing s with
  | zero => change s=embed (5,0) at h; rw [h]; exact .core _ InComponent.phase5
  | succ _ ih => exact .before s (ih h)

private theorem core_values :
    Center (405,0) ∧ Center (729,2) ∧ Center (549,1) ∧ Center (1017,3) ∧ Center (1134,3) :=
  ⟨lift (n:=0) (by decide),lift (n:=7) (by decide),lift (n:=5) (by decide),
   lift (n:=6) (by decide),lift (n:=3) (by decide)⟩

private theorem lower_class {C u a b} (hm : (lower u).m=2^a*3^b)
    (hs : Center (shadow C (lower u),weight C a b)) (price : u.m≤144*2^C.D) :
    (shadow C (lower u)=405 ∧ weight C a b=0) ∨
    (shadow C (lower u)=549 ∧ weight C a b=1) := by
  have lim : (lower u).m≤576*2^C.D := by change 4*u.m≤_; omega
  have w := small_weight (hm ▸ lim) (by decide : 576*576<2^19)
  have wh : weight C a b≤1 := by unfold weight; omega
  have par := (binary_shadows C u).1
  by_cases ip : shadow C (lower u)%81=0
  · obtain ⟨n,eqn,core⟩ := core_at hs ip
    obtain ⟨p5,sq⟩ := int_cap core 1 wh
    have le : n≤7 := by nlinarith
    have n5 : n=5 := by omega
    subst n
    exact Or.inl ⟨eqn,(phase_exponent core).1 rfl⟩
  · obtain ⟨s,sf,ready⟩ := fractional hm hs (by omega) ip
    unfold listed at ready
    rcases ready with good|good|good|good <;> omega

private theorem upper_class {C u a b} (hm : (upper u).m=2^a*3^b)
    (hs : Center (shadow C (upper u),weight C a b)) (price : u.m≤144*2^C.D) :
    (shadow C (upper u)=729 ∧ weight C a b=2) ∨
    (shadow C (upper u)=1017 ∧ weight C a b=3) := by
  have lim : (upper u).m≤1152*2^C.D := by change 8*u.m≤_; omega
  have w := small_weight (hm ▸ lim) (by decide : 1152*1152<2^21)
  have wh : weight C a b≤3 := by unfold weight; omega
  have par := (binary_shadows C u).2
  by_cases ip : shadow C (upper u)%81=0
  · obtain ⟨n,eqn,core⟩ := core_at hs ip
    obtain ⟨p5,sq⟩ := int_cap core 3 wh
    have le : n≤14 := by nlinarith
    have n9 : n=9 := by omega
    subst n
    exact Or.inl ⟨eqn,flight9 _ core⟩
  · obtain ⟨s,sf,ready⟩ := fractional hm hs (by omega) ip
    unfold listed at ready
    rcases ready with good|good|good|good <;> omega

private theorem binary_projects {C} (u : Aff) (cost : Fits C u) :
    Projects C (lower u) ↔ Projects C (upper u) := by
  have price : u.m≤144*2^C.D := dom cost
  obtain ⟨lo,hi⟩ := binary_shadows C u
  have slopes : (upper u).m=2*(lower u).m := by change 8*u.m=2*(4*u.m);omega
  constructor
  · rintro ⟨a,b,hm,hs⟩
    refine ⟨a+1,b,by rw [slopes,hm,Nat.pow_succ];ring,?_⟩
    rcases lower_class hm hs price with ⟨pt,wt⟩|⟨pt,wt⟩
    · convert core_values.2.1 using 2 <;> unfold weight at * <;> omega
    · convert core_values.2.2.2.1 using 2 <;> unfold weight at * <;> omega
  · rintro ⟨a,b,hm,hs⟩
    rw [slopes] at hm
    obtain ⟨j,rfl,hj⟩ := halve_scale _ a b hm
    refine ⟨j,b,hj,?_⟩
    rcases upper_class (slopes.trans hm) hs price with ⟨pt,wt⟩|⟨pt,wt⟩
    · convert core_values.1 using 2 <;> unfold weight at * <;> omega
    · convert core_values.2.2.1 using 2 <;> unfold weight at * <;> omega

private theorem starts {C x} (initial : x=nine (parent C) ∨ x=lower (parent C)) : Projects C x := by
  rcases initial with rfl|rfl
  · refine ⟨C.D+4,4,?_,?_⟩
    · change 9*(144*2^C.D)=2^(C.D+4)*3^4; rw [Nat.pow_add]; ring
    · rw [nine_shadow,parent_shadow,show weight C (C.D+4) 4=3 by unfold weight; omega]
      exact core_values.2.2.2.2
  · refine ⟨C.D+6,2,?_,?_⟩
    · change 4*(144*2^C.D)=2^(C.D+6)*3^2; rw [Nat.pow_add]; ring
    · rw [(binary_shadows C _).1,parent_shadow,show weight C (C.D+6) 2=1 by unfold weight; omega]
      exact core_values.2.2.1

private theorem preserved {C x y} (w : Word C x y) (h : Projects C x) : Projects C y := by
  induction w with
  | nil => exact h
  | ordinary _ edge ih => exact (ordinary_projects edge).mp ih
  | reverse _ edge ih => exact (ordinary_projects edge).mpr ih
  | down u _ cost ih => exact (binary_projects u cost).mpr ih
  | up u _ cost ih => exact (binary_projects u cost).mp ih

/-- The positive-label funding interval in the shifted coordinate x=n+1;
the inequality must hold through the tail of the progression. -/
def Small (C : Chart) (x : Aff) : Prop :=
  ∃ N : Nat, ∀ t : Nat, N≤t → 8*(val x t+1)≤9*val (parent C) t

/-- No such word reaches the physical funding interval, even with a
non-strict price and both directions of every binary comparison. -/
theorem no_small {C first last} (initial : first=nine (parent C) ∨ first=lower (parent C))
    (word : Word C first last) : ¬Small C last := by
  rintro ⟨N,small⟩
  let left : Aff := ⟨8*last.m,8*last.p-8⟩
  let right : Aff := ⟨9*(parent C).m,9*(parent C).p⟩
  have d : left.m≤right.m := by
    apply dom
    refine ⟨N,fun t ht => ?_⟩
    have h := small t ht
    simp only [val,left,right,Nat.cast_mul,Nat.cast_ofNat] at h ⊢
    linarith
  change 8*last.m≤9*(144*2^C.D) at d
  have fee : last.m≤162*2^C.D := by omega
  obtain ⟨a,b,hm,hs⟩ := preserved word (starts initial)
  have w := small_weight (hm ▸ fee) (by decide : 162*162<2^15)
  have wh : weight C a b≤ -3 := by unfold weight; omega
  by_cases ip : shadow C last%81=0
  · obtain ⟨_,_,core⟩ := core_at hs ip
    obtain ⟨_,j,eqn,_⟩ := envelope core
    change weight C a b=(j:Int) at eqn; omega
  · obtain ⟨s,slope,ready⟩ := fractional hm hs (by omega) ip
    unfold listed at ready; omega

/-- The literal three physical bottom residue classes on the positive tail. -/
def EarlierBottom (C : Chart) (c : Aff) : Prop :=
  ∃ N:Nat, ∀ t:Nat, N≤t → val c t<val (parent C) t ∧
    (val c t%288=244 ∨ val c t%288=82 ∨ val c t%144=91)

private theorem weight_three_price {C a b v : Nat} (m : 81*v=2^a*3^b)
    (le : v≤16*2^C) (phase : 2*a+3*b=2*C+20) : v=16*2^C := by
  obtain ⟨j,rfl,h27⟩ := third_scale (27*v) a b (by omega)
  obtain ⟨j,rfl,h9⟩ := third_scale (9*v) a j (by omega)
  obtain ⟨j,rfl,h3⟩ := third_scale (3*v) a j (by omega)
  obtain ⟨j,rfl,h1⟩ := third_scale v a j (by omega)
  have exp : 2*a+3*j=2*C+8 := by omega
  have sq := square_weight a j
  rw [←h1,exp,show 2*C=C+C by omega,Nat.pow_add,Nat.pow_add] at sq
  have bound : (16*2^C)*(16*2^C)≤v*v := by
    convert sq using 1; ring
  exact Nat.le_antisymm le (Nat.mul_self_le_mul_self_iff.mp bound)

private theorem pin13 {e : Int} (h : InComponent (13,e)) : e=3 := by
  have := flight_exponent 13 e (-3) 6 h (by decide)
  omega

private theorem pin14 {e : Int} (h : InComponent (14,e)) : e=3 := by
  have := flight_exponent 14 e (-3) 3 h (by decide)
  omega

/-- Even allowing every strictly smaller physical Three bottom callback as
a terminal leaves the signed dyadic chart ungrounded. -/
theorem no_earlier_bottom {C first c} (initial : first=nine (parent C) ∨ first=lower (parent C))
    (word : Word C first (nine c)) : ¬EarlierBottom C c := by
  rintro ⟨N,earlier⟩
  have cpay : c.m≤144*2^C.D := dom ⟨N,fun t ht => (earlier t ht).1.le⟩
  have mod9 (t : Nat) (ht : N≤t) : val c t%9=1 := by
    obtain h|h|h := (earlier t ht).2 <;> omega
  have g0 := mod9 N le_rfl
  have g1 := mod9 (N+1) (by omega)
  have rise : val c (N+1)=val c N+c.m := by simp [val]; ring
  have c9 : c.m%9=0 := by omega
  let v := c.m/9
  have cm : c.m=9*v := by dsimp [v]; omega
  obtain ⟨a,b,hm,hs⟩ := preserved word (starts initial)
  have nine_m : (nine c).m=81*v := by change 9*c.m=81*v; omega
  have budget : 2^a*3^b≤1296*2^C.D := by rw [←hm,nine_m]; omega
  have w := small_weight budget (by decide : 1296*1296<2^21)
  have wh : weight C a b≤3 := by unfold weight; omega
  have ip : shadow C (nine c)%81=0 := by
    simp only [shadow,nine_m,Nat.cast_mul,Nat.cast_ofNat]
    ring_nf
    omega
  obtain ⟨n,eqn,core⟩ := core_at hs ip
  obtain ⟨p5,sq⟩ := int_cap core 3 wh
  have lim : n≤14 := by nlinarith
  let t := 32*N+15*C.q
  have rt : (shadow C c+81*val c t)%32=0 := by
    have form : shadow C c+81*val c t=32*((81*(N:Int)+38*C.q)*c.m) := by
      simp [shadow,val,t]; ring
    rw [form]; omega
  have signed := nine_shadow C c
  obtain ⟨lt,classes⟩ := earlier t (by dsimp [t]; omega)
  have codes : n=13 ∨ n=14 := by
    rcases classes with z|z|z <;> omega
  have wt : weight C a b=3 := codes.elim (fun z => pin13 (z ▸ core)) (fun z => pin14 (z ▸ core))
  have vm := weight_three_price (C:=C.D) (nine_m.symm.trans hm) (by omega) (by unfold weight at wt; omega)
  have same : c.m=(parent C).m := by change c.m=144*2^C.D;omega
  have pd := parent_shadow C
  have diff : shadow C c-shadow C (parent C)=81*(c.p-(parent C).p) := by
    simp only [shadow,same]; ring
  have eqp : c.p=(parent C).p := by omega
  have sameVal : val c t=val (parent C) t := by simp only [val,same,eqp]
  omega

private theorem append {C x y z} (xy : Word C x y) (yz : Word C y z) : Word C x z := by
  induction yz with
  | nil => exact xy
  | ordinary _ step ih => exact .ordinary ih step
  | reverse _ step ih => exact .reverse ih step
  | down u _ fit ih => exact .down u ih fit
  | up u _ fit ih => exact .up u ih fit

private theorem backwards {C x y} (w : Word C x y) : Word C y x := by
  induction w with
  | nil => exact .nil _
  | ordinary _ edge ih => exact append (.reverse (.nil _) edge) ih
  | reverse _ edge ih => exact append (.ordinary (.nil _) edge) ih
  | down u _ fit ih => exact append (.up u (.nil _) fit) ih
  | up u _ fit ih => exact append (.down u (.nil _) fit) ih

private theorem word_of_forward (C : Chart) {x y} (path : Forward x y) : Word C x y := by
  induction path with
  | nil => exact .nil _
  | cons edge _ ih => exact append (.ordinary (.nil _) edge) ih

/-- The usual free identification at c≡3 (mod 4) is contained in the ordinary
letters. Here its physical endpoints are c−1 and 3c−1. -/
theorem free_fork_word (C : Chart) (m : Nat) (q : Int) :
    Word C ⟨4*m,4*q-2⟩ ⟨12*m,12*q-8⟩ := by
  obtain ⟨lo,hi⟩ := free_fork m q
  exact append (word_of_forward C lo) (backwards (word_of_forward C hi))

/-- The obstruction also excludes a leaf which joins the two physical arms
at an arbitrarily large common affine label. -/
theorem no_join {C first stop} (initial : first=nine (parent C) ∨ first=lower (parent C))
    (arm : Word C first stop) : ¬Word C (parent C) stop := by
  intro path
  apply no_small initial (append arm (backwards path))
  refine ⟨0,fun t _ => ?_⟩
  have h : 0≤((144*2^C.D:Nat):Int)*t := by positivity
  change 8*(((144*2^C.D:Nat):Int)*t-(-(91+144*(C.r:Int)))+1)≤
      9*(((144*2^C.D:Nat):Int)*t-(-(91+144*(C.r:Int))))
  omega

/-- Two forward ordinary letters send 4c−1 to 9c−1 on every chart. -/
theorem four_to_nine (C : Chart) (c : Aff) : Word C (lower c) (nine c) := by
  have one := Ordinary.odd (2*c.m) (2*c.p)
  have two := Ordinary.odd (3*c.m) (3*c.p)
  rw [show 2*(2*c.m)=4*c.m by omega,show 2*(2*c.p)+1=4*c.p+1 by omega,
    show 3*(2*c.m)=6*c.m by omega,show 3*(2*c.p)+1=6*c.p+1 by omega] at one
  rw [show 2*(3*c.m)=6*c.m by omega,show 2*(3*c.p)+1=6*c.p+1 by omega,
    show 3*(3*c.m)=9*c.m by omega,show 3*(3*c.p)+1=9*c.p+1 by omega] at two
  exact .ordinary (.ordinary (.nil _) one) two

/-- Grounding at the ordinary fourfold representative of an earlier callback
is excluded by the same bound. -/
theorem no_earlier_four {C first c} (initial : first=nine (parent C) ∨ first=lower (parent C))
    (word : Word C first (lower c)) : ¬EarlierBottom C c :=
  no_earlier_bottom initial (append word (four_to_nine C c))

/-- A chart containing the obstruction occurs at every dyadic depth. -/
theorem chart_at (D : Nat) : ∃ C : Chart, C.D=D ∧ C.r<2^D := by
  induction D with
  | zero => exact ⟨⟨0,0,52,rfl⟩,rfl,by decide⟩
  | succ D ih =>
    obtain ⟨⟨d,r,q,addr⟩,eqn,rh⟩ := ih
    change d=D at eqn
    subst d
    change r<2^D at rh
    by_cases even : q%2=0
    · have split : q=2*(q/2) := by omega
      refine ⟨⟨D+1,r,q/2,?_⟩,rfl,?_⟩
      · rw [addr,Nat.pow_succ,Nat.mul_assoc,←split]
      · change r<2^(D+1); rw [Nat.pow_succ]; omega
    · have split : q+81=2*((q+81)/2) := by omega
      refine ⟨⟨D+1,r+2^D,(q+81)/2,?_⟩,rfl,?_⟩
      · rw [Nat.pow_succ,Nat.mul_assoc,←split]; nlinarith only [addr]
      · change r+2^D<2^(D+1); rw [Nat.pow_succ]; omega

#print axioms no_small
#print axioms no_earlier_bottom
#print axioms no_join
#print axioms no_earlier_four
#print axioms chart_at

end CollatzConjecture.ThreeRow303DyadicWall
