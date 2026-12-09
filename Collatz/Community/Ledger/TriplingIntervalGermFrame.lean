import Collatz.Community.Ledger.TriplingIntervalGermOrdinary
import Collatz.Community.Ledger.TriplingChargedClassRank
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases

/-! # The mixed clock-two germ on a physical interval certificate

A finite fork-free certificate accepted by the project checker has a leaf
compatible with the pair of local parameters n₂ = −1 and n₃ = 0. Its first
gate, or its terminal descent, lies after a prefix of ordinary moves. -/

namespace CollatzConjecture.TriplingMixedFork.Affine
open Function MixedPositiveShadow

abbrev Form := ℕ × ℕ

structure Frame where
  q : ℤ
  binaryNumerator : ℤ
  ternaryParameter : ℚ
  slopeUnit : ℚ

def eval (c : Frame) (x : Form) : State :=
  ⟨c.q * (x.1 + 1) + x.2 * c.binaryNumerator,
   x.1 + x.2 * c.ternaryParameter + 1, x.2 * c.slopeUnit⟩

private theorem double_step (c : Frame) (odd : c.q%2=1) (a s : ℕ) :
    step c.q (eval c (2*a,2*s)) = eval c (a,s) := by
  have E : (eval c (2*a,2*s)).bin = 2*(eval c (a,s)).bin-c.q := by
    simp [eval]; ring
  have red : (eval c (2*a,2*s)).bin%2 ≠ 0 := by rw [E]; omega
  unfold step
  rw [ite_eq_right red]
  ext
  · simp only; rw [E]; omega
  · simp [eval]; ring
  · simp [eval]; ring

private theorem odd_step (c : Frame) (a s : ℕ) :
    step c.q (eval c (2*a+1,2*s)) = eval c (3*a+2,3*s) := by
  have source : (eval c (2*a+1,2*s)).bin = 2*(eval c (a,s)).bin := by
    simp [eval]; ring
  have target : (eval c (3*a+2,3*s)).bin = 3*(eval c (a,s)).bin := by
    simp [eval]; ring
  have red : (eval c (2*a+1,2*s)).bin%2=0 := by rw [source]; omega
  unfold step
  rw [ite_eq_left red]
  ext
  · simp only; rw [source,target]; omega
  · simp [eval]; ring
  · simp [eval]; ring

/-- Exact ordinary cases 0,1,2,3 of the published affine form checker. -/
def move (x : Form) : ℕ → Option Form
  | 0 => some (2*x.1,2*x.2)
  | 1 => if x.1%2=0 ∧ x.2%2=0 then some (x.1/2,x.2/2) else none
  | 2 => if x.1%2=1 ∧ x.2%2=0 then some ((3*x.1+1)/2,3*x.2/2) else none
  | 3 => if x.1%3=2 ∧ x.2%3=0 then some ((2*x.1-1)/3,2*x.2/3) else none
  | _+4 => none

def walk (x : Form) : List ℕ → Option Form
  | [] => some x
  | op :: ops => (move x op).bind (fun y => walk y ops)

private theorem next_meets {q : ℤ} {p v : State} (h : step q p=v) : Meet q p v :=
  ⟨1,0,h⟩

theorem move_meet (c : Frame) (qodd : c.q%2=1) {x y : Form} {op : ℕ}
    (pass : move x op=some y) : Meet c.q (eval c x) (eval c y) := by
  obtain ⟨a,s⟩ := x
  rcases op with _|_|_|_|k
  · simp [move] at pass
    subst y
    exact (next_meets (double_step c qodd a s)).symm
  · simp only [move] at pass
    split at pass
    · rename_i h
      simp only [Option.some.injEq] at pass
      subst y
      apply next_meets
      convert double_step c qodd (a/2) (s/2) using 2
      congr 1
      apply Prod.ext <;> dsimp <;> omega
    · contradiction
  · simp only [move] at pass
    split at pass
    · rename_i h
      simp only [Option.some.injEq] at pass
      subst y
      apply next_meets
      convert odd_step c (a/2) (s/2) using 2 <;> congr 1 <;> first | omega | (apply Prod.ext <;> dsimp <;> omega)
    · contradiction
  · simp only [move] at pass
    split at pass
    · rename_i h
      simp only [Option.some.injEq] at pass
      subst y
      apply Meet.symm
      apply next_meets
      convert odd_step c (a/3) (s/3) using 2 <;> congr 1 <;> first | omega | (apply Prod.ext <;> dsimp <;> omega)
    · contradiction
  · simp [move] at pass

/-- Every checked ordinary prefix specializes to an exact simultaneous orbit
meeting, preserving the binary value, ternary value and the relative slope. -/
theorem walk_meet (c : Frame) (qodd : c.q%2=1) (word : List ℕ) {x y : Form}
    (pass : walk x word=some y) : Meet c.q (eval c x) (eval c y) := by
  induction word generalizing x y with
  | nil => simp only [walk,Option.some.injEq] at pass; subst y; exact Meet.refl _ _
  | cons op w ih =>
    cases h : move x op with
    | none => simp [walk,h] at pass
    | some z =>
      simp only [walk,h,Option.bind_some] at pass
      exact (move_meet c qodd h).trans (ih pass)

/-- Binary and ternary subdivision with a leaf predicate depending on the
path. This is the branching algebra of the public two/three cover. -/
inductive Partition (leaf : ℕ → ℕ → ℕ → Prop) : ℕ → ℕ → ℕ → Prop
  | done {a b t} : leaf a b t → Partition leaf a b t
  | two {a b t} : Partition leaf (a+1) b t → Partition leaf (a+1) b (t+2^a*3^b) →
      Partition leaf a b t
  | three {a b t} : (∀ r<3, Partition leaf a (b+1) (t+r*2^a*3^b)) →
      Partition leaf a b t

end CollatzConjecture.TriplingMixedFork.Affine

namespace CollatzConjecture.TriplingMixedFork.Affine.Upper
open Function MixedPositiveShadow

/-- N+1=2h and the parameter stride of the upper arm is 2p with p odd.
The mixed point has t₂=−h/p, t₃=0. -/
def Selected (h p a b t : ℕ) : Prop :=
  ∃ l z : ℕ, t=3^b*l ∧ h+p*t=2^a*z

private theorem unit (p b : ℕ) (odd : p%2=1) : p*3^b%2=1 := by
  have powodd : 3^b%2=1 := by
    induction b with
    | zero => decide
    | succ i ih => rw [pow_succ,Nat.mul_mod,ih]
  rw [Nat.mul_mod,odd,powodd]

private theorem fork2 {h p a b t : ℕ} (odd : p%2=1) (sel : Selected h p a b t) :
    Selected h p (a+1) b t ∨ Selected h p (a+1) b (t+2^a*3^b) := by
  obtain ⟨l,z,rfl,e⟩ := sel
  by_cases even : z%2=0
  · left; refine ⟨l,z/2,rfl,?_⟩
    rw [e,pow_succ,Nat.mul_assoc,show 2*(z/2)=z by omega]
  · right
    have := unit p b odd
    have hdiv : 2*((z+p*3^b)/2)=z+p*3^b := by omega
    refine ⟨l+2^a,(z+p*3^b)/2,by ring,?_⟩
    rw [Nat.mul_add,←Nat.add_assoc,e,pow_succ,Nat.mul_assoc (2^a) 2,hdiv]
    ring

private theorem fork3 {h p a b t : ℕ} (sel : Selected h p a b t) :
    ∃ r : ℕ, r<3 ∧ Selected h p a (b+1) (t+r*2^a*3^b) := by
  obtain ⟨l,z,rfl,e⟩ := sel
  have digit : ∃ r : ℕ, r<3 ∧ (l+r*2^a)%3=0 := by
    clear e
    have two : 2^a%3=1 ∨ 2^a%3=2 := by
      induction a with
      | zero => decide
      | succ i ih =>
        rw [pow_succ,Nat.mul_mod]
        rcases ih with g|g <;> rw [g] <;> decide
    by_cases h0 : l%3=0
    · exact ⟨0,by decide,by simpa using h0⟩
    by_cases h1 : (l+2^a)%3=0
    · exact ⟨1,by decide,by simpa using h1⟩
    exact ⟨2,by decide,by omega⟩
  obtain ⟨r,lt,div⟩ := digit
  refine ⟨r,lt,(l+r*2^a)/3,z+p*r*3^b,?_,?_⟩
  · rw [pow_succ,Nat.mul_assoc (3^b) 3,show 3*((l+r*2^a)/3)=l+r*2^a by omega]
    ring
  · rw [Nat.mul_add,←Nat.add_assoc,e]; ring

/-- Subdivision preserves the existence of a leaf containing a given mixed germ. -/
theorem selected_descendant (h p : ℕ) (odd : p%2=1) {leaf : ℕ → ℕ → ℕ → Prop}
    {a b t : ℕ} (node : Partition leaf a b t) (sel : Selected h p a b t) :
    ∃ i j r, leaf i j r ∧ Selected h p i j r := by
  induction node with
  | done accept => exact ⟨_,_,_,accept,sel⟩
  | two _ _ lo hi => exact (fork2 odd sel).elim lo hi
  | three _ ih =>
    obtain ⟨r,lt,s⟩ := fork3 sel
    exact ih r lt s

end CollatzConjecture.TriplingMixedFork.Affine.Upper

namespace CollatzConjecture.TriplingIntervalGermTree
open TriplingLowClockTree (NCover)
open TriplingChargedClassRank
open TriplingMixedFork Affine
open private stepForm follow small finish from Collatz.Community.Ledger.TriplingTowerForkRoute

def NoFork : NCover → Prop
  | .word _ => True
  | .fork _ _ _ => False
  | .two l r => NoFork l ∧ NoFork r
  | .three l m r => NoFork l ∧ NoFork m ∧ NoFork r

theorem partition {bl : List (ℕ × ℕ)} {f d : ℕ} (tree : NCover) (hn : NoFork tree)
    {i j A : ℕ} (h : gSafe bl f d tree A (2^i*3^j) = true) :
    Partition (fun u v c => ∃ w, gPlain bl c (2^u*3^v) f d w=true) i j A := by
  induction tree generalizing i j A with
  | word w => exact .done ⟨w,h⟩
  | fork p l r => exact False.elim hn
  | two l r il ir =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
    apply Partition.two
    · apply il hn.1
      simpa only [pow_succ',Nat.mul_assoc] using hl
    · apply ir hn.2
      simpa only [pow_succ',Nat.mul_assoc] using hr
  | three l m r il im ir =>
    obtain ⟨hlm,hr⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hl,hm⟩ := Bool.and_eq_true_iff.mp hlm
    apply Partition.three
    have sf : 2^i*3^(j+1) = 3*(2^i*3^j) := by rw [pow_succ]; ring
    intro k hk
    interval_cases k
    · simp only [zero_mul,add_zero]
      exact il hn.1 (sf ▸ hl)
    · simp only [one_mul]
      exact im hn.2.1 (sf ▸ hm)
    · rw [Nat.mul_assoc]
      exact ir hn.2.2 (sf ▸ hr)

/-- Endpoint at the first opportunity to use anything beyond ordinary moves. -/
inductive Opportunity (bl : List (ℕ × ℕ)) (A S : ℕ) (x : Affine.Form) : Prop
  | descend : 0<x.1 → x.1<A → x.2≤S → Opportunity bl A S x
  | forward : x.1%9=1 → x.2%9=0 → permit bl x=true →
      x.1<38*A → x.2≤38*S → Opportunity bl A S x
  | reverse : x.1%81=8 → x.2%81=0 → permit bl ((x.1+1)/9,x.2/9)=true →
      (x.1+1)/9<38*A → x.2/9≤38*S → Opportunity bl A S x

private theorem ordinary_move (fee : Affine.Form → Bool) (x : Affine.Form) {op : ℕ}
    (ho : op<4) : stepForm fee x op = move x op := by
  interval_cases op <;> rfl

theorem first_contact {bl A S} (x : Affine.Form) (w : List ℕ)
    (h : finish (38*A) (38*S) 38 (follow (pay bl (38*A) (38*S)) x w)=true) :
    ∃ word z, walk x word=some z ∧ Opportunity bl A S z := by
  induction w generalizing x with
  | nil =>
    simp only [follow,finish,small,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨[],x,rfl,.descend h.1 (by omega) (by omega)⟩
  | cons op w ih =>
    cases hs : stepForm (pay bl (38*A) (38*S)) x op with
    | none => simp [follow,hs,finish] at h
    | some y =>
      simp only [follow,hs,Option.bind_some] at h
      by_cases ho : op<4
      · obtain ⟨tail,z,hw,hz⟩ := ih y h
        rw [ordinary_move _ _ ho] at hs
        exact ⟨op::tail,z,by simp [walk,hs,hw],hz⟩
      rcases op with _|_|_|_|_|_|op
      · omega
      · omega
      · omega
      · omega
      · simp only [stepForm] at hs
        split at hs
        next valid =>
          obtain ⟨hb,hd,hf⟩ := valid
          change (permit bl x && decide (1*x.1 < 38*A ∧ 1*x.2 ≤ 38*S)) = true at hf
          simp only [Bool.and_eq_true,decide_eq_true_eq,one_mul] at hf
          exact ⟨[],x,rfl,.forward hb hd hf.1 hf.2.1 hf.2.2⟩
        next => contradiction
      · simp only [stepForm] at hs
        split at hs
        next valid =>
          obtain ⟨hb,hd,hf⟩ := valid
          change (permit bl (((x.1+1)/9,x.2/9) : Affine.Form) && decide (1*(((x.1+1)/9,x.2/9) : Affine.Form).1 < 38*A ∧ 1*(((x.1+1)/9,x.2/9) : Affine.Form).2 ≤ 38*S)) = true at hf
          simp only [Bool.and_eq_true,decide_eq_true_eq,one_mul] at hf
          exact ⟨[],x,rfl,.reverse hb hd hf.1 hf.2.1 hf.2.2⟩
        next => contradiction
      · simp [stepForm] at hs

theorem selected_opportunity {bl} (tree : NCover) (hn : NoFork tree)
    (h : gSafe bl 38 38 tree 2 1=true) :
    ∃ i j A l z w x, A=3^j*l ∧ 1+A=2^i*z ∧ walk (A,2^i*3^j) w=some x ∧
        Opportunity bl A (2^i*3^j) x := by
  have chart := partition (i:=0) (j:=0) (A:=2) tree hn h
  obtain ⟨i,j,A,⟨word,hw⟩,l,z,ht,hb⟩ := Upper.selected_descendant 1 1 (by decide)
    chart ⟨2,3,by decide,by decide⟩
  obtain ⟨w,x,arr,opp⟩ := first_contact (A,2^i*3^j) word hw
  exact ⟨i,j,A,l,z,w,x,ht,by simpa using hb,arr,opp⟩

end CollatzConjecture.TriplingIntervalGermTree

namespace CollatzConjecture.TriplingIntervalGermTree
open TriplingMixedFork Affine MixedPositiveShadow

/-- On a leaf A + 2^i 3^j k, k₂=−z/3^j and k₃=−l/2^i. -/
def frame (i j l z : ℕ) : Frame :=
  ⟨(3:ℤ)^j,-(z:ℤ),-(l:ℚ)/(2:ℚ)^i,1/((2:ℚ)^i*(3:ℚ)^j)⟩

theorem frame_odd (i j l z : ℕ) : (frame i j l z).q%2=1 := by
  change (3:ℤ)^j%2=1
  induction j with
  | zero => decide
  | succ j ih => rw [pow_succ,Int.mul_emod,ih]; decide

theorem frame_pos (i j l z : ℕ) : 0<(frame i j l z).q := by
  change 0<(3:ℤ)^j; positivity

theorem frame_seed {i j l z A : ℕ} (ht : A=3^j*l) (hb : 1+A=2^i*z) :
    eval (frame i j l z) (A,2^i*3^j) = ⟨0,1,1⟩ := by
  have bi : (1:ℤ)+A=2^i*z := by exact_mod_cast hb
  have te : (A:ℚ)=3^j*l := by exact_mod_cast ht
  ext
  · simp [eval,frame]; linear_combination (3:ℤ)^j*bi
  · simp [eval,frame]; field_simp; linear_combination te
  · simp [eval,frame]; field_simp

theorem coherent {i j l z A : ℕ} (ht : A=3^j*l) (hb : 1+A=2^i*z) (x : Affine.Form) :
    ((frame i j l z).q:ℚ)*((eval (frame i j l z) x).ter - (eval (frame i j l z) x).slope)
      = (eval (frame i j l z) x).bin := by
  obtain ⟨C,K⟩ := x
  have S : 1+(3:ℚ)^j*l=2^i*z := by rw [ht] at hb; exact_mod_cast hb
  have eq : (3:ℚ)^j*(-(l:ℚ)/2^i-1/(2^i*3^j))=-(z:ℚ) := by
    field_simp; linear_combination -S
  simp [eval,frame]; linear_combination (K:ℚ)*eq

theorem integral (i j l z : ℕ) (x : Affine.Form) :
    ThreeIntegral ((eval (frame i j l z) x).ter-1) := by
  obtain ⟨A,S⟩ := x
  refine ⟨(2:ℤ)^i*A-S*l,2^i,fun h => ?_,?_⟩
  · have := (Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 3)) h
    omega
  · simp [eval,frame]; field_simp; ring

theorem divided_integral {i j l z A S m r : ℕ} (hm : LT.lt 0 m)
    (base : A%m=r) (stride : S%m=0) :
    ThreeIntegral (((eval (frame i j l z) (A,S)).ter-(r+1:ℕ))/(m:ℚ))  := by
  have ha := Nat.mod_add_div A m
  have hs := Nat.mod_add_div S m
  rw [base] at ha
  rw [stride,zero_add] at hs
  have ec : (r:ℚ)+m*(A/m:ℕ) = A := by exact_mod_cast ha
  have sc : (m:ℚ)*(S/m:ℕ)=S := by exact_mod_cast hs
  have e : ((eval (frame i j l z) (A,S)).ter-(r+1:ℕ))/(m:ℚ) =
      (eval (frame i j l z) (A/m,S/m)).ter-1 := by
    apply (div_eq_iff (by positivity : (m:ℚ)≠0)).mpr
    simp [eval]
    linear_combination -ec - (frame i j l z).ternaryParameter * sc
  rw [e]; exact integral _ _ _ _ _

theorem budget {i j l z A C K price : ℕ} (ht : A=3^j*l)
    (base : C<price*A) (stride : K≤price*(2^i*3^j)) :
    let y := eval (frame i j l z) (C,K)
    y.slope≤price ∧ (y.slope=price → y.ter<1) := by
  dsimp only
  have den : (0:ℚ)<2^i*3^j := by positivity
  have slope : (eval (frame i j l z) (C,K)).slope = (K:ℚ)/(2^i*3^j) := by
    simp [eval,frame,div_eq_mul_inv]
  rw [slope]
  constructor
  · apply (div_le_iff₀ den).mpr
    exact_mod_cast stride
  · intro equality
    have e := (div_eq_iff (ne_of_gt den)).mp equality
    rw [ht] at base
    have less : (C:ℚ)<price*(3^j*l) := by exact_mod_cast base
    have shifted : (eval (frame i j l z) (C,K)).ter=(C:ℚ)-price*3^j*l+1 := by
      simp [eval,frame]; field_simp
      linear_combination -(l:ℚ)*e
    rw [shifted]; linarith only [less]

theorem frame_meet {i j l z A : ℕ} (ht : A=3^j*l) (hb : 1+A=2^i*z)
    {w x} (hw : walk (A,2^i*3^j) w=some x) :
    Meet (frame i j l z).q ⟨0,1,1⟩ (eval (frame i j l z) x) := by
  rw [←frame_seed ht hb]
  exact walk_meet _ (frame_odd ..) w hw

private theorem scale_avoids {C K m r d Q V : ℕ} {p : ℤ}
    (unit : m.Coprime (Q*d))
    (eq : (d:ℤ)*((Q:ℤ)*C-K*V) = Q*p)
    (res : Int.ModEq m p ((d:ℤ)*r)) :
    TriplingIntervalChargedExcept.avoids (C,K) m r=false := by
  let g := K.gcd m
  have gm : (g:ℤ) ∣ m := by exact_mod_cast Nat.gcd_dvd_right K m
  have gk : (g:ℤ) ∣ K := by exact_mod_cast Nat.gcd_dvd_left K m
  have a : (g:ℤ) ∣ (Q:ℤ)*((d:ℤ)*r-p) :=
    dvd_mul_of_dvd_right (gm.trans (Int.modEq_iff_dvd.mp res)) _
  have b : (g:ℤ) ∣ ((d:ℤ)*V)*K := dvd_mul_of_dvd_right gk _
  have c : Int.ModEq g ((Q:ℤ)*d*C) ((Q:ℤ)*d*r) := by
    apply Int.modEq_iff_dvd.mpr
    convert dvd_sub a b using 1
    linear_combination -eq
  have cn : Nat.ModEq g (Q*d*C) (Q*d*r) := by exact_mod_cast c
  have result := Nat.ModEq.cancel_left_of_coprime
    (unit.coprime_dvd_left (Nat.gcd_dvd_right K m)) cn
  simpa [TriplingIntervalChargedExcept.avoids,Nat.ModEq] using result

/-- An odd-denominator residue at the binary center forces a hit on the
physical arithmetic progression, independently of its splitting depth. -/
theorem binary_mark {i j l z A C K u r d : ℕ} {p : ℤ} (ht : A=3^j*l) (hb : 1+A=2^i*z)
    (unit : Nat.Coprime 2 d) (res : Int.ModEq ((2:ℤ)^u) p ((d:ℤ)*r))
    (raw : (d:ℚ)*((eval (frame i j l z) (C,K)).ter-1-
       (eval (frame i j l z) (C,K)).slope)=p) :
    TriplingIntervalChargedExcept.avoids (C,K) (2^u) r=false := by
  have e := coherent ht hb (C,K)
  have f : (d:ℚ)*((3:ℚ)^j*C-K*z)=(3:ℚ)^j*p := by
    simp only [frame,eval,Int.cast_pow,Int.cast_ofNat,
      Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_neg,Int.cast_one] at e raw
    linear_combination (3:ℚ)^j*raw-(d:ℚ)*e
  apply scale_avoids (V:=z) (Q:=3^j) (d:=d) (p:=p)
  · exact (((by decide : Nat.Coprime 2 3).pow_right j).mul_right unit).pow_left u
  · exact_mod_cast f
  · exact_mod_cast res

theorem ternary_mark {i j l z C K u r : ℕ}
    (raw : (eval (frame i j l z) (C,K)).ter-1=r) :
    TriplingIntervalChargedExcept.avoids (C,K) (3^u) r=false := by
  have f : (2:ℚ)^i*C-K*l=(2:ℚ)^i*r := by
    simp [frame,eval] at raw
    field_simp at raw
    linear_combination raw
  apply scale_avoids (V:=l) (Q:=2^i) (d:=1) (p:=(r:ℤ))
  · simpa using ((by decide : Nat.Coprime 3 2).pow_left u).pow_right i
  · simp only [Nat.cast_one,one_mul]; exact_mod_cast f
  · simp

end CollatzConjecture.TriplingIntervalGermTree
