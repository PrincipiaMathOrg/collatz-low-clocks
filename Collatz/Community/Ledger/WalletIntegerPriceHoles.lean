import Collatz.Community.Ledger.WalletRoundedRough
namespace CollatzConjecture.WalletPhysicalSlopeGap
open private bounded from Collatz.Community.Ledger.WalletRoundedRough
local notation "T" => shortcutStep
def corner (cross : Bool) (D : ℕ) := if cross then 9*D-1 else D
def trits (cross : Bool) := if cross then 2 else 0
def shift (cross : Bool) := if cross then 1 else 0

theorem envelope (cross : Bool) {D B i j H : ℕ} (dp : 0<D) (ic : i ≤ H) (jc : j ≤ H)
    (hit : T^[i] B = T^[j] (corner cross D)) :
    ∃a ≤ i,∃b ≤ j, let A:=2^j*3^a;let C:=2^i*3^(b+trits cross)
      A*B  ≤  C*D+6^H ∧ C*D  ≤  A*B+2*6^H := by
  obtain ⟨a,e,ai,one,ec⟩:=bounded B i
  obtain ⟨b,f,bj,two,fc⟩:=bounded (corner cross D) j
  have same : 2^j*(3^a*B+e)=2^i*(3^b*(corner cross D)+f) := by
    rw [←one,←two,hit];ring
  have offset : corner cross D+shift cross=3^(trits cross)*D := by
    cases cross <;> simp [corner,trits,shift] <;> omega
  have align : 2^j*3^a*B+(2^j*e+2^i*3^b*shift cross)=2^i*3^(b+trits cross)*D+2^i*f := by
    calc _ = 2^j*(3^a*B+e)+2^i*3^b*shift cross := by ring
         _ = 2^i*(3^b*(corner cross D+shift cross)+f) := by rw [same];ring
         _ = _ := by rw [offset,pow_add];ring
  have cap (v x : ℕ) (vle : v ≤ H) (xle : x ≤ 3^H) : 2^v*x ≤ 6^H := by
    rw [show 6^H=2^H*3^H by rw [←mul_pow];rfl]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) vle) xle
  have left:=cap j e jc (ec.trans (Nat.pow_le_pow_right (by decide) ic))
  have right:=cap i f ic (fc.trans (Nat.pow_le_pow_right (by decide) jc))
  have tag : 2^i*3^b*shift cross ≤ 6^H := by
    have c:=cap i (3^b) ic (Nat.pow_le_pow_right (by decide) (bj.trans jc))
    cases cross <;> simp_all [shift]
  exact ⟨a,ai,b,bj,by omega,by omega⟩

theorem near (cross : Bool) {D B i j H : ℕ} (dp : 0<D) (ic : i ≤ H) (jc : j ≤ H)
    (hit : T^[i] B=T^[j] (corner cross D)) :
    ∃a ≤ i,∃b ≤ j, let R:ℝ:=(2^i*3^(b+trits cross))/(2^j*3^a)
      |(B:ℝ)/D-R|  ≤  2*6^H/D := by
  obtain ⟨a,ai,b,bj,left,right⟩:=envelope cross dp ic jc hit
  refine ⟨a,ai,b,bj,?_⟩
  let A:ℝ:=(2^j*3^a:ℕ)
  let C:ℝ:=(2^i*3^(b+trits cross):ℕ)
  have ap : 0<A := by dsimp [A];positivity
  have ao : 1 ≤ A := by dsimp [A];exact_mod_cast (Nat.succ_le_of_lt (show 0<2^j*3^a by positivity))
  have dr : 0<(D:ℝ) := by exact_mod_cast dp
  have l : A*B  ≤  C*D+(6:ℝ)^H := by dsimp [A,C];exact_mod_cast left
  have r : C*D  ≤  A*B+2*(6:ℝ)^H := by dsimp [A,C];exact_mod_cast right
  have n : (2:ℝ)*6^H  ≤  (2*6^H)*A := le_mul_of_one_le_right (by positivity) ao
  change |(B:ℝ)/D-((2:ℝ)^i*3^(b+trits cross))/(2^j*3^a)| ≤ 2*6^H/D
  have AA : (2:ℝ)^j*3^a=A := by dsimp [A];push_cast;rfl
  have CC : (2:ℝ)^i*3^(b+trits cross)=C := by dsimp [C];push_cast;rfl
  rw [AA,CC,abs_le]
  constructor <;> field_simp [dr.ne',ap.ne'] <;> nlinarith only [l,r,n,show 0 ≤ (6:ℝ)^H by positivity]
#print axioms envelope
#print axioms near
end CollatzConjecture.WalletPhysicalSlopeGap

namespace CollatzConjecture.WalletIntegerPriceHole
open WalletPhysicalSlopeGap (corner trits near)
noncomputable section
local notation "T" => shortcutStep
def scale (H : ℕ) := 16*(2*H+4)
def base (H t : ℕ) := scale H +16*t
def Label (H c : ℕ) (r : ℝ) : Prop := ∃i j : ℕ,r*((2:ℝ)^j*3^H)=2^i*3^c

private theorem incompatible {x y g : ℝ} {m n : ℕ} (gp : 0<g) (insideX : x<2*g)
    (insideY : g<y) (lt : m<n) (same : x*2^m=y*2^n) : False := by
  have pow : (2:ℝ)^m*2 ≤ 2^n := by
    rw [←pow_succ];exact pow_le_pow_right₀ (by norm_num) lt
  have yy:=mul_le_mul_of_nonneg_left pow (show 0 ≤ y by linarith)
  have diff : (2*y)*(2:ℝ)^m  ≤  x*2^m := by nlinarith only [yy,same]
  have obs:=le_of_mul_le_mul_right diff (show 0<(2:ℝ)^m by positivity)
  linarith

theorem unique {H c : ℕ} {x y g : ℝ} (gp : 0<g) (a : Label H c x) (b : Label H c y)
    (xl : g<x) (xu : x<2*g) (yl : g<y) (yu : y<2*g) : x=y := by
  obtain ⟨i,j,one⟩:=a
  obtain ⟨k,l,two⟩:=b
  have eq : x*2^(j+k)=y*2^(l+i) := by
    apply mul_right_cancel₀ (show (3:ℝ)^H≠0 by positivity)
    calc _ = (x*(2^j*3^H))*2^k := by rw [pow_add];ring
         _ = (y*(2^l*3^H))*2^i := by rw [one,two];ring
         _ = _ := by rw [pow_add];ring
  rcases lt_trichotomy (j+k) (l+i) with lt|e|gt
  · exact False.elim (incompatible gp xu yl lt eq)
  · rw [e] at eq;exact mul_right_cancel₀ (by positivity) eq
  · exact False.elim (incompatible gp yu xl gt eq.symm)

theorem hole (H : ℕ) : ∃t : Fin (2*H+4),¬∃c : Fin (2*H+3),∃r : ℝ,
    Label H c r ∧ (base H t:ℝ)<r ∧ r<(base H t:ℝ)+16 := by
  classical
  by_contra! all
  choose c r lab low high using all
  obtain ⟨t,u,ne,e⟩:=Fintype.exists_ne_map_eq_of_card_lt c (by simp)
  have scale_pos : 0<(scale H:ℝ) := by unfold scale;positivity
  have inr (v : Fin (2*H+4)) : (scale H:ℝ)<r v ∧ r v<2*(scale H:ℝ) := by
    have vlt:=v.isLt
    have left : scale H ≤ base H v := by unfold base;omega
    have right : base H v+16 ≤ 2*scale H := by unfold base scale;omega
    have l : (scale H:ℝ) ≤ (base H v:ℝ) := by exact_mod_cast left
    have h : (base H v:ℝ)+16 ≤ 2*(scale H:ℝ) := by exact_mod_cast right
    exact ⟨l.trans_lt (low v),(high v).trans_le h⟩
  have rt : Label H (c u) (r t) := by rw [←e];exact lab t
  have eq := unique scale_pos rt (lab u) (inr t).1 (inr t).2 (inr u).1 (inr u).2
  have order (v w : Fin (2*H+4)) (lt : v<w) : r v<r w := by
    have low' : base H v+16 ≤ base H w := by unfold base;have h:v.val<w.val:=lt;omega
    have cast : (base H v:ℝ)+16 ≤ (base H w:ℝ) := by exact_mod_cast low'
    exact (high v).trans (cast.trans_lt (low w))
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact (order t u lt).ne eq
  · exact (order u t gt).ne eq.symm

theorem label {H i j a b : ℕ} (cross : Bool) (ha : a ≤ i) (hi : i ≤ H) (hb : b ≤ j) (hj : j ≤ H) :
    ∃c : Fin (2*H+3),Label H c ((2^i*3^(b+trits cross):ℝ)/(2^j*3^a)) := by
  let n:=b+trits cross+(H-a)
  have tr : trits cross ≤ 2 := by cases cross <;> decide
  have nlt : n<2*H+3 := by dsimp [n];omega
  refine ⟨⟨n,nlt⟩,i,j,?_⟩
  have h : a+(H-a)=H := by omega
  have sq : (3:ℝ)^H=3^a*3^(H-a) := by rw [←pow_add,h]
  change _ = 2^i*3^(b+trits cross+(H-a))
  rw [sq,pow_add 3 (b+trits cross)]
  field_simp
#print axioms hole
#print axioms label
end
end CollatzConjecture.WalletIntegerPriceHole

namespace CollatzConjecture.WalletIntegerPriceObstruction
open WalletPhysicalSlopeGap (near trits corner)
open WalletIntegerPriceHole (scale base hole label)
local notation "T" => shortcutStep

theorem obstruction (H : ℕ) : ∃G, scale H+4 ≤ G ∧ G+12 ≤ 2*scale H ∧ G%16=4 ∧
    ∀(B D i j : ℕ) (cross : Bool),0<D → i ≤ H → j ≤ H → G*D<B →
      (scale H-1)*B ≤ scale H*G*D → T^[i] B=T^[j] (corner cross D) →
      2*D ≤ 6^H ∧ B ≤ scale H*6^H := by
  obtain ⟨t,out⟩:=hole H
  let g:=scale H
  let G:=base H t+4
  have gl : g+4 ≤ G := by dsimp [G,g,base];omega
  have gu : G+12 ≤ 2*g := by dsimp [G,g,base,scale];have cap:=t.isLt;omega
  have gp : 3 ≤ g := by dsimp [g,scale];omega
  refine ⟨G,gl,gu,?_,?_⟩
  · dsimp [G,base,scale];omega
  intro B D i j cross dp ic jc price cost contact
  have ub : g*G ≤ (g-1)*(G+3) := by
    have e : g*G=(g-1)*G+G := by
      calc _ = ((g-1)+1)*G := by rw [Nat.sub_add_cancel (show 1≤g by omega)]
           _ = _ := by ring
    rw [e,Nat.mul_add (g-1) G 3];omega
  change (g-1)*B ≤ g*G*D at cost
  have up : B ≤ (G+3)*D := by
    have bound:=cost.trans (Nat.mul_le_mul_right D ub)
    rw [Nat.mul_assoc] at bound
    exact Nat.le_of_mul_le_mul_left bound (by omega)
  have cap : 2*D ≤ 6^H := by
    by_contra! beyond
    obtain ⟨a,ai,b,bj,close⟩:=near cross dp ic jc contact
    let R:ℝ:=(2^i*3^(b+trits cross))/(2^j*3^a)
    obtain ⟨c,lab⟩:=label cross ai ic bj jc
    change |(B:ℝ)/D-R| ≤ 2*6^H/D at close
    have dreal : 0<(D:ℝ) := by exact_mod_cast dp
    have ebb : (6:ℝ)^H<2*D := by exact_mod_cast beyond
    have small : (2:ℝ)*6^H/D<4 := by apply (div_lt_iff₀ dreal).mpr;linarith
    have low : (G:ℝ)<B/D := (lt_div_iff₀ dreal).mpr (by exact_mod_cast price)
    have high : (B:ℝ)/D ≤ (G:ℝ)+3 := (div_le_iff₀ dreal).mpr (by exact_mod_cast up)
    have centre : (G:ℝ)=(base H t:ℝ)+4 := by dsimp [G];push_cast;rfl
    obtain ⟨minus,plus⟩:=abs_le.mp close
    exact out ⟨c,R,lab,by linarith,by linarith⟩
  refine ⟨cap,?_⟩
  change B ≤ g*6^H
  calc B ≤ (G+3)*D := up
       _ ≤ (2*g)*D := Nat.mul_le_mul_right D (by omega)
       _ = g*(2*D) := by ring
       _ ≤ _ := Nat.mul_le_mul_left g cap
#print axioms obstruction
end CollatzConjecture.WalletIntegerPriceObstruction
