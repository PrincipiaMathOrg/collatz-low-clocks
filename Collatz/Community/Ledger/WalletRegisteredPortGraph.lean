import Collatz.Community.Ledger.WalletNarrowDonorNeighborhood
import Collatz.Community.Ledger.WalletFivePoleLimit
namespace CollatzConjecture.WalletNarrowPortRadius
open WalletPhysicalSlopeGap (corner trits shift)
local notation "T" => shortcutStep
def grade (u : Bool) (i x : ℕ) := shortcutOddCount i (corner u x)+trits u

theorem window (u : Bool) (i x : ℕ) (pos : 0<x) :
    let A:=3^(grade u i x)
    A*x≤2^i*T^[i] (corner u x)+A ∧ 2^i*T^[i] (corner u x)≤A*(x+2^i) := by
  intro A
  let o:=shortcutOddCount i (corner u x)
  obtain ⟨e,eq,ec⟩:=WalletRegularScalar.exact_overhead i (corner u x)
  rw [shortcutSlope_eq_three_pow] at eq ec
  change 2^i*T^[i] (corner u x)=3^o*corner u x+e at eq
  change e+2^i≤2^(i-o)*3^o at ec
  have base : corner u x+shift u=3^(trits u)*x := by cases u <;> simp [corner,shift,trits] <;> omega
  have one : shift u≤1 := by cases u <;> decide
  have size : 3^o≤A := Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)
  have tiny : 3^o*shift u≤A := (Nat.mul_le_mul_left (3^o) one).trans (by simpa using size)
  have error : e≤2^i*A := (Nat.le_add_right e (2^i)).trans
    (ec.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.sub_le i o)) size))
  have identity : A*x=3^o*corner u x+3^o*shift u := by
    dsimp [A,grade,o];rw [pow_add,Nat.mul_assoc,←Nat.mul_add,base]
  constructor
  · rw [identity,eq];omega
  · rw [Nat.mul_add,identity,eq,Nat.mul_comm A (2^i)];omega

theorem internal {X Y i j H : ℕ} (u v : Bool) (xp : 0<X) (yp : 2000*6^H<Y)
    (cap : H≤83) (ic : i≤H) (jc : j≤H)
    (l : 999*Y≤1000*X) (h : 999*X≤1000*Y) (hit : T^[i] (corner u X)=T^[j] (corner v Y)) :
    i=j ∧ X≤Y+(2^H+1) ∧ Y≤X+(2^H+1) := by
  obtain ⟨r,g⟩:=WalletNarrowDonorNeighborhood.actual u v xp yp cap ic jc l h hit
  subst j
  change grade v i Y=grade u i X at g
  obtain ⟨xl,xh⟩:=window u i X xp
  obtain ⟨yl,yh⟩:=window v i Y (by omega)
  rw [g] at yl yh
  rw [hit] at xl xh
  let A:=3^(grade u i X)
  have p : 0<A:=by dsimp [A];positivity
  have pow_le : 2^i≤2^H:=Nat.pow_le_pow_right (by decide) ic
  constructor
  · rfl
  constructor
  · apply Nat.le_of_mul_le_mul_left (c:=A) _ p
    calc _ ≤ 2^i*T^[i] (corner v Y)+A := xl
         _ ≤ A*(Y+2^i)+A := Nat.add_le_add_right yh _
         _ = A*(Y+(2^i+1)) := by ring
         _ ≤ _ := Nat.mul_le_mul_left A (by omega)
  · apply Nat.le_of_mul_le_mul_left (c:=A) _ p
    calc _ ≤ 2^i*T^[i] (corner v Y)+A := yl
         _ ≤ A*(X+2^i)+A := Nat.add_le_add_right xh _
         _ = A*(X+(2^i+1)) := by ring
         _ ≤ _ := Nat.mul_le_mul_left A (by omega)
theorem root {B D i j H : ℕ} (u v : Bool) (bp : 0<B) (dp : 1998*6^H<D)
    (cap : H≤83) (ic : i≤H) (jc : j≤H) (lo : 5*D≤B) (hi : 999*B≤5000*D)
    (hit : T^[i] (corner u B)=T^[j] (corner v D)) :
    2^69*B≤3^45*(D+(2^H+1)) ∧ 3^45*D≤2^69*B+3^45*(2^H+1) := by
  obtain ⟨clock,mag⟩:=WalletFivePoleLimit.actual u v bp dp cap ic jc lo hi hit
  change grade v j D=grade u i B+45 at mag
  have dy : 2^j=2^69*2^i := by rw [clock,pow_add,Nat.mul_comm]
  obtain ⟨bl,bh⟩:=window u i B bp
  obtain ⟨dl,dh⟩:=window v j D (by omega)
  rw [mag,pow_add] at dl dh
  let A:=3^(grade u i B)
  have p : 0<A:=by dsimp [A];positivity
  have bound : (2:ℕ)^69≤3^45 := by decide
  have cl : (2:ℕ)^j≤2^H:=Nat.pow_le_pow_right (by decide) jc
  have ci : (2:ℕ)^i≤2^H:=Nat.pow_le_pow_right (by decide) ic
  have contact : 2^69*(2^i*T^[i] (corner u B))=2^j*T^[j] (corner v D) := by rw [hit,dy,Nat.mul_assoc]
  change A*B≤_+A at bl
  change _≤A*(B+2^i) at bh
  change (A*3^45)*D≤_+(A*3^45) at dl
  change _≤(A*3^45)*(D+2^j) at dh
  constructor
  · apply Nat.le_of_mul_le_mul_left (c:=A) _ p
    calc _ = 2^69*(A*B) := by ring
         _ ≤ 2^69*(2^i*T^[i] (corner u B)+A) := Nat.mul_le_mul_left _ bl
         _ = 2^j*T^[j] (corner v D)+A*2^69 := by rw [Nat.mul_add,contact,Nat.mul_comm (2^69) A]
         _ ≤ (A*3^45)*(D+2^H)+A*3^45 :=
           Nat.add_le_add (dh.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left cl D))) (Nat.mul_le_mul_left _ bound)
         _ = _ := by ring
  · apply Nat.le_of_mul_le_mul_left (c:=A) _ p
    calc _ = (A*3^45)*D := by ring
         _ ≤ 2^j*T^[j] (corner v D)+(A*3^45) := dl
         _ ≤ 2^69*(A*(B+2^i))+A*3^45 := by rw [←contact];exact Nat.add_le_add_right (Nat.mul_le_mul_left _ bh) _
         _ = A*(2^69*B)+(A*(2^69*2^i)+A*3^45) := by ring
         _ ≤ A*(2^69*B)+(A*(3^45*2^H)+A*3^45) :=
           Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left A (Nat.mul_le_mul bound ci)) _) _
         _ = _ := by ring
#print axioms root
#print axioms window
#print axioms internal
end CollatzConjecture.WalletNarrowPortRadius
namespace CollatzConjecture.WalletExtremalParityBias
local notation "T" => shortcutStep

private theorem lower (d x : ℕ) :
    ∃e,2^d*T^[d] x=shortcutSlope d x*x+e ∧ shortcutSlope d x≤e+2^shortcutOddCount d x := by
  induction d generalizing x with
  | zero => exact ⟨0,by simp [shortcutSlope],by simp [shortcutSlope,shortcutOddCount]⟩
  | succ d ih =>
    obtain ⟨e,eq,b⟩:=ih (T x)
    let a:=shortcutSlope d (T x);let o:=shortcutOddCount d (T x)
    change a≤e+2^o at b
    by_cases even : Even x
    · have h:2*T x=x:=by unfold shortcutStep;rw [ite_eq_left even];rw [Nat.even_iff] at even;omega
      refine ⟨2*e,?_,?_⟩
      · rw [pow_succ',Function.iterate_succ_apply,shortcutSlope,ite_eq_left even,one_mul,Nat.mul_assoc,eq]
        change 2*(a*T x+e)=a*x+2*e
        calc _=a*(2*T x)+2*e:=by ring
             _=_:=by rw [h]
      · simp only [shortcutOddCount,shortcutSlope,ite_eq_left even,one_mul,Nat.add_zero]
        change a≤2*e+2^o;omega
    · have h:2*T x=3*x+1:=by unfold shortcutStep;rw [ite_eq_right even];rw [Nat.even_iff] at even;omega
      refine ⟨a+2*e,?_,?_⟩
      · rw [pow_succ',Function.iterate_succ_apply,shortcutSlope,ite_eq_right even,Nat.mul_assoc,eq]
        change 2*(a*T x+e)=3*a*x+(a+2*e)
        calc _=a*(2*T x)+2*e:=by ring
             _=_:=by rw [h];ring
      · simp only [shortcutOddCount,shortcutSlope,ite_eq_right even]
        change 3*a≤a+2*e+2^(o+1);rw [pow_succ];omega

theorem extrema (h x : ℕ) :
    let r:=shortcutOddCount h x
    ∃e,2^h*T^[h] x=3^r*x+e ∧ 3^r-2^r≤e ∧ e≤2^(h-r)*(3^r-2^r) := by
  intro r
  obtain ⟨e,eq,lo⟩:=lower h x
  obtain ⟨f,eq',hi⟩:=WalletRegularScalar.exact_overhead h x
  rw [shortcutSlope_eq_three_pow] at eq lo eq' hi
  change 2^h*T^[h] x=3^r*x+e at eq
  change 2^h*T^[h] x=3^r*x+f at eq'
  change 3^r≤e+2^r at lo
  change f+2^h≤2^(h-r)*3^r at hi
  have : f=e:=by omega
  subst f
  refine ⟨e,eq,by omega,?_⟩
  rw [Nat.mul_sub]
  have prod : (2:ℕ)^(h-r)*2^r=2^h := by rw [←pow_add,Nat.sub_add_cancel (shortcutOddCount_le ..)]
  rw [prod];omega

theorem afterPrefix (d h x : ℕ) :
    let o:=shortcutOddCount d x;let r:=shortcutOddCount h (T^[d] x)
    ∃ e f : ℕ, 2^d*T^[d] x=3^o*x+e ∧ 2^(d+h)*T^[d+h] x=3^(o+r)*x+f ∧
      3^r*e+2^d*(3^r-2^r)≤f ∧ f≤3^r*e+2^(d+h-r)*(3^r-2^r) := by
  intro o r
  obtain ⟨e,eq,_,_⟩:=extrema d x
  obtain ⟨b,eb,lo,hi⟩:=extrema h (T^[d] x)
  change 2^d*T^[d] x=3^o*x+e at eq
  change 2^h*T^[h] (T^[d] x)=3^r*(T^[d] x)+b at eb
  refine ⟨e,3^r*e+2^d*b,eq,?_,Nat.add_le_add_left (Nat.mul_le_mul_left _ lo) _,?_⟩
  · calc _=2^d*(2^h*T^[h] (T^[d] x)) := by rw [pow_add,Nat.add_comm d h,Function.iterate_add_apply];ring
         _=3^r*(2^d*T^[d] x)+2^d*b := by rw [eb];ring
         _=_ := by rw [eq,pow_add];ring
  · have le : r≤h := shortcutOddCount_le ..
    rw [show d+h-r=d+(h-r) by omega,pow_add,Nat.mul_assoc]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _
#print axioms extrema
#print axioms afterPrefix
end CollatzConjecture.WalletExtremalParityBias
namespace CollatzConjecture.WalletPortBlockCoordinates
open WalletPhysicalSlopeGap (corner trits)
local notation "T" => shortcutStep

theorem threshold (j x k : ℕ) : T^[j] x ≤ shortcutSlope j x*k ↔ x≤2^j*k := by
  induction j generalizing x k with
  | zero => simp [shortcutSlope]
  | succ j ih =>
    by_cases even : Even x
    · have h : 2*T x=x := by unfold shortcutStep;rw [ite_eq_left even];rw [Nat.even_iff] at even;omega
      rw [Function.iterate_succ_apply,shortcutSlope,ite_eq_left even,one_mul,ih,pow_succ']
      rw [Nat.mul_assoc];omega
    · have h : 2*T x=3*x+1 := by unfold shortcutStep;rw [ite_eq_right even];rw [Nat.even_iff] at even;omega
      rw [Function.iterate_succ_apply,shortcutSlope,ite_eq_right even,
        show 3*shortcutSlope j (T x)*k=shortcutSlope j (T x)*(3*k) by ring,ih,pow_succ']
      rw [show 2^j*(3*k)=3*(2^j*k) by ring,Nat.mul_assoc];omega

theorem arm_threshold (u : Bool) (j x k : ℕ) (xp : 0<x) :
    T^[j] (corner u x)≤3^(WalletNarrowPortRadius.grade u j x)*k ↔ x≤2^j*k := by
  unfold WalletNarrowPortRadius.grade;rw [pow_add,Nat.mul_assoc,←shortcutSlope_eq_three_pow,threshold]
  cases u
  · simp [trits,corner]
  · change 9*x-1≤2^j*(9*k) ↔ _
    rw [show 2^j*(9*k)=9*(2^j*k) by ring];omega

theorem div_of_threshold {x y a b : ℕ} (xp : 0<x) (yp : 0<y) (ap : 0<a) (bp : 0<b)
    (h : ∀ k,x≤a*k ↔ y≤b*k) : (x-1)/a=(y-1)/b := by
  have key (k : ℕ) : (x-1)/a<k ↔ (y-1)/b<k := by
    rw [Nat.div_lt_iff_lt_mul ap,Nat.div_lt_iff_lt_mul bp,Nat.mul_comm k a,Nat.mul_comm k b]
    have eq:=h k;omega
  have l:=key ((x-1)/a+1);have r:=key ((y-1)/b+1);omega

theorem coordinate (u : Bool) (j x : ℕ) (xp : 0<x) :
    (T^[j] (corner u x)-1)/3^(WalletNarrowPortRadius.grade u j x)=(x-1)/2^j := by
  have pos : 0<T^[j] (corner u x) := by
    have h:=arm_threshold u j x 0 xp;simp only [Nat.mul_zero,Nat.le_zero] at h;omega
  exact div_of_threshold pos xp (by positivity) (by positivity) (arm_threshold u j x · xp)

theorem contact {x y i j k : ℕ} (u v : Bool) (xp : 0<x) (yp : 0<y)
    (more : WalletNarrowPortRadius.grade v j y=WalletNarrowPortRadius.grade u i x+k) (eq : T^[i] (corner u x)=T^[j] (corner v y)) :
    (y-1)/2^j=(x-1)/(2^i*3^k) := by
  rw [←coordinate v j y yp,more,pow_add,←Nat.div_div_eq_div_mul,←eq,coordinate u i x xp,Nat.div_div_eq_div_mul]

theorem internal {X Y i j H : ℕ} (u v : Bool) (xp : 0<X) (yp : 2000*6^H<Y)
    (cap : H≤83) (ic : i≤H) (jc : j≤H) (l : 999*Y≤1000*X) (h : 999*X≤1000*Y)
    (hit : T^[i] (corner u X)=T^[j] (corner v Y)) : (X-1)/2^H=(Y-1)/2^H := by
  obtain ⟨r,g⟩:=WalletNarrowDonorNeighborhood.actual u v xp yp cap ic jc l h hit
  subst j
  have q:=contact (k:=0) u v xp (by omega) (by simpa [WalletNarrowPortRadius.grade] using g) hit
  simp only [pow_zero,Nat.mul_one] at q
  rw [show H=i+(H-i) by omega,pow_add,←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul,q]

theorem root {B D i j H : ℕ} (u v : Bool) (bp : 0<B) (dp : 1998*6^H<D)
    (cap : H≤83) (ic : i≤H) (jc : j≤H) (l : 5*D≤B) (h : 999*B≤5000*D)
    (hit : T^[i] (corner u B)=T^[j] (corner v D)) : (D-1)/2^H=(B-1)/(2^(H-69)*3^45) := by
  obtain ⟨r,g⟩:=WalletFivePoleLimit.actual u v bp dp cap ic jc l h hit
  have q:=contact u v bp (by omega) (by simpa [WalletNarrowPortRadius.grade] using g) hit
  rw [show H=j+(H-j) by omega,pow_add,←Nat.div_div_eq_div_mul,q,Nat.div_div_eq_div_mul]
  have ex : j+(H-j)-69=i+(H-j) := by omega
  rw [ex,pow_add];congr 1;ring
#print axioms coordinate
#print axioms contact
#print axioms internal
#print axioms root
end CollatzConjecture.WalletPortBlockCoordinates
namespace CollatzConjecture.WalletTernaryPortSuffix
open WalletPhysicalSlopeGap (corner trits)
open WalletPortBlockCoordinates (arm_threshold)
local notation "T" => shortcutStep

def tail (u : Bool) (H r : ℕ) := T^[H] (corner u r)-1

theorem suffix (u : Bool) (H r q : ℕ) (positive : 0<r) (cut : r≤2^H) :
    let g:=WalletNarrowPortRadius.grade u H r
    tail u H r<3^g ∧
      T^[H] (corner u (r+2^H*q))-1=3^g*q+tail u H r := by
  intro g
  have lim:=((arm_threshold u H r 1 positive).mpr (by simpa using cut))
  have pos : 0<T^[H] (corner u r) := by
    have h:=arm_threshold u H r 0 positive;simp only [Nat.mul_zero,Nat.le_zero] at h;omega
  change T^[H] (corner u r)≤3^g*1 at lim
  have eq:=WalletReceiptStep.dynamic u H r q positive
  change T^[H] (corner u (r+2^H*q))=T^[H] (corner u r)+3^g*q at eq
  unfold tail;omega

def Edge (H : ℕ) (eligible : ℕ→Prop) (x y : ℕ) : Prop :=
    ∃ d,eligible d ∧ ∃ u : Bool, x=T^[H] (corner u d)-1 ∧ y=T^[H] (corner (!u) d)-1

def selector (H B : ℕ) (eligible : ℕ→Prop) : Prop :=
    Relation.ReflTransGen (Edge H eligible) (T^[H] (corner false B)-1) (T^[H] (corner true B)-1)

private theorem labels {P : ℕ→Prop} (inv : ∀n,P n↔P (T n)) (j n : ℕ) : P n ↔ P (T^[j] n) := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply];exact (inv n).trans (ih _)

private theorem positiveValue (u : Bool) (H d : ℕ) (p : 0<d) :
    0<T^[H] (corner u d) := by
  have h:=arm_threshold u H d 0 p;simp only [Nat.mul_zero,Nat.le_zero] at h;omega

theorem pay {W : ℕ→ℕ} {P : ℕ→Prop} {H B : ℕ} {eligible : ℕ→Prop}
    (bp : 0<B) (inv : ∀n,P n↔P (T n)) (below : Row314CommonRank.Below W P B)
    (ready : ∀d,eligible d→0<d ∧ d%9=1 ∧ W d<W B) (ok : selector H B eligible) :
    ThreeLowPairRank.Q P B := by
  have nice (u : Bool) (d : ℕ) (p : 0<d) :
      P (corner u d) ↔ P ((T^[H] (corner u d)-1)+1) := by
    rw [Nat.sub_add_cancel (positiveValue u H d p)];exact labels inv H _
  have move {a b : ℕ} (edge : Edge H eligible a b) : P (a+1) ↔ P (b+1) := by
    obtain ⟨d,g,u,rfl,rfl⟩:=edge
    obtain ⟨dp,row,low⟩:=ready d g
    have pair:=below d dp row low
    have middle : P (corner u d) ↔ P (corner (!u) d) := by
      cases u
      · exact pair
      · exact pair.symm
    exact (nice u d dp).symm.trans (middle.trans (nice (!u) d dp))
  let X:=T^[H] (corner false B)-1;let Y:=T^[H] (corner true B)-1
  have transitive {a b : ℕ} (path : Relation.ReflTransGen (Edge H eligible) a b) : P (a+1) ↔ P (b+1) := by
    induction path with
    | refl => rfl
    | tail _ edge ih => exact ih.trans (move edge)
  exact (nice false B bp).trans ((transitive ok).trans (nice true B bp).symm)
#print axioms suffix
#print axioms pay
end CollatzConjecture.WalletTernaryPortSuffix
namespace CollatzConjecture.WalletElevenEndpoint
open WalletPhysicalSlopeGap (corner)
open WalletTernaryPortSuffix (selector Edge)
local notation "T" => shortcutStep
def buyer (t : ℕ) := 452530+497664*t
def first (t : ℕ) := 16759+18432*t
def second (t : ℕ) := 150841+165888*t

theorem buyer_false (t : ℕ) : T^[11] (corner false (buyer t))=5966+6561*t := by
  have eq : buyer t=452530+2^11*(243*t) := by unfold buyer;ring
  rw [eq,WalletReceiptStep.dynamic false 11 452530 _ (by decide)]
  have seed : T^[11] (corner false 452530)=5966 := by decide +kernel
  have grade : 3^(WalletReceiptExactRows.grade false 11 452530)=27 := by decide +kernel
  rw [seed,grade];ring

theorem buyer_true (t : ℕ) : T^[11] (corner true (buyer t))=483245+531441*t := by
  have eq : buyer t=452530+2^11*(243*t) := by unfold buyer;ring
  rw [eq,WalletReceiptStep.dynamic true 11 452530 _ (by decide)]
  have seed : T^[11] (corner true 452530)=483245 := by decide +kernel
  have grade : 3^(WalletReceiptExactRows.grade true 11 452530)=2187 := by decide +kernel
  rw [seed,grade];ring

theorem first_false (t : ℕ) : T^[11] (corner false (first t))=17900+19683*t := by
  have eq : first t=16759+2^11*(9*t) := by unfold first;ring
  rw [eq,WalletReceiptStep.dynamic false 11 16759 _ (by decide)]
  have seed : T^[11] (corner false 16759)=17900 := by decide +kernel
  have grade : 3^(WalletReceiptExactRows.grade false 11 16759)=2187 := by decide +kernel
  rw [seed,grade];ring

theorem first_true (t : ℕ) : T^[11] (corner true (first t))=5966+6561*t := by
  have eq : first t=16759+2^11*(9*t) := by unfold first;ring
  rw [eq,WalletReceiptStep.dynamic true 11 16759 _ (by decide)]
  have seed : T^[11] (corner true 16759)=5966 := by decide +kernel
  have grade : 3^(WalletReceiptExactRows.grade true 11 16759)=729 := by decide +kernel
  rw [seed,grade];ring

theorem second_false (t : ℕ) : T^[11] (corner false (second t))=483245+531441*t := by
  have eq : second t=150841+2^11*(81*t) := by unfold second;ring
  rw [eq,WalletReceiptStep.dynamic false 11 150841 _ (by decide)]
  have seed : T^[11] (corner false 150841)=483245 := by decide +kernel
  have grade : 3^(WalletReceiptExactRows.grade false 11 150841)=6561 := by decide +kernel
  rw [seed,grade];ring

theorem second_true (t : ℕ) : T^[11] (corner true (second t))=17900+19683*t := by
  have eq : second t=150841+2^11*(81*t) := by unfold second;ring
  rw [eq,WalletReceiptStep.dynamic true 11 150841 _ (by decide)]
  have seed : T^[11] (corner true 150841)=17900 := by decide +kernel
  have grade : 3^(WalletReceiptExactRows.grade true 11 150841)=243 := by decide +kernel
  rw [seed,grade];ring

theorem route (t : ℕ) : selector 11 (buyer t) (fun d => d<buyer t ∧ d%9=1) := by
  have a : Edge 11 (fun d => d<buyer t ∧ d%9=1)
      (T^[11] (corner false (buyer t))-1) (T^[11] (corner false (first t))-1) := by
    refine ⟨first t,?_,true,?_,rfl⟩
    · unfold first buyer;omega
    · rw [buyer_false,first_true]
  have b : Edge 11 (fun d => d<buyer t ∧ d%9=1)
      (T^[11] (corner false (first t))-1) (T^[11] (corner true (buyer t))-1) := by
    refine ⟨second t,?_,true,?_,?_⟩
    · unfold second buyer;omega
    · rw [first_false,second_true]
    · simp only [Bool.not_true,buyer_true,second_false]
  exact (Relation.ReflTransGen.single a).tail b
theorem physical (t : ℕ) : buyer t=82+288*(1571+1728*t) := by unfold buyer;ring
#print axioms route
#print axioms physical
end CollatzConjecture.WalletElevenEndpoint
