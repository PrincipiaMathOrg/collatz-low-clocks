import Collatz.Ledger.MixedResiduesMore
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace CollatzConjecture.HeavyLockSignedTrace
open Function

def ctrl (c : ℤ) : ℤ := if c%2=0 then c/2 else (3*c+729)/2
def gain (c : ℤ) : ℤ := if c%2=0 then 1 else 3
def prod (c : ℤ) : ℕ → ℤ
  | 0 => 1
  | j+1 => prod (ctrl c) j * gain c

theorem step {n : ℕ} {c v : ℤ} (eq : 729*(n:ℤ)=c+2*v) :
    729*((shortcutStep n:ℕ):ℤ)=ctrl c+gain c*v := by
  by_cases even : Even n
  · obtain ⟨y,rfl⟩:=even
    have p : c%2=0 := by omega
    rw [shortcutStep,ite_eq_left ⟨y,rfl⟩,ctrl,ite_eq_left p,gain,ite_eq_left p]
    omega
  · have p : c%2≠0 := by rw [Nat.even_iff] at even;omega
    rw [shortcutStep,ite_eq_right even,ctrl,ite_eq_right p,gain,ite_eq_right p]
    rw [Nat.even_iff] at even
    omega

theorem trace {n j : ℕ} {c v : ℤ} (eq : 729*(n:ℤ)=c+(2:ℤ)^j*v) :
    729*((shortcutStep^[j] n:ℕ):ℤ)=ctrl^[j] c+prod c j*v := by
  induction j generalizing n c v with
  | zero => simpa [prod] using eq
  | succ j ih =>
    have h : 729*(n:ℤ)=c+2*(2^j*v) := by
      rw [eq,pow_succ]; ring
    have h2 : 729*((shortcutStep n:ℕ):ℤ)=ctrl c+2^j*(gain c*v) := by
      rw [step h]; ring
    rw [iterate_succ_apply,iterate_succ_apply,ih h2,prod]; ring

#print axioms trace
end CollatzConjecture.HeavyLockSignedTrace


namespace CollatzConjecture.HeavyLockUpperRectangle
open Function HeavyLockSignedTrace
abbrev Row := ℤ × ℚ
def turn (x : Row) : Row := (ctrl x.1,x.2*(gain x.1:ℤ)/2)
def val (x : Row) (e : ℚ) := (x.1:ℚ)+x.2*e
def le (x y : Row) : Prop := x.1=y.1 ∧ x.2≤y.2
instance (x y : Row) : Decidable (le x y) := by unfold le;infer_instance

private theorem positive (x : ℤ) : (0:ℚ) ≤ (gain x:ℤ) := by unfold gain;split <;> norm_num
theorem mono {x y : Row} (h : le x y) : le (turn x) (turn y) := by
  obtain ⟨eq,sl⟩:=h
  refine ⟨congrArg ctrl eq,?_⟩
  change x.2*(gain x.1:ℤ)/2 ≤ y.2*(gain y.1:ℤ)/2
  rw [eq];exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right sl (positive _)) (by norm_num)
theorem ordered {x y : Row} (h : le x y) {E : ℚ} (zero : 0≤E) : val x E≤val y E := by
  unfold val;rw [h.1]; linarith [mul_le_mul_of_nonneg_right h.2 zero]
theorem comp {x y z : Row} (h : le x y) (k : le y z) : le x z := ⟨h.1.trans k.1,h.2.trans k.2⟩

private theorem eval_run (j : ℕ) (x : Row) :
    turn^[j] x=(ctrl^[j] x.1,(prod x.1 j:ℚ)*x.2/2^j) := by
  induction j generalizing x with
  | zero => simp [prod]
  | succ j ih =>
    rw [iterate_succ_apply,ih,iterate_succ_apply,prod]
    apply Prod.ext
    · rfl
    · change (prod (ctrl x.1) j:ℚ)*(x.2*(gain x.1:ℤ)/2)/2^j =
        ((prod (ctrl x.1) j*gain x.1:ℤ):ℚ)*x.2/2^(j+1)
      push_cast;rw [pow_succ];ring

theorem physical {n j E g : ℕ} {c : ℤ} (base : 729*(n:ℤ)=c+64*(g:ℤ)*E)
    (lift : 2^j ∣ 64*E) :
    val (turn^[j] (c,(64*g:ℕ))) E=729*((shortcutStep^[j] n:ℕ):ℚ) := by
  obtain ⟨w,hw⟩:=lift
  have ei : (64:ℤ)*E=(2:ℤ)^j*w := by exact_mod_cast hw
  have eq : 729*(n:ℤ)=c+(2:ℤ)^j*((g:ℤ)*w) := by rw [base];linear_combination (g:ℤ)*ei
  have tr := trace eq
  have hwq : (64:ℚ)*E=(2:ℚ)^j*w := by exact_mod_cast hw
  have htr : (729:ℚ)*((shortcutStep^[j] n:ℕ):ℚ)=(ctrl^[j] c:ℤ)+(prod c j:ℤ)*((g:ℚ)*w) := by exact_mod_cast tr
  rw [eval_run,val,htr]
  simp only [Nat.cast_mul,Nat.cast_ofNat]
  change (ctrl^[j] c:ℤ)+(prod c j:ℚ)*(64*g)/2^j*E=_
  field_simp
  linear_combination (prod c j:ℚ)*(g:ℚ)*hwq

def run : ℕ → Row → Row
  | 0,x => x
  | j+1,x => run j (turn x)
private theorem run_eq (j : ℕ) (x : Row) : run j x=turn^[j] x := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => exact ih _
def outputs (x : Row) (start len : ℕ) := (List.range len).map (fun i=>run (start+i) x)
theorem listed {x : Row} {start j len : ℕ} (h : j<len) :
    turn^[start+j] x∈outputs x start len :=
  List.mem_map.mpr ⟨j,List.mem_range.mpr h,run_eq _ _⟩

def fit (up : Bool) (x y : Row) := if up then le x y else le y x
instance (up : Bool) (x y : Row) : Decidable (fit up x y) := by unfold fit;split <;> infer_instance
private theorem stable {x y z : Row} {up : Bool} (h : fit up x y) (k : fit up (turn y) z) :
    fit up (turn x) z := by
  cases up with
  | false => exact comp k (mono h)
  | true => exact comp (mono h) k

def closed (up : Bool) (rows : List Row) :=
  rows.all (fun x=>rows.any (fun y=>decide (fit up (turn x) y)))
private theorem later {x : Row} {up : Bool} {j : ℕ} {rows : List Row}
    (first : ∃ y∈rows,fit up x y) (ok : closed up rows=true) : ∃ y∈rows,fit up (turn^[j] x) y := by
  induction j with
  | zero => exact first
  | succ j ih =>
    obtain ⟨y,mem,hy⟩:=ih
    obtain ⟨z,m,hz⟩:=List.any_eq_true.mp ((List.all_eq_true.mp ok) y mem)
    rw [iterate_succ_apply']
    exact ⟨z,m,stable hy (of_decide_eq_true hz)⟩

def firstL : Row := (-382,64)
def firstR : Row := (-4167,576)
def earlyL := outputs firstL 0 18
def earlyR := outputs firstR 0 10
def lateL := outputs firstL 18 2
def lateR := outputs firstR 10 3

theorem classify (x : Row) (cut len j : ℕ) (up : Bool) (nonzero : 0<len)
    (ok : closed up (outputs x cut len)=true) :
    turn^[j] x∈outputs x 0 cut ∨ ∃ y∈outputs x cut len,fit up (turn^[j] x) y := by
  by_cases h : j<cut
  · exact Or.inl (by simpa using (listed (x:=x) (start:=0) h))
  right
  obtain ⟨v,rfl⟩:=Nat.exists_eq_add_of_le (by omega : cut≤j)
  rw [show cut+v=v+cut by omega,iterate_add_apply]
  apply later (up:=up) _ ok
  refine ⟨turn^[cut] x,by simpa using (listed (x:=x) (start:=cut) (j:=0) nonzero),?_⟩
  cases up <;> simp [fit,le]

def less (x y : Row) : Prop := x.2≤y.2 ∧ val x 940<val y 940
instance (x y : Row) : Decidable (less x y) := by unfold less;infer_instance
private theorem growing {x y : Row} (p : less x y) {E : ℚ} (h : 940≤E) : val x E<val y E := by
  obtain ⟨s,b⟩:=p
  unfold val at *
  nlinarith [mul_nonneg (sub_nonneg.mpr s) (sub_nonneg.mpr h)]

def pairwise (p : Row → Row → Bool) (l r : List Row) := l.all (fun x=>r.all (p x))
theorem extract {p : Row→Row→Bool} {l r : List Row} (ok : pairwise p l r=true)
    {x y : Row} (mx : x∈l) (my : y∈r) : p x y=true := (List.all_eq_true.mp ((List.all_eq_true.mp ok) x mx)) y my
private def ltB (x y : Row) := decide (less x y)
private theorem ee : pairwise (fun x y=>ltB x y || ltB y x) earlyL earlyR=true := by decide +kernel
private theorem el : pairwise ltB earlyL lateR=true := by decide +kernel
private theorem le_ : pairwise ltB lateL earlyR=true := by decide +kernel
private theorem ll : pairwise ltB lateL lateR=true := by decide +kernel
private theorem lc : closed true lateL=true := by decide +kernel
private theorem rc : closed false lateR=true := by decide +kernel

theorem separate (j k : ℕ) {E : ℚ} (large : 940≤E) : val (turn^[j] firstL) E≠val (turn^[k] firstR) E := by
  have zero : 0≤E := by linarith
  rcases classify firstL 18 2 j true (by decide) lc with a|⟨x,ax,bx⟩
  · rcases classify firstR 10 3 k false (by decide) rc with b|⟨y,ay,byy⟩
    · rcases Bool.or_eq_true_iff.mp (extract ee a b) with p|p
      · exact ne_of_lt (growing (of_decide_eq_true p) large)
      · exact ne_of_gt (growing (of_decide_eq_true p) large)
    · exact ne_of_lt ((growing (of_decide_eq_true (extract el a ay)) large).trans_le (ordered byy zero))
  · rcases classify firstR 10 3 k false (by decide) rc with b|⟨y,ay,byy⟩
    · exact ne_of_lt ((ordered bx zero).trans_lt (growing (of_decide_eq_true (extract le_ ax b)) large))
    · exact ne_of_lt ((ordered bx zero).trans_lt ((growing (of_decide_eq_true (extract ll ax ay)) large).trans_le (ordered byy zero)))

theorem divides {H j E : ℕ} (d : 2^H∣E) (h : j≤H+6) : 2^j∣64*E := by
  obtain ⟨w,rfl⟩:=d
  obtain ⟨s,eq⟩:=Nat.exists_eq_add_of_le h
  refine ⟨2^s*w,?_⟩
  calc
    64*(2^H*w) = 2^(H+6)*w := by rw [pow_add];ring
    _ = 2^j*(2^s*w) := by rw [eq,pow_add];ring

theorem upper {q H j k : ℕ} (lock : 2^H ∣ 940+6561*q) (hj : j≤H+6) (hk : k≤H+6) :
    shortcutStep^[j] (82+576*q)≠shortcutStep^[k] (9*(82+576*q)-1) := by
  intro equal
  have a := physical (n:=82+576*q) (g:=1) (c:= -382) (by push_cast;ring) (divides lock hj)
  have b := physical (n:=9*(82+576*q)-1) (g:=9) (c:= -4167)
    (by rw [Nat.cast_sub (by omega : 1≤9*(82+576*q))];push_cast;ring) (divides lock hk)
  apply separate j k (E:=((940+6561*q:ℕ):ℚ)) (by exact_mod_cast (by omega : 940≤940+6561*q))
  change val (turn^[j] (-382,((64*1:ℕ):ℚ))) _=val (turn^[k] (-4167,((64*9:ℕ):ℚ))) _
  rw [a,b,equal]

#print axioms upper
end CollatzConjecture.HeavyLockUpperRectangle


namespace CollatzConjecture.HeavyLockLowerRectangle
open Function HeavyLockSignedTrace HeavyLockUpperRectangle
set_option maxRecDepth 65000
set_option maxHeartbeats 18000000

def lroot : Row := (-4734,576)
def rroot : Row := (-43335,5184)
def L (j : ℕ) := turn^[j] lroot
def R (k : ℕ) := turn^[k] rroot
def lo (i n : ℕ) := outputs lroot i n
def hi (i n : ℕ) := outputs rroot i n
def smaller (e : ℚ) (x y : Row) : Prop := x.2≤y.2 ∧ val x e<val y e
instance (e : ℚ) (x y : Row) : Decidable (smaller e x y) := by unfold smaller;infer_instance
private theorem strict {x y : Row} {E e : ℚ} (p : smaller e x y) (h : e≤E) : val x E<val y E := by
  obtain ⟨sl,b⟩:=p
  unfold val at *
  nlinarith [mul_nonneg (sub_nonneg.mpr sl) (sub_nonneg.mpr h)]

def finiteB (x y : Row) := decide (val x 112 ≠ val y 112 ∧ (smaller 841 x y ∨ smaller 841 y x))
private theorem nonmeet {x y : Row} {q : ℕ} (p : finiteB x y=true) :
    val x (112+729*q)≠val y (112+729*q) := by
  obtain ⟨base,order⟩:=of_decide_eq_true p
  cases q with
  | zero => simpa using base
  | succ q =>
    have h : (841:ℚ) ≤ 112+729*(q+1:ℕ) := by push_cast; linarith [Nat.cast_nonneg (α:=ℚ) q]
    rcases order with a|a
    · exact ne_of_lt (strict a h)
    · exact ne_of_gt (strict a h)

private theorem finiteL : pairwise finiteB (lo 0 13) (hi 0 39)=true := by decide +kernel
private theorem finiteR : pairwise finiteB (lo 0 91) (hi 0 11)=true := by decide +kernel
private theorem farL : pairwise (fun x y=>decide (smaller 112 y x)) (lo 91 3) (hi 0 11)=true := by decide +kernel
private theorem farR : pairwise (fun x y=>decide (smaller 112 x y)) (lo 0 13) (hi 39 11)=true := by decide +kernel
private theorem stayL : closed false (lo 91 3)=true := by decide +kernel
private theorem stayR : closed false (hi 39 11)=true := by decide +kernel

private theorem short {q j k : ℕ} (early : j<13 ∨ k<11) :
    val (L j) (112+729*q)≠val (R k) (112+729*q) := by
  have e : (112:ℚ)≤112+729*q := by linarith [Nat.cast_nonneg (α:=ℚ) q]
  have z : (0:ℚ)≤112+729*q := by positivity
  rcases early with jl|kr
  · have a : L j∈lo 0 13 := by simpa [L,lo] using (listed (x:=lroot) (start:=0) jl)
    rcases classify rroot 39 11 k false (by decide) stayR with b|⟨y,byy,comp⟩
    · exact nonmeet (extract finiteL a b)
    · exact ne_of_lt ((strict (of_decide_eq_true (extract farR a byy)) e).trans_le (ordered comp z))
  · have b : R k∈hi 0 11 := by simpa [R,hi] using (listed (x:=rroot) (start:=0) kr)
    rcases classify lroot 91 3 j false (by decide) stayL with a|⟨x,ax,comp⟩
    · exact nonmeet (extract finiteR a b)
    · exact ne_of_gt ((strict (of_decide_eq_true (extract farL ax b)) e).trans_le (ordered comp z))

private theorem add_prod (c : ℤ) (i j : ℕ) :
    prod c (i+j)=prod c i*prod (ctrl^[i] c) j := by
  induction i generalizing c with
  | zero => simp [prod]
  | succ i ih =>
    rw [Nat.succ_add,prod,ih,prod,iterate_succ_apply];ring

def controlsL : List ℤ := [-3645,-5103,-7290]
def controlsR : List ℤ := [-12393,-18225,-26973,-40095,-59778,-29889,-44469,-66339,-99144,-49572,-24786]
def fixed (s : List ℤ) := s.all (fun x=>s.contains (ctrl x))
private theorem contains_after {s : List ℤ} {c : ℤ} {j : ℕ} (mem : c∈s) (stable : fixed s=true) :
    ctrl^[j] c∈s := by
  induction j with
  | zero => exact mem
  | succ j ih =>
    rw [iterate_succ_apply']
    simpa using (List.all_eq_true.mp stable) _ ih

private theorem residue {n g j E cut : ℕ} {c : ℤ} {states : List ℤ}
    (base : 729*(n:ℤ)=c+64*(g:ℤ)*E) (lift : 2^j∣64*E)
    (prefixMem : ctrl^[cut] c∈states) (stable : fixed states=true)
    (d : (177147:ℤ) ∣ prod c cut*g) (h : cut≤j) :
    ∃ z∈states,(729*((shortcutStep^[j] n:ℕ):ℤ))%177147=z%177147 := by
  obtain ⟨w,hw⟩:=lift
  have ei : (64:ℤ)*E=(2:ℤ)^j*w := by exact_mod_cast hw
  have eq : 729*(n:ℤ)=c+(2:ℤ)^j*((g:ℤ)*w) := by rw [base]; linear_combination (g:ℤ)*ei
  have tr := trace eq
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le h
  have mem : ctrl^[cut+k] c∈states := by
    rw [Nat.add_comm,iterate_add_apply]
    exact contains_after prefixMem stable
  obtain ⟨u,hu⟩:=d
  refine ⟨_,mem,?_⟩
  have scale : prod c (cut+k)*((g:ℤ)*w)=177147*(u*prod (ctrl^[cut] c) k*w) := by
    rw [add_prod]; linear_combination w*prod (ctrl^[cut] c) k*hu
  rw [tr,scale,Int.add_emod];simp

private theorem tails : controlsL.all (fun x=>controlsR.all (fun y=>decide (x%177147≠y%177147)))=true := by decide +kernel

theorem lower {q H j k : ℕ} (lock : 2^H ∣ 112+729*q) (hj : j≤H+6) (hk : k≤H+6) :
    shortcutStep^[j] (82+576*q)≠shortcutStep^[k] (9*(82+576*q)-1) := by
  have hL : 729*((82+576*q:ℕ):ℤ)=(-4734:ℤ)+64*9*(112+729*q:ℕ) := by push_cast;ring
  have hR : 729*((9*(82+576*q)-1:ℕ):ℤ)=(-43335:ℤ)+64*81*(112+729*q:ℕ) := by
    rw [Nat.cast_sub (by omega : 1≤9*(82+576*q))];push_cast;ring
  intro eq
  by_cases early : j<13 ∨ k<11
  · have a := physical (g:=9) hL (divides lock hj)
    have b := physical (g:=81) hR (divides lock hk)
    apply short (q:=q) early
    change val (turn^[j] (-4734,((64*9:ℕ):ℚ))) _ = val (turn^[k] (-43335,((64*81:ℕ):ℚ))) _
    push_cast at a b
    exact a.trans (by rw [eq];exact b.symm)
  · obtain ⟨x,mx,ax⟩:=residue (g:=9) hL (divides lock hj)
      (by decide +kernel : ctrl^[13] (-4734)∈controlsL) (by decide +kernel) (by decide +kernel) (by omega)
    obtain ⟨y,my,ay⟩:=residue (g:=81) hR (divides lock hk)
      (by decide +kernel : ctrl^[11] (-43335)∈controlsR) (by decide +kernel) (by decide +kernel) (by omega)
    exact (of_decide_eq_true ((List.all_eq_true.mp ((List.all_eq_true.mp tails) x mx)) y my)) (ax.symm.trans (eq ▸ ay))

#print axioms lower
end CollatzConjecture.HeavyLockLowerRectangle
