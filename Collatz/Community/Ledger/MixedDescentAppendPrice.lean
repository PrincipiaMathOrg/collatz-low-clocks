import Collatz.Community.Ledger.DeepTowerJumpTwo
import Collatz.Community.Ledger.OneFamilyComponentMinimum
import Collatz.Community.Ledger.TowerForkConstantCase

/-!
A bounded version of the existing level-two descent certificate. Each
paid comparison is read at its binary append address, where its price
is linear in the original descent target.
-/
namespace CollatzConjecture.MixedDescentAppendPrice

open Function
open TowerForkConstantCase (odd_shift)
open OneFamilyComponentMinimum (ComponentMin joined_step)

local notation "SameOrbit" => OneFamilyComponentMinimum.Joined

open private Aff F Move Tree Move.paidDown Tree.leaf Tree.two Tree.three atIndex oddEdge evenEdge freeJump
  parseMove next permitted aligns_sound residue residue_sound replay validLeaf
  validTree certificate from Collatz.Community.Ledger.DeepTowerJumpTwo

private def args (y : Aff) : Option Aff :=
  if y.1%4=0 ∧ y.2%4=3 then none
  else if y.1%9=0 ∧ y.2%9=0 then some (y.1/9,y.2/9)
  else if y.1%6=0 ∧ y.2%6=0 then some (y.1/6,y.2/6)
  else some (y.1/4,y.2/4)

private def fits (root u : Aff) : Bool :=
  decide (3*u.1≤128*root.1 ∧ 3*u.2≤128*root.2+19)

private def priceMove (root : Aff) (m : Move) (y : Aff) : Bool :=
  match m with
  | Move.paidDown => (args y).elim true (fits root)
  | _ => true

private def priceWord (root x : Aff) (word : List Char) : Bool :=
  match word with
  | [] => true
  | c::tail =>
    match parseMove c with
    | none => false
    | some m =>
      let y := next m x
      priceMove root m y && priceWord root y tail

private def priceTree (tr : Tree) (a b : ℕ) : Bool :=
  match tr with
  | Tree.leaf w => priceWord (a,b) (a,b) w.toList
  | Tree.two s t => priceTree s (2*a) b && priceTree t (2*a) (b+a)
  | Tree.three r s t =>
    priceTree r (3*a) b && priceTree s (3*a) (b+a) && priceTree t (3*a) (b+2*a)

private theorem fit_at {root u : Aff} (paid : fits root u=true) (t : ℕ) :
    3*atIndex u t≤128*atIndex root t+19 := by
  obtain ⟨sl,base⟩ := of_decide_eq_true paid
  have scaled := Nat.mul_le_mul_right t sl
  unfold atIndex
  calc
    3*(u.1*t+u.2) = (3*u.1)*t+3*u.2 := by ring
    _ ≤ (128*root.1)*t+(128*root.2+19) := Nat.add_le_add scaled base
    _ = 128*(root.1*t+root.2)+19 := by ring

private theorem div_index {y : Aff} {d : ℕ}
    (h : y.1%d=0 ∧ y.2%d=0) (t : ℕ) :
    atIndex y t=d*atIndex (y.1/d,y.2/d) t := by
  have a : d*(y.1/d)=y.1 := by
    have := Nat.mod_add_div y.1 d
    omega
  have b : d*(y.2/d)=y.2 := by
    have := Nat.mod_add_div y.2 d
    omega
  unfold atIndex
  calc y.1*t+y.2 = (d*(y.1/d))*t+d*(y.2/d) := by rw [a,b]
       _ = d*((y.1/d)*t+y.2/d) := by ring

private theorem binary_transfer {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {u d y : ℕ} (upos : 0<u) (eq : y=d*u)
    (ds : d=4 ∨ d=6 ∨ d=9) (gate : P (4*u-1) → P (8*u-1)) :
    F P y → F P (3*y) := by
  have label (r : ℕ) := OneFamilyComponentMinimum.label_iterate hp r
  rcases ds with rfl|rfl|rfl
  · intro lo
    have hi := gate (by simpa [F,eq] using lo)
    have h := label 1 (2^1*(4*u)-1)
    rw [odd_shift 1 (4*u) (by omega)] at h
    rw [show (2:ℕ)^1*(4*u)=8*u by ring,show (3:ℕ)^1=3 by decide] at h
    simpa [F,eq] using h.mp hi
  · intro lo
    have left := label 1 (2^1*(2*u)-1)
    rw [odd_shift 1 (2*u) (by omega)] at left
    have right := label 2 (2^2*(2*u)-1)
    rw [odd_shift 2 (2*u) (by omega)] at right
    rw [show (2:ℕ)^1*(2*u)=4*u by ring,show (3:ℕ)^1*(2*u)=6*u by ring] at left
    rw [show (2:ℕ)^2*(2*u)=8*u by ring,
      show (3:ℕ)^2*(2*u)=3*(6*u) by ring] at right
    simpa [F,eq] using right.mp (gate (left.mpr (by simpa [F,eq] using lo)))
  · intro lo
    have left := label 2 (2^2*u-1)
    rw [odd_shift 2 u upos] at left
    have right := label 3 (2^3*u-1)
    rw [odd_shift 3 u upos] at right
    norm_num at left
    rw [show (2:ℕ)^3=8 by decide,show (3:ℕ)^3*u=3*(9*u) by ring] at right
    simpa [F,eq] using right.mp (gate (left.mpr (by simpa [F,eq] using lo)))

private theorem paid_at {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {root y : Aff} {t : ℕ} (yp : 0<atIndex y t)
    (admitted : (y.1%4=0 ∧ y.2%4=3) ∨ (y.1%9=0 ∧ y.2%9=0) ∨
      (y.1%6=0 ∧ y.2%6=0) ∨ (y.1%4=0 ∧ y.2%4=0))
    (price : (args y).elim true (fits root)=true)
    (gate : ∀ u : ℕ, 0<u → 3*u≤128*atIndex root t+19 → P (4*u-1) → P (8*u-1)) :
    F P (atIndex y t) → F P (3*atIndex y t) := by
  have use {d : ℕ} (ds : d=4 ∨ d=6 ∨ d=9)
      (div : y.1%d=0 ∧ y.2%d=0) (pay : fits root (y.1/d,y.2/d)=true) :
      F P (atIndex y t) → F P (3*atIndex y t) := by
    have scale := div_index div t
    have up : 0<atIndex (y.1/d,y.2/d) t := by
      by_contra! zero
      simp [show atIndex (y.1/d,y.2/d) t=0 by omega] at scale
      omega
    exact binary_transfer hp up scale ds (gate _ up (fit_at pay t))
  by_cases free : y.1%4=0 ∧ y.2%4=3
  · exact (freeJump hp (residue_sound (by exact decide_eq_true free) t)).mp
  by_cases nine : y.1%9=0 ∧ y.2%9=0
  · exact use (Or.inr (Or.inr rfl)) nine (by simpa [args,free,nine] using price)
  by_cases six : y.1%6=0 ∧ y.2%6=0
  · exact use (Or.inr (Or.inl rfl)) six (by simpa [args,free,nine,six] using price)
  have four := admitted.resolve_left free |>.resolve_left nine |>.resolve_left six
  exact use (Or.inl rfl) four (by simpa [args,free,nine,six] using price)

private theorem allowed {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {root x y : Aff} (m : Move) (hm : permitted m x y=true)
    (pm : priceMove root m y=true) (t : ℕ)
    (gate : ∀ u : ℕ, 0<u → 3*u≤128*atIndex root t+19 → P (4*u-1) → P (8*u-1)) :
    F P (atIndex y t) → F P (atIndex x t) := by
  have pos (p : Aff) (h0 : 0<p.2) : 0<atIndex p t := by unfold atIndex; omega
  cases m with
  | halfOdd =>
    exact (oddEdge hp (by simpa using aligns_sound hm t)).mpr
  | invHalfOdd =>
    exact (oddEdge hp (by simpa using aligns_sound hm t)).mp
  | toThree =>
    obtain ⟨p,e⟩ := Bool.and_eq_true_iff.mp hm
    exact (evenEdge hp (pos x (of_decide_eq_true p)) (by simpa using aligns_sound e t)).mpr
  | toTwo =>
    obtain ⟨p,e⟩ := Bool.and_eq_true_iff.mp hm
    exact (evenEdge hp (pos y (of_decide_eq_true p)) (by simpa using aligns_sound e t)).mp
  | freeUp =>
    obtain ⟨p,e⟩ := Bool.and_eq_true_iff.mp hm
    have eqv : 3*atIndex x t=atIndex y t := by simpa using aligns_sound e t
    rw [←eqv]
    exact (freeJump hp (residue_sound p t)).mpr
  | paidDown =>
    obtain ⟨pe,r⟩ := Bool.and_eq_true_iff.mp hm
    obtain ⟨p,e⟩ := Bool.and_eq_true_iff.mp pe
    have scale : 3*atIndex y t=atIndex x t := by simpa using aligns_sound e t
    rw [←scale]
    apply paid_at hp (pos y (of_decide_eq_true p)) _ pm gate
    simpa [Bool.or_eq_true,residue,decide_eq_true_eq,or_assoc] using r

private theorem priced_replay {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (root : Aff) (w : List Char) (x z : Aff) (h : replay x w=some z)
    (priced : priceWord root x w=true) (t : ℕ)
    (gate : ∀ u : ℕ, 0<u → 3*u≤128*atIndex root t+19 → P (4*u-1) → P (8*u-1)) :
    F P (atIndex z t) → F P (atIndex x t) := by
  induction w generalizing x with
  | nil =>
    have e : x=z := Option.some.inj h
    rw [e]; exact id
  | cons c w ih =>
    cases e : parseMove c with
    | none => simp [replay,e] at h
    | some m =>
      by_cases ok : permitted m x (next m x)=true
      · have hx : replay (next m x) w=some z := by simpa [replay,e,ok] using h
        obtain ⟨fee,tail⟩ : priceMove root m (next m x)=true ∧
            priceWord root (next m x) w=true := by simpa [priceWord,e] using priced
        exact fun hz => allowed hp m ok fee t gate (ih _ hx tail hz)
      · simp [replay,e,ok] at h

private def LocalDescent (P : ℕ → Prop) (a b : ℕ) : Prop :=
  ∀ t : ℕ,
    (∀ u : ℕ, 0<u → 3*u≤128*(a*t+b)+19 → P (4*u-1) → P (8*u-1)) →
    ∃ y : ℕ, 2≤y ∧ y<a*t+b ∧ (F P y → F P (a*t+b))

private theorem priced_leaf {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {a b : ℕ} {word : String} (valid : validLeaf (a,b) word=true)
    (fee : priceWord (a,b) (a,b) word.toList=true) :
    LocalDescent P a b := by
  cases e : replay (a,b) word.toList with
  | none => simp [validLeaf,e] at valid
  | some y =>
    have ⟨lo,sl,base⟩ : 2≤y.2 ∧ y.1≤a ∧ y.2<b := by simpa [validLeaf,e] using valid
    intro t gate
    refine ⟨atIndex y t, ?_, ?_, priced_replay hp (a,b) _ _ _ e fee t gate⟩
    · unfold atIndex; omega
    · unfold atIndex; exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right t sl) base

private theorem assemble {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (tr : Tree) (a b : ℕ) (checked : validTree tr a b=true) (paid : priceTree tr a b=true) :
    LocalDescent P a b := by
  induction tr generalizing a b with
  | leaf w => exact priced_leaf hp checked paid
  | two s t ihs iht =>
    have ⟨vs,vt⟩ := Bool.and_eq_true_iff.mp checked
    have ⟨ps,pt⟩ := Bool.and_eq_true_iff.mp paid
    intro k gate
    rcases Nat.mod_two_eq_zero_or_one k with even|odd
    · have eq : (2*a)*(k/2)+b=a*k+b := by
        conv_rhs => rw [show k=2*(k/2) by omega]
        ring
      simpa only [eq] using ihs _ _ vs ps (k/2) (by simpa only [eq] using gate)
    · have eq : (2*a)*(k/2)+(b+a)=a*k+b := by
        conv_rhs => rw [show k=2*(k/2)+1 by omega]
        ring
      simpa only [eq] using iht _ _ vt pt (k/2) (by simpa only [eq] using gate)
  | three r s t ihr ihs iht =>
    have ⟨vrs,vt⟩ := Bool.and_eq_true_iff.mp checked
    have ⟨vr,vs⟩ := Bool.and_eq_true_iff.mp vrs
    have ⟨prs,pt⟩ := Bool.and_eq_true_iff.mp paid
    have ⟨pr,ps⟩ := Bool.and_eq_true_iff.mp prs
    intro k gate
    have eq (j : ℕ) (res : k%3=j) : (3*a)*(k/3)+(b+j*a)=a*k+b := by
      conv_rhs => rw [show k=3*(k/3)+j by omega]
      ring
    rcases (show k%3=0 ∨ k%3=1 ∨ k%3=2 by omega) with h|h|h
    · have e := eq 0 h
      simp only [zero_mul,add_zero] at e
      simpa only [e] using ihr _ _ vr pr (k/3) (by simpa only [e] using gate)
    · have e := eq 1 h
      simp only [one_mul] at e
      simpa only [e] using ihs _ _ vs ps (k/3) (by simpa only [e] using gate)
    · have e := eq 2 h
      simpa only [e] using iht _ _ vt pt (k/3) (by simpa only [e] using gate)

/-- The existing descent needs only binary append comparisons in a
linear window around its actual target. -/
theorem local_descent {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {n : ℕ} (hn : 1<n)
    (gate : ∀ u : ℕ, 0<u → 3*u≤128*(n+1)+19 → P (4*u-1) → P (8*u-1)) :
    ∃ y : ℕ, 0<y ∧ y<n ∧ (P y → P n) := by
  have vs : validTree certificate 1 3=true := by decide +kernel
  have ps : priceTree certificate 1 3=true := by decide +kernel
  have e : n-2+3=n+1 := by omega
  obtain ⟨y,yp,smaller,link⟩ := assemble hp certificate 1 3 vs ps (n-2) (by simpa only [one_mul,e] using gate)
  simp only [one_mul,e] at smaller link
  exact ⟨y-1,by omega,by omega,by simpa [F] using link⟩

/-- Every nontrivial component minimum has a separating binary append
comparison whose upper arm is in its ordinary component. -/
theorem separating_append {n : ℕ} (hn : 1<n) (minimum : ComponentMin n) :
    ∃ u : ℕ, 0<u ∧ 3*u≤128*(n+1)+19 ∧
      n≤8*u-1 ∧ SameOrbit n (8*u-1) ∧ ¬SameOrbit n (4*u-1) := by
  classical
  let P := fun y => ¬ SameOrbit n y
  have hp : ∀ y, P y ↔ P (shortcutStep y) := fun y => not_congr (joined_step n y)
  by_contra! none
  have gate (u : ℕ) (upos : 0<u) (bound : 3*u≤128*(n+1)+19) : P (4*u-1) → P (8*u-1) := by
    intro lower upper
    exact lower (none u upos bound (minimum _ (by omega) upper) upper)
  obtain ⟨y,yp,smaller,link⟩ := local_descent hp hn gate
  have hy : P y := fun hit => (not_le_of_gt smaller) (minimum y yp hit)
  exact (link hy) ⟨0,0,rfl⟩

/-- The priced append witness becomes a separating pair on the exact
signed-suffix progression. Its upper arm stays in the given component. -/
theorem separating_signed_suffix {n : ℕ} (hn : 1<n) (minimum : ComponentMin n) :
    ∃ u k q w : ℕ, 0<u ∧ 3*u≤128*(n+1)+19 ∧ u=2^k*q ∧ q%2=1 ∧
      4*w+1=3^(k+2)*q ∧ w%9=2 ∧ SameOrbit n (9*w+2) ∧ ¬SameOrbit n w := by
  obtain ⟨u,upos,price,_,upper,lower⟩ := separating_append hn minimum
  obtain ⟨k,q,odd,phase⟩ := Nat.exists_eq_two_pow_mul_odd upos.ne'
  have qp : 0<q := by
    by_contra! nonpos
    simp [show q=0 by omega] at phase
    omega
  let c := 3^(k+2)*q
  have leftStart : 4*u=2^(k+2)*q := by rw [phase,pow_add]; ring
  have rightStart : 8*u=2^(k+3)*q := by rw [phase,pow_add]; ring
  have leftPath : shortcutStep^[k+2] (4*u-1)=c-1 := by
    rw [leftStart,odd_shift _ _ qp]
  have rightPath : shortcutStep^[k+3] (8*u-1)=3*c-1 := by
    rw [rightStart,odd_shift _ _ qp]
    dsimp [c]
    rw [show k+3=(k+2)+1 by omega,pow_succ]
    ring
  have labels := OneFamilyComponentMinimum.label_iterate (joined_step n)
  have low : ¬SameOrbit n (c-1) := by
    have l := labels (k+2) (4*u-1)
    rw [leftPath] at l
    exact fun same => lower (l.mpr same)
  have high : SameOrbit n (3*c-1) := by
    have l := labels (k+3) (8*u-1)
    rw [rightPath] at l
    exact l.mp upper
  have co : c%2=1 := Nat.odd_iff.mp ((Odd.pow (by decide : Odd 3)).mul odd)
  have cm : c%4=1 := by
    by_contra! wrong
    have other : c%4=3 := by omega
    exact low ((freeJump (joined_step n) other).mpr high)
  let w := c/4
  have wc : c=4*w+1 := by dsimp [w]; omega
  have nine : 9∣c := by
    dsimp [c]
    rw [pow_add]
    exact ⟨3^k*q,by ring⟩
  have residue : w%9=2 := by
    obtain ⟨v,vEq⟩ := nine
    omega
  have left : shortcutStep^[2] (c-1)=w := by
    rw [wc]
    change shortcutStep (shortcutStep (4*w+1-1))=w
    have first : shortcutStep (4*w+1-1)=2*w := by
      rw [TowerJumpIsCollatz.ss_even _ (by omega)]
      omega
    rw [first,TowerJumpIsCollatz.ss_even _ (by omega)]
    omega
  have right : shortcutStep^[2] (3*c-1)=9*w+2 := by
    rw [wc]
    change shortcutStep (shortcutStep (3*(4*w+1)-1))=9*w+2
    have first : shortcutStep (3*(4*w+1)-1)=6*w+1 := by
      rw [TowerJumpIsCollatz.ss_even _ (by omega)]
      omega
    rw [first,TowerJumpIsCollatz.ss_odd _ (by omega)]
    omega
  have leftLabel := labels 2 (c-1)
  have rightLabel := labels 2 (3*c-1)
  rw [left] at leftLabel
  rw [right] at rightLabel
  exact ⟨u,k,q,w,upos,price,phase,Nat.odd_iff.mp odd,wc.symm,residue,
    rightLabel.mp high,fun hit => low (leftLabel.mpr hit)⟩

/-- A pointwise sufficient condition for the ordinary smaller-start
goal, on exactly the signed-suffix witnesses in the linear window. -/
theorem meetsSmaller_of_suffix_window {n : ℕ} (hn : 1<n)
    (settle : ∀ u k q w : ℕ, 0<u → 3*u≤128*(n+1)+19 → u=2^k*q → q%2=1 →
      4*w+1=3^(k+2)*q → w%9=2 → SameOrbit n (9*w+2) → SameOrbit n w) :
    MeetsSmaller n := by
  by_contra noSmaller
  have minimum : ComponentMin n := by
    intro y yp together
    by_contra! earlier
    obtain ⟨a,b,meeting⟩ := together
    obtain ⟨i,hi⟩ := exists_collatzIterate_eq_shortcutIterate a n
    obtain ⟨j,hj⟩ := exists_collatzIterate_eq_shortcutIterate b y
    exact noSmaller ⟨y,i,j,yp,earlier,hi.trans (meeting.trans hj.symm)⟩
  obtain ⟨u,k,q,w,upos,fee,phase,odd,crest,residue,upper,lower⟩ :=
    separating_signed_suffix hn minimum
  exact lower (settle u k q w upos fee phase odd crest residue upper)

#print axioms local_descent
#print axioms separating_append
#print axioms separating_signed_suffix
#print axioms meetsSmaller_of_suffix_window

end CollatzConjecture.MixedDescentAppendPrice
