import Collatz.Community.Ledger.WalletNaturalFare
import Collatz.Community.Ledger.WalletChartNaturalPorts

/-! A donor may return with the ports interchanged. At the first such
return the two suffixes concatenate to a loop. Their mean odd count
is an integer and is exactly the increase of the chart exponent. -/
namespace CollatzConjecture.WalletFirstPair
open WalletNaturalFare
local notation "ShiftPath" => WalletPositiveFareFloor.Path
set_option maxHeartbeats 2300000
set_option maxRecDepth 5000

variable {A : Row} {R R' : ℕ} {s t : Key} {n : ℤ}

/-- The actual signed index of a pair of paths from a chart cell. -/
def Issued (A : Row) (R : ℕ) (n : ℤ) (s : Key) : Prop :=
  Chart A R s ∧ (∃ w : ℤ, n = (s.r:ℤ) + 2^s.j*w) ∧
  ShiftPath s.j s.h (stock n) (A.port R) ∧
  ∃ a, ShiftPath s.j a (upper n) (A.swap.port R) ∧
    19+s.h+A.q = 25+a+A.p

theorem issue (e : Chart A R s) : ∃ n, Issued A R n s := by
  have cell := e
  obtain ⟨rs,a,x,y,w,p,q,par,lo,hi⟩ := e
  refine ⟨(s.r:ℤ)+2^s.j*w,cell,⟨w,rfl⟩,?_,a,?_,par⟩
  · rw [←lo]
    exact shift_cell p w
  have eq : upper ((s.r:ℤ)+2^s.j*w) = upper s.r + 2^s.j*(3^25*w) := by
    unfold upper
    ring
  rw [eq,←hi,pow_add,mul_assoc,mul_left_comm ((3:ℤ)^25) (3^a) w]
  exact translate q (3^25*w)

theorem swap_nested (e : Chart A R s) (f : Chart A.swap R t)
    {m : ℕ} (advance : s.h+A.q+m = t.h+A.p)
    (later : Chart A.swap R' t) : Chart A R' s := by
  obtain ⟨rs,a,x,x',v,px,px',par,lo,hi⟩ := e
  obtain ⟨_,b,y,y',w,py,py',par',lo',hi'⟩ := f
  obtain ⟨_,b',z,z',w',pz,pz',_,lo'',hi''⟩ := later
  obtain ⟨_,rfl⟩ := deterministic py pz
  obtain ⟨rfl,rfl⟩ := deterministic py' pz'
  change 19+t.h+A.p = 25+b+A.q at par'
  have hl : 25+b = 19+s.h+m := by omega
  have hh : 19+t.h = 25+a+m := by omega
  change y' + 3^(25+b)*w = A.port R at hi'
  change y' + 3^(25+b)*w' = A.port R' at hi''
  refine ⟨rs,a,x,x',v + 3^m*(w'-w),px,px',par,?_,?_⟩
  · rw [hl,pow_add] at hi' hi''
    linear_combination lo - hi' + hi''
  rw [hh,pow_add] at lo' lo''
  linear_combination hi - lo' + lo''

theorem switch_ratio {d m : ℕ} (clockEq : t.j = s.j+d)
    (advance : s.h+A.q+m = t.h+A.p) :
    fee A.swap.scale t.j t.h = fee A.scale s.j s.h * ((2:ℝ)^d/3^m) := by
  have ar : (3:ℝ)^s.h * 3^A.q * 3^m = 3^t.h * 3^A.p := by
    rw [←pow_add,←pow_add,←pow_add,advance]
  have pos := A.valid
  rw [clockEq]
  simp only [fee, Row.scale, Row.swap, pow_add]
  field_simp
  linear_combination ar

/-- Changing orientation does not create a new minimum. -/
theorem crossed (e : Issued A R n s) (f : Issued A.swap R n t)
    (lt : s.j < t.j) :
    (∀ R', Chart A.swap R' t → Chart A R' s) ∧
    fee A.scale s.j s.h < fee A.swap.scale t.j t.h ∧
    ∃ d m : ℕ, 0 < d ∧ t.j = s.j+d ∧ s.h+A.q+m = t.h+A.p ∧
      ShiftPath (d+d) (m+m) (A.port R) (A.port R) ∧
      fee A.swap.scale t.j t.h = fee A.scale s.j s.h * ((2:ℝ)^d/3^m) := by
  obtain ⟨es,_,p,a,q,par⟩ := e
  obtain ⟨et,_,p',b,q',par'⟩ := f
  change 19+t.h+A.p = 25+b+A.q at par'
  obtain ⟨d,u,ed,eu,lo⟩ := suffix p p' lt.le
  obtain ⟨l,v,el,ev,hi⟩ := suffix q q' lt.le
  have eq : l = d := by omega
  subst l
  let m := (u+v)/2
  have counts : u+v = m+m := by unfold m; omega
  have advance : s.h+A.q+m = t.h+A.p := by unfold m; omega
  have loop : ShiftPath (d+d) (m+m) (A.port R) (A.port R) := by
    rw [←counts]
    exact join lo hi
  have factor := switch_ratio ed advance
  refine ⟨fun _ => swap_nested es et advance,?_,d,m,by omega,ed,advance,loop,factor⟩
  have cmp := WalletPositiveFareFloor.positive_period loop (port_pos A R) (by omega)
  have pair : (3:ℝ)^(m+m) < 2^(d+d) := by exact_mod_cast cmp
  rw [pow_add,pow_add] at pair
  have single : (3:ℝ)^m < 2^d := by
    by_contra! le
    exact pair.not_ge (mul_self_le_mul_self (by positivity) le)
  rw [factor]
  exact lt_mul_of_one_lt_right (fee_pos (scale_pos A) _ _)
    ((one_lt_div (by positivity)).mpr single)

abbrev Ticket := Bool × Key

def Uses (A : Row) (R : ℕ) (n : ℤ) (t : Ticket) : Prop :=
  Issued (A.side t.1) R n t.2

/-- A repeat at just one natural buyer makes the later ticket redundant
over all of its support, even if the two matches have different orientations. -/
theorem dominates {x y : Ticket}
    (e : Uses A R n x) (f : Uses A R n y) (lt : x.2.j < y.2.j) :
    charge A x < charge A y ∧ ∀ R', y ∈ charts A R' → x ∈ charts A R' := by
  rcases x with ⟨b,s⟩
  rcases y with ⟨c,t⟩
  cases b <;> cases c
  · have d := repeated_dominated e.1 f.1 lt e.2.2.1 f.2.2.1
    exact ⟨d.2.2,d.1⟩
  · have d := crossed (A:=A) e f lt
    exact ⟨d.2.1,d.1⟩
  · have d := crossed (A:=A.swap) e f lt
    exact ⟨d.2.1,d.1⟩
  have d := repeated_dominated e.1 f.1 lt e.2.2.1 f.2.2.1
  exact ⟨d.2.2,d.1⟩

/-- No common donor at any natural buyer with a shorter chart,
in either orientation. This property does not depend on the query buyer. -/
def Keep (A : Row) (y : Ticket) : Prop :=
  ∀ R n x, Uses A R n x → Uses A R n y → y.2.j ≤ x.2.j

theorem prune (A : Row) (y : Ticket) :
    ∃ x, Keep A x ∧ x.2.j ≤ y.2.j ∧ charge A x ≤ charge A y ∧
      (∀ R, y ∈ charts A R → x ∈ charts A R) ∧ (x = y ∨ charge A x < charge A y) := by
  induction h : y.2.j using Nat.strong_induction_on generalizing y with
  | ind j ih =>
    by_cases hy : Keep A y
    · exact ⟨y,hy,h.le,le_rfl,fun _ m => m,Or.inl rfl⟩
    unfold Keep at hy
    push Not at hy
    obtain ⟨R,n,z,p,q,lt⟩ := hy
    obtain ⟨better,inc⟩ := dominates p q lt
    obtain ⟨x,k,b,c,sub,_⟩ := ih z.2.j (by omega) z rfl
    exact ⟨x,k,by omega,c.trans better.le,fun r m => sub r (inc r m),Or.inr (c.trans_lt better)⟩

theorem cap_iff (A : Row) (R : ℕ) (B : ℝ) :
    (∃ y ∈ charts A R, charge A y ≤ B) ↔
    ∃ y ∈ charts A R, Keep A y ∧ charge A y ≤ B := by
  constructor
  · rintro ⟨y,mem,cap⟩
    obtain ⟨x,k,_,c,inc,_⟩ := prune A y
    exact ⟨x,inc R mem,k,c.trans cap⟩
  rintro ⟨y,mem,_,c⟩
  exact ⟨y,mem,c⟩

theorem minimum_kept {y : Ticket} (mem : y ∈ charts A R)
    (best : ∀ x ∈ charts A R, charge A y ≤ charge A x) :
    Keep A y := by
  obtain ⟨x,k,_,_,inc,eq|lt⟩ := prune A y
  · exact eq ▸ k
  exact (lt.not_ge (best x (inc R mem))).elim

theorem residue_unique {a b j : ℕ} {u v : ℤ}
    (ha : a < 2^j) (hb : b < 2^j)
    (e : (a:ℤ) + 2^j*u = b + 2^j*v) : a = b := by
  have aa : (a:ℤ) < 2^j := by exact_mod_cast ha
  have bb : (b:ℤ) < 2^j := by exact_mod_cast hb
  have h := congrArg (fun x : ℤ => x % (2^j)) e
  simp only [Int.add_mul_emod_self_left,Int.emod_eq_of_lt (Int.natCast_nonneg a) aa,
    Int.emod_eq_of_lt (Int.natCast_nonneg b) bb] at h
  exact_mod_cast h

/-- In the globally pruned menu any given signed donor occurs at most
once at a natural buyer with distinct ports. -/
theorem one_per_donor {x y : Ticket} (diff : A.port R ≠ A.swap.port R)
    (hx : Keep A x) (hy : Keep A y) (p : Uses A R n x) (q : Uses A R n y) :
    x = y := by
  have eq := le_antisymm (hx R n y q p) (hy R n x p q)
  obtain ⟨hx',⟨u,nu⟩,px,_⟩ := p
  obtain ⟨hy',⟨v,nv⟩,py,_⟩ := q
  rw [←eq] at py nv
  have br := hy'.1
  rw [←eq] at br
  have res := residue_unique hx'.1 br (nu.symm.trans nv)
  obtain ⟨height,ports⟩ := deterministic px py
  have side : x.1 = y.1 := by
    cases a : x.1 <;> cases b : y.1 <;> rw [a,b] at ports
    · exact (diff ports).elim
    · exact (diff ports.symm).elim
  rcases x with ⟨a,⟨i,h,r⟩⟩
  rcases y with ⟨b,⟨j,k,z⟩⟩
  dsimp only at eq height res side
  rw [eq,height,res,side]


noncomputable def ceiling (A : Row) (R : ℕ) (B : ℝ) : ℤ :=
  max ⌊B * (A.port R:ℝ) / A.scale⌋ ⌊B * (A.swap.port R:ℝ) / A.swap.scale⌋

def slots (U : ℤ) : ℕ := ((U - 3199029554) / 3^19 + 3).toNat

theorem stock_ceiling {x : Ticket} {B : ℝ} (p : Uses A R n x)
    (cap : charge A x ≤ B) :
    n ∈ Finset.Icc (-2:ℤ) ((ceiling A R B - 3199029554) / 3^19) := by
  have hit := stock_bounds (scale_pos (A.side x.1)) (port_pos _ R) p.2.2.1 cap
  obtain ⟨lo,hi⟩ := hit.1
  have bound : stock n ≤ ceiling A R B := by
    apply hi.trans
    unfold ceiling
    cases x.1
    · exact le_max_left _ _
    exact le_max_right _ _
  rw [Finset.mem_Icc,Int.le_ediv_iff_mul_le (by decide)]
  unfold stock at lo bound
  norm_num at lo bound ⊢
  omega

/-- Explicit total ticket count after pruning, with no orientation
factor and no bound on first hitting times required. -/
theorem menu_size {B : ℝ} (diff : A.port R ≠ A.swap.port R)
    (M : Finset Ticket) (valid : ∀ x ∈ M,
      x ∈ charts A R ∧ Keep A x ∧ charge A x ≤ B) :
    M.card ≤ slots (ceiling A R B) := by
  classical
  have select : ∀ x : Ticket, ∃ n, x ∈ M → Uses A R n x := by
    intro x
    by_cases hx : x ∈ M
    · obtain ⟨n,p⟩ := issue (valid x hx).1
      exact ⟨n,fun _ => p⟩
    exact ⟨0,fun h => (hx h).elim⟩
  choose donor hd using select
  let D := Finset.Icc (-2:ℤ) ((ceiling A R B - 3199029554) / 3^19)
  have sz : D.card = slots (ceiling A R B) := by
    unfold D slots
    rw [Int.card_Icc]
    congr 1
    ring
  rw [←sz]
  apply Finset.card_le_card_of_injOn donor
  · intro x hx
    exact stock_ceiling (hd x hx) (valid x hx).2.2
  intro x hx y hy eq
  apply one_per_donor diff (valid x hx).2.1 (valid y hy).2.1 (hd x hx)
  rw [eq]
  exact hd y hy

/-- A single finite menu for all budgets up to B. -/
theorem capped_menu (A : Row) (R : ℕ) (B : ℝ) (diff : A.port R ≠ A.swap.port R) :
    ∃ M : Finset Ticket, M.card ≤ slots (ceiling A R B) ∧
      (∀ x, x ∈ M ↔ x ∈ charts A R ∧ Keep A x ∧ charge A x ≤ B) ∧
      ∀ C ≤ B, (∃ x ∈ charts A R, charge A x ≤ C) ↔ ∃ x ∈ M, charge A x ≤ C := by
  classical
  have fin : {x ∈ charts A R | Keep A x ∧ charge A x ≤ B}.Finite :=
    (bounded_charts A R B).subset fun _ h => ⟨h.1,h.2.2⟩
  refine ⟨fin.toFinset,menu_size diff _ (fun _ h => fin.mem_toFinset.mp h),
    fun _ => fin.mem_toFinset,?_⟩
  intro C cb
  rw [cap_iff]
  constructor
  · rintro ⟨x,m,k,c⟩
    exact ⟨x,fin.mem_toFinset.mpr ⟨m,k,c.trans cb⟩,c⟩
  rintro ⟨x,m,c⟩
  obtain ⟨h,k,_⟩ := fin.mem_toFinset.mp m
  exact ⟨x,h,k,c⟩

#print axioms menu_size
#print axioms capped_menu

#print axioms crossed
#print axioms dominates
#print axioms prune
#print axioms cap_iff
#print axioms minimum_kept
#print axioms one_per_donor
end CollatzConjecture.WalletFirstPair

namespace CollatzConjecture.WalletBarePair
open WalletNaturalFare (suffix)
open WalletPositiveFareFloor (numer)
open WalletDefectMultiplicity
local notation "ShiftPath" => WalletPositiveFareFloor.Path
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000

variable {S L X Z Y : ℤ} {m E P Q F : ℝ} {i j a b d u v : ℕ}

/-- No fee, no parallelism and no donor-cell requirement. -/
def Visit (S L X Z : ℤ) (i : ℕ) : Prop :=
  (∃ a b, ShiftPath i a X S ∧ ShiftPath i b Z L) ∨
  (∃ a b, ShiftPath i a Z S ∧ ShiftPath i b X L)

structure Wide (S L : ℤ) (m E : ℝ) : Prop extends Geometry S L m E where
  power : ∃ e : ℕ, m = 3^e
  near : m*S ≤ 3*((L:ℝ)-E)
  box : m^2*(S:ℝ)^2 ≤ 3*L*((L:ℝ)-E)

theorem wide40 (R : ℕ) : Wide (small40 R) (large40 R) 3 2 := by
  refine ⟨geometry40 R,⟨1,by norm_num⟩,?_,?_⟩ <;>
    unfold small40 large40 <;> push_cast <;> nlinarith [(show (0:ℝ) ≤ R by positivity)]

theorem wide24 (R : ℕ) : Wide (small24 R) (large24 R) 2187 15 := by
  refine ⟨geometry24 R,⟨7,by norm_num⟩,?_,?_⟩ <;>
    unfold small24 large24 <;> push_cast <;> nlinarith [(show (0:ℝ) ≤ R by positivity)]

private theorem charge_prefix (pre : ShiftPath i a X Y) (hy : 0 < Y)
    (cost : (L:ℝ)-E ≤ F*X) (pos : 0 < F)
    (fund : F*2^(i+d) < (3:ℝ)^(a+u)) :
    ((L:ℝ)-E)*2^d < 3^u*Y := by
  have p : (3:ℝ)^a * X ≤ 2^i * Y := by exact_mod_cast numer pre
  have yp : (0:ℝ) < Y := by exact_mod_cast hy
  rw [pow_add,pow_add] at fund
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ 3^a by positivity)
  linear_combination (3:ℝ)^a * 2^d * cost + F*2^d*p + (Y:ℝ)*fund

private theorem charged (pre : ShiftPath i a X Y) (hy : 0 < Y)
    (cost : (L:ℝ)-E ≤ m*P*X) (hp : 0 < P) (hm : 0 < m)
    (fund : P*2^(i+d) < (3:ℝ)^(a+u)) :
    ((L:ℝ)-E)*2^d < m*3^u*Y := by
  have p : (3:ℝ)^a * X ≤ 2^i * Y := by exact_mod_cast numer pre
  have yp : (0:ℝ) < Y := by exact_mod_cast hy
  rw [pow_add,pow_add] at fund
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ 3^a by positivity)
  linear_combination (3:ℝ)^a*2^d*cost + m*P*2^d*p + m*(Y:ℝ)*fund

private theorem third (cmp : (3:ℝ)^u < 3^v) : 3 * (3:ℝ)^u ≤ 3^v := by
  have uv : u+1 ≤ v := by
    by_contra! bad
    exact cmp.not_ge (pow_le_pow_right₀ (by norm_num) (by omega))
  rw [mul_comm,←pow_succ]
  exact pow_le_pow_right₀ (by norm_num) uv

private theorem posS (G : Wide S L m E) : (0:ℝ) < S := by
  have := G.high
  exact_mod_cast (show (0:ℤ) < S by omega)

private theorem posL (G : Wide S L m E) : (0:ℝ) < L := by
  have := G.high
  have := G.larger
  exact_mod_cast (show (0:ℤ) < L by omega)

theorem no_stay (G : Wide S L m E) (dd : 0 < d)
    (x : ShiftPath d u S S) (z : ShiftPath d v L L)
    (paidS : ((L:ℝ)-E)*2^d < m*3^u*S)
    (paidL : ((L:ℝ)-E)*2^d < 3^v*L) : False := by
  have sp := posS G
  have lp := posL G
  have mp := G.mult
  have gap : 4*(3:ℝ)^u*S+3*2^d ≤ 4*2^d*S := by
    exact_mod_cast two_even x (period_even x G.high dd)
  have cmp : (3:ℝ)^u < 3^v := by
    apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ 4*S*L by positivity)
    linear_combination (L:ℝ)*gap + 4*(S:ℝ)*paidL + 2^d*G.same
  have up : (3:ℝ)^v * L ≤ 2^d * L := by exact_mod_cast numer z
  apply lt_irrefl (0:ℝ)
  linear_combination 3*(L:ℝ)*paidS + m*(S:ℝ)*L*third cmp +
    m*(S:ℝ)*up + 2^d*(L:ℝ)*G.near

theorem no_swap (G : Wide S L m E)
    (x : ShiftPath d u S L) (z : ShiftPath d v L S)
    (paidL : ((L:ℝ)-E)*2^d < 3^u*S)
    (paidS : ((L:ℝ)-E)*2^d < m*3^v*L) : False := by
  have sp := posS G
  have lp := posL G
  have mp := G.mult
  have up : (3:ℝ)^u*S ≤ 2^d*L := by exact_mod_cast numer x
  have back : (3:ℝ)^v*L ≤ 2^d*S := by exact_mod_cast numer z
  have cmp : (3:ℝ)^u < m^2*3^v := by
    apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ (S:ℝ)*L by positivity)
    linear_combination (L:ℝ)*up + m*(S:ℝ)*paidS + 2^d*G.flip
  have lattice : 3*(3:ℝ)^u ≤ m^2*3^v := by
    obtain ⟨e,rfl⟩ := G.power
    rw [←pow_mul,←pow_add] at cmp ⊢
    exact third cmp
  apply lt_irrefl (0:ℝ)
  linear_combination 3*(L:ℝ)*paidL + (S:ℝ)*L*lattice +
    m^2*(S:ℝ)*back + 2^d*G.box

/-- Only the later pair has slope tests, and they need not agree. -/
theorem first_visit (G : Wide S L m E) (hp : 0 < P) (hq : 0 < Q)
    (cp : (L:ℝ)-E ≤ m*P*X) (cq : (L:ℝ)-E ≤ m*Q*Z)
    (x : ShiftPath j a X S) (z : ShiftPath j b Z L)
    (xp : P*2^j < (3:ℝ)^a) (zq : m*Q*2^j < (3:ℝ)^b)
    (early : Visit S L X Z i) : j ≤ i := by
  by_contra! lt
  have sp : 0 < S := lt_trans (by decide) G.high
  have lp := sp.trans G.larger
  rcases early with ⟨h,k,p,q⟩|⟨h,k,p,q⟩
  · obtain ⟨d,u,rfl,rfl,s⟩ := suffix p x lt.le
    obtain ⟨l,v,clk,rfl,t⟩ := suffix q z lt.le
    have eq : l = d := by omega
    subst l
    exact no_stay G (by omega) s t (charged p sp cp hp G.mult xp)
      (charge_prefix q lp cq (mul_pos G.mult hq) zq)
  obtain ⟨d,u,rfl,rfl,s⟩ := suffix p z lt.le
  obtain ⟨l,v,clk,rfl,t⟩ := suffix q x lt.le
  have eq : l = d := by omega
  subst l
  exact no_swap G s t (charge_prefix p sp cq (mul_pos G.mult hq) zq)
    (charged q lp cp hp G.mult xp)

theorem first_pair (G : Wide S L m E) (hp : 0 < P) (hq : 0 < Q)
    (cp : (L:ℝ)-E ≤ m*P*X) (cq : (L:ℝ)-E ≤ m*Q*Z)
    (late : Pair S L X Z m P Q j)
    (early : Visit S L X Z i) : j ≤ i := by
  obtain ⟨a,b,r,x,z,e,f,lt⟩ := late
  apply first_visit G hp hq cp cq x z _ _ early
  · rw [←e]
    exact mul_lt_of_lt_one_left (by positivity) lt
  rw [←f]
  exact mul_lt_of_lt_one_left (by positivity) lt

theorem first_at (G : Wide S L m E) (hp : 0 < P) (hq : 0 < Q)
    (cp : (L:ℝ)-E ≤ m*P*X) (cq : (L:ℝ)-E ≤ m*Q*Z)
    {side : Bool} (late : At S L X Z m P Q j side)
    (early : Visit S L X Z i) : j ≤ i := by
  cases side
  · exact first_pair G hp hq cp cq late early
  exact first_pair G hq hp cq cp late early.symm

private theorem bills {n g B : ℕ} {a s : ℝ}
    (hs : 0 < s) (ha : 0 < a) (hm : 0 < m)
    (margin : ((L:ℝ)-E)*s ≤ m*a*B)
    (raw : 2^30*B ≤ 2^g*cost n) :
    (L:ℝ)-E ≤ m*rate a s (3^19) g*low n ∧
    (L:ℝ)-E ≤ m*rate a s (3^25) g*high n := by
  have cash : (2:ℝ)^30*B ≤ 2^g*(cost n:ℝ) := by exact_mod_cast raw
  have arm₁ : (3:ℝ)^19*cost n ≤ 61917364224*(low n:ℝ) := by
    unfold cost low
    push_cast
    linarith
  have arm₂ : (3:ℝ)^25*cost n ≤ 61917364224*(high n:ℝ) := by
    unfold cost high
    push_cast
    linarith
  unfold rate
  constructor
  · field_simp
    linarith only [margin, mul_le_mul_of_nonneg_left cash
      (show (0:ℝ) ≤ m*a by positivity), mul_le_mul_of_nonneg_left arm₁
      (show (0:ℝ) ≤ m*a*2^g by positivity)]
  field_simp
  linarith only [margin, mul_le_mul_of_nonneg_left cash
    (show (0:ℝ) ≤ m*a by positivity), mul_le_mul_of_nonneg_left arm₂
    (show (0:ℝ) ≤ m*a*2^g by positivity)]

theorem second40 {R n g : ℕ} {side : Bool}
    (late : Hit40 R n g j side) (early : Visit (small40 R) (large40 R) (low n) (high n) i)
    (lt : i < j) : 2^g * cost n < 2^30*(27023769890578 + 21134460321792*R) := by
  by_contra! raw
  have margin : ((large40 R:ℝ)-2)*21134460321792 ≤
      3*31381059609*((27023769890578 + 21134460321792*R : ℕ):ℝ) := by
    unfold large40
    push_cast
    linarith
  obtain ⟨cp,cq⟩ := bills (by norm_num) (by norm_num) (by norm_num) margin raw
  exact lt.not_ge (first_at (wide40 R) (by unfold rate; positivity)
    (by unfold rate; positivity) cp cq late early)

theorem second24 {R n g : ℕ} {side : Bool}
    (late : Hit24 R n g j side) (early : Visit (small24 R) (large24 R) (low n) (high n) i)
    (lt : i < j) : 2^g * cost n <
      2^30*(178487402196754 + 190210142896128*2048 + 779100745302540288*R) := by
  by_contra! raw
  have margin : ((large24 R:ℝ)-15)*779100745302540288 ≤ 2187*2541865828329*
      ((178487402196754 + 190210142896128*2048 + 779100745302540288*R : ℕ):ℝ) := by
    unfold large24
    push_cast
    linarith
  obtain ⟨cp,cq⟩ := bills (by norm_num) (by norm_num) (by norm_num) margin raw
  exact lt.not_ge (first_at (wide24 R) (by unfold rate; positivity)
    (by unfold rate; positivity) cp cq late early)

#print axioms first_visit
#print axioms second40
#print axioms second24

end CollatzConjecture.WalletBarePair

namespace CollatzConjecture.WalletReceiptPruning
open WalletNaturalFare
open WalletFirstPair
open WalletDefectMultiplicity (cost)
open WalletCriticalSampleCheck (axis)
local notation "Physical" => WalletCriticalSampleCheck.Row
local notation "ShiftPath" => WalletPositiveFareFloor.Path

set_option maxHeartbeats 2400000
set_option maxRecDepth 8000

def book : Physical → Row
  | .r29 => row29
  | .r40 => row40
  | .k24 => ⟨1271515240688,26,2780803831384565,33,779100745302540288,by decide⟩

def cut : Physical → ℕ | .r29 => 34 | .r40 => 40 | .k24 => 52
def W : ℕ := 2^30
def D : ℕ := 61917364224
def scale3 (z : Physical) (b : Bool) := 3^((book z).side b).p
def base (z : Physical) := W*(book z).stride*3^19
def mark (z : Physical) (b : Bool) := D*scale3 z b
def target (z : Physical) (b : Bool) (R : ℕ) : ℕ :=
  ((book z).side b).x + 1 + scale3 z b * R

theorem unit_data (z : Physical) (b : Bool) :
    mark z b * 2^cut z ∣ 3^13 * base z ∧
    base z ∣ 3 * (mark z b * 2^cut z) := by
  cases z <;> cases b <;> decide +kernel

theorem slope_gap {z : Physical} {b : Bool} {t h : ℕ}
    (lt : mark z b * 2^t < base z * 3^h) :
    base z * 3^h ≤ (3^13+1) * 3^h * (base z * 3^h - mark z b * 2^t) := by
  have pos := Nat.sub_pos_of_lt lt
  rcases le_total t (cut z) with small|big
  · have dv : mark z b * 2^t ∣ 3^13 * (base z * 3^h) := by
      rw [←mul_assoc]
      exact dvd_trans (mul_dvd_mul_left _ (pow_dvd_pow 2 small))
        (dvd_mul_of_dvd_left (unit_data z b).1 _)
    have delta : mark z b * 2^t ∣ 3^13 * (base z * 3^h - mark z b * 2^t) := by
      rw [Nat.mul_sub]
      exact Nat.dvd_sub dv (dvd_mul_left _ _)
    have le := Nat.le_of_dvd (by positivity) delta
    calc
      _ ≤ (3^13+1) * (base z * 3^h - mark z b * 2^t) := by omega
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by positivity))
  have div : base z ∣ 3 * (mark z b * 2^t) := by
    exact dvd_trans (unit_data z b).2
      (mul_dvd_mul_left _ (mul_dvd_mul_left _ (pow_dvd_pow 2 big)))
  have delta : base z ∣ 3 * (base z * 3^h - mark z b * 2^t) := by
    rw [Nat.mul_sub]
    exact Nat.dvd_sub (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) div
  have le := Nat.le_of_dvd (by positivity) delta
  rw [mul_right_comm (3^13+1)]
  exact Nat.mul_le_mul_right _ (le.trans (Nat.mul_le_mul_right _ (by decide)))

theorem target_eq (z : Physical) (b : Bool) (R : ℕ) :
    ((book z).side b).port R = (target z b R:ℤ) := by
  unfold Row.port target scale3
  push_cast
  rfl

theorem endpoint (z : Physical) (b : Bool) (R : ℕ) :
    target z b R = WalletChartNaturalPorts.owner z b R + 1 := by
  have a : scale3 z b = WalletChartNaturalPorts.slope z b := by
    cases z <;> cases b <;> decide
  have x : ((book z).side b).x = WalletChartNaturalPorts.intercept z b := by
    cases z <;> cases b <;> decide
  unfold target WalletChartNaturalPorts.owner
  rw [a,x]
  omega

theorem margin (z : Physical) (b : Bool) (R : ℕ) :
    (book z).stride * target z b R ≤
      scale3 z b * axis z R + 16*(book z).stride := by
  have c : (book z).stride * (((book z).side b).x+1) ≤
      scale3 z b * WalletCriticalSampleCheck.A z + 16*(book z).stride := by
    cases z <;> cases b <;> decide +kernel
  have eq : WalletCriticalSampleCheck.S z = (book z).stride := by cases z <;> decide
  unfold target axis
  rw [eq]
  linear_combination c

variable {z : Physical} {b : Bool} {R j h n g : ℕ}

theorem index_small (p : ShiftPath j h (stock n) (((book z).side b).port R))
    (fit : mark z b * 2^(g+j) < base z * 3^h)
    (debt : W * axis z R ≤ 2^g * cost n) : n < 2^j := by
  by_contra! big
  let X := 3199029554 + 3^19*n
  let Y := target z b R
  let H := (book z).stride
  let M := mark z b * 2^(g+j)
  let N := base z * 3^h
  let a := scale3 z b
  have hs : 0 < H := (book z).valid
  have traj : (3:ℕ)^h*X ≤ 2^j*Y := by
    have q := WalletPositiveFareFloor.numer p
    rw [target_eq] at q
    unfold stock at q
    dsimp [X,Y]
    exact_mod_cast q
  have high : 3^19 * 3^h ≤ Y := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (2:ℕ)^j by positivity)
    dsimp [X] at traj
    have sl : 0 ≤ (3:ℕ)^h := Nat.zero_le _
    linear_combination traj + (3^h*3^19)*big + 3199029554*sl
  have bill : 3^19*cost n ≤ D*X := by unfold D X cost;omega
  have amp : N*(a * axis z R) ≤ M*(H*Y) := by
    dsimp only [M,N,mark,base,a,H]
    rw [pow_add]
    linear_combination
      ((book z).stride*3^19*3^h*scale3 z b)*debt +
      (2^g*(book z).stride*3^h*scale3 z b)*bill +
      (2^g*(book z).stride*D*scale3 z b)*traj
  have bound : (N-M)*Y ≤ 16*N := by
    have mag : H*Y ≤ a*axis z R+16*H := margin z b R
    apply Nat.le_of_mul_le_mul_left _ hs
    have lt : M < N := fit
    have del := Nat.sub_add_cancel lt.le
    linear_combination N*mag + amp + H*Y*del
  have gap : N ≤ (3^13+1)*3^h*(N-M) := slope_gap fit
  have dpos : 0 < N-M := Nat.sub_pos_of_lt fit
  have impossible : Y ≤ 16*(3^13+1)*3^h := by
    apply Nat.le_of_mul_le_mul_left _ dpos
    linear_combination bound + 16*gap
  have gt : 16*(3^13+1)*3^h < 3^19*3^h :=
    Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
  exact gt.not_ge (high.trans impossible)

theorem fee_test {x : Ticket} (fit : (2:ℝ)^g * charge (book z) x < 1) :
    mark z x.1 * 2^(g+x.2.j) < base z * 3^x.2.h := by
  have hs := (book z).valid
  have sides : ((book z).side x.1).stride = (book z).stride := by
    cases x.1 <;> rfl
  unfold charge fee Row.scale at fit
  rw [sides] at fit
  field_simp at fit
  unfold mark scale3 base W D
  rw [pow_add]
  suffices (61917364224:ℝ)*3^((book z).side x.1).p*(2^g*2^x.2.j) <
      2^30 * ((book z).stride:ℝ)*3^19*3^x.2.h by exact_mod_cast this
  linarith

theorem natural {x : Ticket} (c : x ∈ charts (book z) R) :
    ∃ n : ℕ, Uses (book z) R (n:ℤ) x := by
  obtain ⟨n,issued⟩ := issue c
  have path := issued.2.2.1
  rw [target_eq,endpoint] at path
  push_cast at path
  have nn := WalletChartNaturalPorts.genuine path
  exact ⟨n.toNat,by rw [Int.toNat_of_nonneg nn]; exact issued⟩

theorem canonical {x : Ticket} (e : Uses (book z) R (n:ℤ) x)
    (fit : (2:ℝ)^g * charge (book z) x < 1)
    (debt : W*axis z R ≤ 2^g*cost n) : n = x.2.r := by
  have small := index_small e.2.2.1 (fee_test fit) debt
  obtain ⟨w,equ⟩ := e.2.1
  exact residue_unique (u:=0) (v:=w) small e.1.1 (by simpa using equ)

/-- The later ticket at any natural member still belongs to the
earlier donor residue, even if the common lift was at a larger buyer. -/
theorem floor_residue {A : Row} {x y : Ticket} {R₀ : ℕ} {m : ℤ}
    (p : Uses A R₀ m x) (q : Uses A R₀ m y) (le : x.2.j ≤ y.2.j)
    (other : Uses A R (n:ℤ) y) : x.2.r ≤ n := by
  obtain ⟨u,a⟩ := p.2.1
  obtain ⟨v,b⟩ := q.2.1
  obtain ⟨w,c⟩ := other.2.1
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le le
  rw [hk,pow_add] at b c
  have inc : (n:ℤ) = x.2.r + 2^x.2.j*(u+2^k*(w-v)) := by
    linear_combination c + a - b
  have lt : (x.2.r:ℤ) < 2^x.2.j := by exact_mod_cast p.1.1
  have pos : (0:ℤ) ≤ 2^x.2.j := by positivity
  by_cases neg : u+2^k*(w-v) < 0
  · have bound := mul_le_mul_of_nonneg_left (show u+2^k*(w-v) ≤ -1 by omega) pos
    omega
  have bound := mul_nonneg pos (le_of_not_gt neg)
  omega

def Pays (z : Physical) (R g : ℕ) (x : Ticket) : Prop :=
  (2:ℝ)^g * charge (book z) x < 1 ∧
  ∃ n : ℕ, Uses (book z) R (n:ℤ) x ∧ 2^g*cost n < W*axis z R

theorem transfer {x y : Ticket} {R₀ : ℕ} {m : ℤ}
    (p : Uses (book z) R₀ m x) (q : Uses (book z) R₀ m y)
    (lt : x.2.j < y.2.j) (ok : Pays z R g y) : Pays z R g x := by
  obtain ⟨fy,n,t,cash⟩ := ok
  obtain ⟨price,sub⟩ := dominates p q lt
  have fx := (mul_lt_mul_of_pos_left price (show (0:ℝ) < 2^g by positivity)).trans fy
  obtain ⟨u,e⟩ := natural (sub R t.1)
  refine ⟨fx,u,e,?_⟩
  by_contra! debt
  have le : u ≤ n := by
    rw [canonical e fx debt]
    exact floor_residue p q lt.le t
  have cmp : cost u ≤ cost n := by unfold cost; omega
  exact debt.not_gt ((Nat.mul_le_mul_left _ cmp).trans_lt cash)

/-- A single globally retained replacement preserves every original
strict raw bill across all buyers and all dyadic saving exponents. -/
theorem replace_all (z : Physical) (y : Ticket) :
    ∃ x, Keep (book z) x ∧ x.2.j ≤ y.2.j ∧ charge (book z) x ≤ charge (book z) y ∧
      (∀ R, y ∈ charts (book z) R → x ∈ charts (book z) R) ∧
      (∀ R g, Pays z R g y → Pays z R g x) := by
  induction h : y.2.j using Nat.strong_induction_on generalizing y with
  | ind j ih =>
    by_cases hy : Keep (book z) y
    · exact ⟨y,hy,h.le,le_rfl,fun _ m => m,fun _ _ a => a⟩
    unfold Keep at hy
    push Not at hy
    obtain ⟨R,n,t,p,q,lt⟩ := hy
    obtain ⟨better,inc⟩ := dominates p q lt
    obtain ⟨x,k,b,c,sub,bill⟩ := ih t.2.j (by omega) t rfl
    exact ⟨x,k,by omega,c.trans better.le,fun r m => sub r (inc r m),
      fun r g paid => bill r g (transfer p q lt paid)⟩

theorem raw_iff (z : Physical) (R g : ℕ) :
    (∃ y, Pays z R g y) ↔ ∃ x, Keep (book z) x ∧ Pays z R g x := by
  constructor
  · rintro ⟨y,h⟩
    obtain ⟨x,k,_,_,_,a⟩ := replace_all z y
    exact ⟨x,k,a R g h⟩
  rintro ⟨x,_,a⟩
  exact ⟨x,a⟩


/-- On any funded chart it suffices to test the canonical residue's
sticker. The witness on the right orbit is still the actual lifted donor. -/
theorem residue_test {x : Ticket} (c : x ∈ charts (book z) R)
    (fit : (2:ℝ)^g * charge (book z) x < 1) :
    Pays z R g x ↔ 2^g * cost x.2.r < W * axis z R := by
  constructor
  · rintro ⟨_,n,e,cash⟩
    have le := floor_residue e e le_rfl e
    have cmp : cost x.2.r ≤ cost n := by unfold cost; omega
    exact (Nat.mul_le_mul_left _ cmp).trans_lt cash
  intro cheap
  obtain ⟨n,e⟩ := natural c
  refine ⟨fit,n,e,?_⟩
  by_contra! debt
  rw [canonical e fit debt] at debt
  exact cheap.not_ge debt

theorem distinct_ports (z : Physical) (R : ℕ) :
    (book z).port R ≠ (book z).swap.port R := by
  cases z <;> simp only [book,row29,row40,Row.port,Row.swap] <;> omega

/-- One finite set of keys handles every saving. Once membership
in the menu is known the two tests involve only the key and the buyer. -/
theorem all_savings (z : Physical) (R : ℕ) :
    ∃ M : Finset Ticket, M.card ≤ slots (ceiling (book z) R 1) ∧
      (∀ x ∈ M, x ∈ charts (book z) R ∧ Keep (book z) x) ∧
      ∀ g : ℕ, (∃ y, Pays z R g y) ↔
        ∃ x ∈ M, (2:ℝ)^g * charge (book z) x < 1 ∧
          2^g*cost x.2.r < W*axis z R := by
  obtain ⟨M,sz,mem,_⟩ := capped_menu (book z) R 1 (distinct_ports z R)
  refine ⟨M,sz,fun x h => ⟨((mem x).mp h).1,((mem x).mp h).2.1⟩,?_⟩
  intro g
  rw [raw_iff]
  constructor
  · rintro ⟨x,k,h⟩
    have c : x ∈ charts (book z) R := by obtain ⟨_,n,e,_⟩ := h; exact e.1
    have pos : 0 ≤ charge (book z) x := (fee_pos (scale_pos _) _ _).le
    have one : (1:ℝ) ≤ 2^g := one_le_pow₀ (by norm_num)
    have cap : charge (book z) x ≤ 1 := (le_mul_of_one_le_left pos one).trans h.1.le
    exact ⟨x,(mem x).mpr ⟨c,k,cap⟩,h.1,(residue_test c h.1).mp h⟩
  rintro ⟨x,m,f,bill⟩
  obtain ⟨c,k,_⟩ := (mem x).mp m
  exact ⟨x,k,(residue_test c f).mpr bill⟩

#print axioms residue_test
#print axioms all_savings

#print axioms index_small
#print axioms canonical
#print axioms transfer
#print axioms replace_all
#print axioms raw_iff
end CollatzConjecture.WalletReceiptPruning
