import Mathlib
import Collatz.Community.Ledger.WalletPositiveFareFloor

/-!
Local finiteness at natural buyers, n-ff723c28d4 §1.
Clocks refer to the middle word after normalization. Heights count ordinary odd
departures. The shifted coordinates permit signed extrapolation of a cofinal
chart, even when the natural parameter precedes its first positive lift.
-/
namespace CollatzConjecture.WalletNaturalFare
open WalletPositiveFareFloor (positive_period stock_floor numer nonpos)
local notation "ShiftPath" => WalletPositiveFareFloor.Path
set_option maxHeartbeats 2600000
set_option maxRecDepth 6000

variable {i a j b h d u : ℕ} {X Y Z : ℤ}

/-- The entire affine parity cell persists for negative lifts as well. -/
theorem translate (p : ShiftPath j h X Y) (t : ℤ) :
    ShiftPath j h (X + 2^j*t) (Y + 3^h*t) := by
  induction p generalizing t with
  | nil => exact .nil _
  | @odd j h x y z _ eq ih =>
    rw [pow_succ, mul_assoc]
    exact .odd (ih (2*t)) (by rw [pow_succ]; linear_combination eq)
  | @even j h x y z _ eq ih =>
    rw [pow_succ, mul_assoc]
    exact .even (ih (2*t)) (by linear_combination eq)

theorem height_le (p : ShiftPath j h X Y) : h ≤ j := by
  induction p <;> omega

theorem deterministic (p : ShiftPath j a X Y) (q : ShiftPath j b X Z) :
    a = b ∧ Y = Z := by
  induction p generalizing b Z with
  | nil => cases q; exact ⟨rfl,rfl⟩
  | odd _ e ih =>
    cases q with
    | odd q f => obtain ⟨_,_⟩ := ih q; omega
    | even q f => obtain ⟨_,_⟩ := ih q; omega
  | even _ e ih =>
    cases q with
    | odd q f => obtain ⟨_,_⟩ := ih q; omega
    | even q f => obtain ⟨_,_⟩ := ih q; omega

theorem join (p : ShiftPath i a X Y) (q : ShiftPath j b Y Z) :
    ShiftPath (i+j) (a+b) X Z := by
  induction q with
  | nil => exact p
  | odd _ e ih => exact .odd (ih p) e
  | even _ e ih => exact .even (ih p) e

theorem suffix (p : ShiftPath i a X Y) (q : ShiftPath j b X Z) (le : i ≤ j) :
    ∃ k v, j = i+k ∧ b = a+v ∧ ShiftPath k v Y Z := by
  induction q with
  | nil =>
    have : i = 0 := by omega
    subst i
    cases p
    exact ⟨0,0,rfl,rfl,.nil _⟩
  | @odd j b x y z q e ih =>
    by_cases l : i ≤ j
    · obtain ⟨k,v,eq,eb,t⟩ := ih p l
      exact ⟨k+1,v+1,by omega,by omega,.odd t e⟩
    have ei : i = j+1 := by omega
    subst i
    obtain ⟨rfl,rfl⟩ := deterministic p (.odd q e)
    exact ⟨0,0,rfl,rfl,.nil _⟩
  | @even j b x y z q e ih =>
    by_cases l : i ≤ j
    · obtain ⟨k,v,eq,eb,t⟩ := ih p l
      exact ⟨k+1,v,by omega,eb,.even t e⟩
    have ei : i = j+1 := by omega
    subst i
    obtain ⟨rfl,rfl⟩ := deterministic p (.even q e)
    exact ⟨0,0,rfl,rfl,.nil _⟩

def FirstHit (X Y : ℤ) (i a : ℕ) : Prop :=
  ShiftPath i a X Y ∧ ∀ j h, ShiftPath j h X Y → i ≤ j

def LeastLap (Y : ℤ) (d u : ℕ) : Prop :=
  ShiftPath d u Y Y ∧ 0 < d ∧ ∀ j h, ShiftPath j h Y Y → 0 < j → d ≤ j

theorem first_hit (h : ∃ j v, ShiftPath j v X Y) : ∃ i a, FirstHit X Y i a := by
  classical
  obtain ⟨a,ha⟩ := Nat.find_spec h
  exact ⟨_,a,ha,fun j v p => Nat.find_min' h ⟨v,p⟩⟩

theorem least_lap (h : ∃ j, 0 < j ∧ ∃ v, ShiftPath j v Y Y) : ∃ d u, LeastLap Y d u := by
  classical
  obtain ⟨pos,u,hu⟩ := Nat.find_spec h
  exact ⟨_,u,hu,pos,fun j v p jpos => Nat.find_min' h ⟨jpos,v,p⟩⟩

theorem lap_multiple (p : LeastLap Y d u) (q : ShiftPath j h Y Y) :
    ∃ k, j = d*k ∧ h = u*k := by
  induction j using Nat.strong_induction_on generalizing h with
  | ind j ih =>
    by_cases zero : j = 0
    · have := height_le q
      exact ⟨0,by simp [zero],by rw [Nat.mul_zero]; omega⟩
    obtain ⟨l,v,ej,eh,t⟩ := suffix p.1 q (p.2.2 _ _ q (by omega))
    have := p.2.1
    obtain ⟨k,ek,ev⟩ := ih l (by omega) t
    exact ⟨k+1,by rw [Nat.mul_succ]; omega,by rw [Nat.mul_succ]; omega⟩

/-- All hit clocks and their ordinary odd counts, before any chart filter. -/
theorem hit_iff (p : FirstHit X Y i a) (q : LeastLap Y d u) :
    ShiftPath j h X Y ↔ ∃ k, j = i+d*k ∧ h = a+u*k := by
  constructor
  · intro r
    obtain ⟨l,v,rfl,rfl,t⟩ := suffix p.1 r (p.2 _ _ r)
    obtain ⟨k,rfl,rfl⟩ := lap_multiple q t
    exact ⟨k,rfl,rfl⟩
  rintro ⟨k,rfl,rfl⟩
  induction k with
  | zero => simpa using p.1
  | succ k ih =>
    rw [Nat.mul_succ,Nat.mul_succ,← Nat.add_assoc,← Nat.add_assoc]
    exact join ih q.1

noncomputable def fee (c : ℝ) (j h : ℕ) : ℝ := c * 2^j / 3^h

theorem fee_pos {c : ℝ} (hc : 0 < c) (j h : ℕ) : 0 < fee c j h := by
  unfold fee
  positivity

theorem growth (c : ℝ) (i a d u k : ℕ) :
    fee c (i+d*k) (a+u*k) = fee c i a * ((2:ℝ)^d / 3^u)^k := by
  unfold fee
  rw [pow_add,pow_add,pow_mul,pow_mul,div_pow]
  ring

theorem lap_factor (q : LeastLap Y d u) (hy : 0 < Y) :
    1 < (2:ℝ)^d / 3^u := by
  rw [one_lt_div (by positivity : 0 < (3:ℝ)^u)]
  exact_mod_cast positive_period q.1 hy q.2.1

/-- At a fixed input every finite fee cap bounds the clock, even on a cycle. -/
theorem clock_bound (X : ℤ) (hy : 0 < Y) {c : ℝ} (hc : 0 < c) (B : ℝ) :
    ∃ J : ℕ, ∀ j h, ShiftPath j h X Y → fee c j h ≤ B → j ≤ J := by
  by_cases hit : ∃ i a, ShiftPath i a X Y
  · obtain ⟨i,a,p⟩ := first_hit hit
    by_cases loop : ∃ d, 0 < d ∧ ∃ u, ShiftPath d u Y Y
    · obtain ⟨d,u,q⟩ := least_lap loop
      have gt := lap_factor q hy
      obtain ⟨N,hn⟩ := pow_unbounded_of_one_lt (B / fee c i a) gt
      refine ⟨i+d*N,?_⟩
      intro j h r hb
      obtain ⟨k,rfl,rfl⟩ := (hit_iff p q).mp r
      rw [growth] at hb
      have small : k < N := by
        by_contra! big
        have strict := hn.trans_le (pow_le_pow_right₀ gt.le big)
        have exceedsCap := (div_lt_iff₀ (fee_pos hc i a)).mp strict
        rw [mul_comm] at exceedsCap
        exact exceedsCap.not_ge hb
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ small.le) _
    refine ⟨i,?_⟩
    intro j h r _
    obtain ⟨l,v,eq,_,t⟩ := suffix p.1 r (p.2 _ _ r)
    by_contra! lt
    exact loop ⟨l,by omega,v,t⟩
  exact ⟨0,fun j h r _ => (hit ⟨j,h,r⟩).elim⟩

/-- Shifted normalized donor ports. -/
def stock (n : ℤ) := 3199029554 + 3^19*n
def upper (n : ℤ) := 2332092543642 + 3^25*n

theorem shift_cell {r : ℕ} {Z : ℤ} (p : ShiftPath j h (stock r) Z) (w : ℤ) :
    ShiftPath j h (stock ((r:ℤ) + 2^j*w)) (Z + 3^(19+h)*w) := by
  have e : stock ((r:ℤ) + 2^j*w) = stock r + 2^j*(3^19*w) := by
    unfold stock
    ring
  rw [e,pow_add,mul_assoc,mul_left_comm ((3:ℤ)^19) (3^h) w]
  exact translate p (3^19*w)

private theorem convert_bound {c : ℝ} (hc : 0 < c)
    (e : (3:ℤ)^h * X ≤ 2^j * Y) : c * X ≤ fee c j h * Y := by
  have e' : (3:ℝ)^h * X ≤ 2^j * Y := by exact_mod_cast e
  rw [fee, div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linear_combination c * e'

/-- A signed donor must be in an explicit finite interval of stock values.
The second conclusion bounds the infimum uniformly away from zero. -/
theorem stock_bounds {c B : ℝ} (hc : 0 < c) (hy : 0 < Y)
    {n : ℤ} (p : ShiftPath j h (stock n) Y) (cap : fee c j h ≤ B) :
    stock n ∈ Set.Icc 1 ⌊B * (Y:ℝ) / c⌋ ∧
    c * 874506620 / (Y:ℝ) ≤ fee c j h := by
  have yr : (0:ℝ) < Y := by exact_mod_cast hy
  have pos : 0 < stock n := lt_of_not_ge fun e => hy.not_ge (nonpos p e)
  constructor
  · refine ⟨by omega,Int.le_floor.mpr ((le_div_iff₀ hc).mpr ?_)⟩
    rw [mul_comm]
    exact (convert_bound hc (numer p)).trans (mul_le_mul_of_nonneg_right cap yr.le)
  rw [div_le_iff₀ yr]
  have fl := convert_bound hc (stock_floor p hy)
  norm_num at fl
  exact fl

/-- Clock, odd count, and the canonical residue of the donor index. -/
structure Key where
  j : ℕ
  h : ℕ
  r : ℕ

def Hits (X Y : ℤ) (c B : ℝ) : Set Key :=
  {s | s.r < 2^s.j ∧ ShiftPath s.j s.h X Y ∧ fee c s.j s.h ≤ B}

theorem fixed_finite (X : ℤ) (hy : 0 < Y) {c : ℝ} (hc : 0 < c) (B : ℝ) :
    (Hits X Y c B).Finite := by
  obtain ⟨J,hJ⟩ := clock_bound X hy hc B
  have pool := (Set.finite_Iic J).prod ((Set.finite_Iic J).prod (Set.finite_Iic (2^J : ℕ)))
  apply (pool.image (fun t => Key.mk t.1 t.2.1 t.2.2)).subset
  rintro ⟨j,h,r⟩ ⟨hr,p,cap⟩
  have bound : j ≤ J := hJ j h p cap
  exact ⟨(j,h,r),⟨bound,(height_le p).trans bound,
    hr.le.trans (Nat.pow_le_pow_right (by decide) bound)⟩,rfl⟩

/-- The envelope uses only the lower arm. Imposing the second arm can only
remove keys, including in the case of a negative lift w. -/
def Through (Y : ℤ) (s : Key) : Prop :=
  s.r < 2^s.j ∧ ∃ z w : ℤ, ShiftPath s.j s.h (stock s.r) z ∧ z + 3^(19+s.h)*w = Y

theorem extrapolate {s : Key} (e : Through Y s) :
    ∃ n : ℤ, ShiftPath s.j s.h (stock n) Y := by
  obtain ⟨_,z,w,p,rfl⟩ := e
  exact ⟨_,shift_cell p w⟩

theorem finite_through (hy : 0 < Y) {c : ℝ} (hc : 0 < c) (B : ℝ) :
    {s : Key | Through Y s ∧ fee c s.j s.h ≤ B}.Finite := by
  have finite := (Set.finite_Icc (1:ℤ) ⌊B * (Y:ℝ) / c⌋).biUnion
    (t := fun X => Hits X Y c B) fun X _ => fixed_finite X hy hc B
  apply finite.subset
  rintro s ⟨e,cap⟩
  obtain ⟨n,p⟩ := extrapolate e
  exact Set.mem_biUnion (stock_bounds hc hy p cap).1 ⟨e.1,p,cap⟩

/-- One ordinary even departure leaves at least half the terminal unit
in the additive term, independently of where that departure occurred. -/
theorem last_even (p : ShiftPath j h X Y) (lt : h < j) :
    2 * (3:ℤ)^h * X + 2^j ≤ 2 * 2^j * Y := by
  induction p with
  | nil => omega
  | @odd j h x y z p e ih =>
    have hv := ih (by omega)
    rw [pow_succ,pow_succ]
    have pos : 0 ≤ (2:ℤ)^j := by positivity
    linear_combination 3*hv - 2*2^j*e + pos
  | @even j h x y z p e ih =>
    rw [pow_succ]
    linear_combination 2*numer p - 2*2^j*e

theorem uniform_factor (p : ShiftPath d u Y Y) (hy : 0 < Y) (hd : 0 < d) :
    1 + 1/(2*(Y:ℝ)-1) ≤ (2:ℝ)^d / 3^u := by
  have n := positive_period p hy hd
  have h : u < d := by
    by_contra! hx
    have e : (2:ℤ)^d ≤ 3^u :=
      (pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 2) (by decide : (2:ℤ) ≤ 3) d).trans
        (pow_le_pow_right₀ (by decide) hx)
    exact n.not_ge e
  have gap := last_even p h
  have realgap : 2 * (3:ℝ)^u * Y + 2^d ≤ 2 * 2^d * Y := by exact_mod_cast gap
  have yr : (1:ℝ) ≤ Y := by exact_mod_cast (show (1:ℤ) ≤ Y by omega)
  have pos : 0 < 2*(Y:ℝ)-1 := by linarith
  have tr : (0:ℝ) < 3^u := by positivity
  field_simp
  linarith

/-- A bound on the lap number with no dependence on the period length. -/
theorem lap_budget {c B : ℝ} (hc : 0 < c) (hy : 0 < Y)
    {n : ℤ} (p : FirstHit (stock n) Y i a) (q : LeastLap Y d u)
    (k : ℕ) (le : fee c (i+d*k) (a+u*k) ≤ B) :
    (c * 874506620 / (Y:ℝ)) * (1 + (k:ℝ)/(2*Y-1)) ≤ B := by
  have yr : (1:ℝ) ≤ Y := by exact_mod_cast (show (1:ℤ) ≤ Y by omega)
  have pos : 0 < 2*(Y:ℝ)-1 := by linarith
  have small := (stock_bounds hc hy p.1 le_rfl).2
  have f := uniform_factor q.1 hy q.2.1
  have b : 1 + (k:ℝ)/(2*Y-1) ≤ ((2:ℝ)^d / 3^u)^k := by
    have nonneg : (0:ℝ) ≤ 1/(2*Y-1) := by positivity
    calc
      _ = 1 + (k:ℝ) * (1/(2*Y-1)) := by ring
      _ ≤ (1 + 1/(2*(Y:ℝ)-1))^k := one_add_mul_le_pow (le_trans (by norm_num : (-2:ℝ) ≤ 0) nonneg) k
      _ ≤ _ := pow_le_pow_left₀ (by positivity) f k
  rw [growth] at le
  exact (mul_le_mul small b (by positivity) (fee_pos hc i a).le).trans le

/-- Buyer ports are x + 3^p R and y + 3^q R before shifting by one.
The Bool index chooses the arm matched to the lower donor. -/
structure Row where
  x : ℕ
  p : ℕ
  y : ℕ
  q : ℕ
  stride : ℕ
  valid : 0 < stride

def Row.swap (A : Row) : Row := ⟨A.y,A.q,A.x,A.p,A.stride,A.valid⟩

def Row.side (A : Row) (cross : Bool) : Row := if cross then A.swap else A

def Row.port (A : Row) (R : ℕ) : ℤ := (A.x:ℤ) + 1 + 3^A.p * R

theorem port_pos (A : Row) (R : ℕ) : 0 < A.port R := by
  unfold Row.port
  positivity

noncomputable def Row.scale (A : Row) : ℝ :=
  61917364224 * 3^A.p / (3^19 * 2^30 * (A.stride:ℝ))

theorem scale_pos (A : Row) : 0 < A.scale := by
  have := A.valid
  unfold Row.scale
  positivity

/-- Exact cofinal chart equations at a natural buyer. The same signed lift
must match both arms, and the two slopes must be parallel. -/
def Chart (A : Row) (R : ℕ) (s : Key) : Prop :=
  s.r < 2^s.j ∧ ∃ (h' : ℕ) (z z' w : ℤ),
    ShiftPath s.j s.h (stock s.r) z ∧ ShiftPath s.j h' (upper s.r) z' ∧
    19+s.h+A.q = 25+h'+A.p ∧
    z + 3^(19+s.h)*w = A.port R ∧ z' + 3^(25+h')*w = A.swap.port R

theorem Chart.through {A : Row} {R : ℕ} {s : Key} (e : Chart A R s) :
    Through (A.port R) s := by
  obtain ⟨r,_,z,_,w,p,_,_,eq,_⟩ := e
  exact ⟨r,z,w,p,eq⟩

theorem Chart.donor {A : Row} {R : ℕ} {s : Key} (e : Chart A R s)
    {B : ℝ} (cap : fee A.scale s.j s.h ≤ B) :
    ∃ n : ℤ, ShiftPath s.j s.h (stock n) (A.port R) ∧
      stock n ∈ Set.Icc 1 ⌊B * (A.port R:ℝ) / A.scale⌋ ∧
      A.scale * 874506620 / (A.port R:ℝ) ≤ fee A.scale s.j s.h := by
  obtain ⟨n,p⟩ := extrapolate e.through
  exact ⟨n,p,stock_bounds (scale_pos A) (port_pos A R) p cap⟩

def charts (A : Row) (R : ℕ) : Set (Bool × Key) :=
  {t | Chart (A.side t.1) R t.2}

noncomputable def charge (A : Row) (t : Bool × Key) : ℝ :=
  fee (A.side t.1).scale t.2.j t.2.h

/-- Local finiteness counts chart keys before taking the set of prices. -/
theorem bounded_charts (A : Row) (R : ℕ) (B : ℝ) :
    {t ∈ charts A R | charge A t ≤ B}.Finite := by
  let T := fun b : Bool =>
    (fun s => (b,s)) '' {s : Key | Through ((A.side b).port R) s ∧
      fee (A.side b).scale s.j s.h ≤ B}
  have finite : (⋃ b ∈ (Set.univ : Set Bool), T b).Finite := by
    apply Set.finite_univ.biUnion
    intro b _
    exact (finite_through (port_pos (A.side b) R) (scale_pos _) B).image _
  apply finite.subset
  rintro ⟨b,s⟩ ⟨e,cap⟩
  have chart : Chart (A.side b) R s := e
  exact Set.mem_biUnion (Set.mem_univ b) ⟨s,⟨chart.through,cap⟩,rfl⟩

noncomputable def spectrum (A : Row) (R : ℕ) : Set (WithTop ℝ) :=
  (fun t => (charge A t : WithTop ℝ)) '' charts A R

/-- F is the greatest lower bound of the actual two-orientation spectrum.
An empty spectrum has F = +∞. Otherwise F is the price of a chart. -/
theorem positive_attained (A : Row) (R : ℕ) :
    ∃ F : WithTop ℝ, 0 < F ∧ IsGLB (spectrum A R) F ∧
      ((charts A R = ∅ ∧ F = ⊤) ∨ ∃ t ∈ charts A R, F = ↑(charge A t)) := by
  rcases Set.eq_empty_or_nonempty (charts A R) with empty | ⟨t,ht⟩
  · refine ⟨⊤,WithTop.coe_lt_top (0:ℝ),?_,Or.inl ⟨empty,rfl⟩⟩
    rw [spectrum,empty,Set.image_empty]
    exact isGLB_empty
  obtain ⟨m,hm,hmin⟩ := Set.exists_min_image _ (charge A)
    (bounded_charts A R (charge A t)) ⟨t,ht,le_rfl⟩
  refine ⟨↑(charge A m),WithTop.coe_pos.mpr (fee_pos (scale_pos _) _ _),?_,
    Or.inr ⟨m,hm.1,rfl⟩⟩
  apply IsLeast.isGLB
  refine ⟨⟨m,hm.1,rfl⟩,?_⟩
  rintro _ ⟨s,hs,rfl⟩
  apply WithTop.coe_le_coe.mpr
  rcases le_total (charge A s) (charge A t) with h | h
  · exact hmin s ⟨hs,h⟩
  exact le_trans hm.2 h

def row29 : Row := ⟨1426592066453,25,1956916415,19,2972033482752,by decide⟩
def row40 : Row := ⟨40125677255,22,120377031761,23,21134460321792,by decide⟩

#print axioms translate
#print axioms hit_iff
#print axioms growth
#print axioms lap_factor
#print axioms clock_bound
#print axioms Chart.donor
#print axioms bounded_charts
#print axioms positive_attained

/-- A later and higher chart agreeing at one natural buyer also agrees
wherever the later chart is present. Both arms use the same lift. -/
theorem nested {A : Row} {R R' : ℕ} {s t : Key}
    (e : Chart A R s) (f : Chart A R t) (le : s.h ≤ t.h)
    (later : Chart A R' t) : Chart A R' s := by
  obtain ⟨rs,a,x,x',v,px,px',par,lo,hi⟩ := e
  obtain ⟨_,b,y,y',w,py,py',par',lo',hi'⟩ := f
  obtain ⟨_,b',z,z',w',pz,pz',_,lo'',hi''⟩ := later
  obtain ⟨_,rfl⟩ := deterministic py pz
  obtain ⟨rfl,rfl⟩ := deterministic py' pz'
  let step := t.h - s.h
  have hl : 19+t.h = (19+s.h)+step := by unfold step; omega
  have hh : 25+b = (25+a)+step := by unfold step; omega
  refine ⟨rs,a,x,x',v + 3^step*(w'-w),px,px',par,?_,?_⟩
  · rw [hl,pow_add] at lo' lo''
    linear_combination lo - lo' + lo''
  rw [hh,pow_add] at hi' hi''
  linear_combination hi - hi' + hi''

/-- Two charts through the same row and orientation with a common signed
donor at one buyer. The later key is dominated over its full progression. -/
theorem repeated_dominated {A : Row} {R : ℕ} {s t : Key} {n : ℤ}
    (e : Chart A R s) (f : Chart A R t) (lt : s.j < t.j)
    (p : ShiftPath s.j s.h (stock n) (A.port R))
    (q : ShiftPath t.j t.h (stock n) (A.port R)) :
    (∀ R', Chart A R' t → Chart A R' s) ∧
    fee A.scale s.j s.h * (1 + 1/(2*(A.port R:ℝ)-1)) ≤ fee A.scale t.j t.h ∧
    fee A.scale s.j s.h < fee A.scale t.j t.h := by
  obtain ⟨d,u,jj,hh,loop⟩ := suffix p q lt.le
  have fgt := uniform_factor loop (port_pos A R) (by omega)
  have scale : fee A.scale t.j t.h =
      fee A.scale s.j s.h * ((2:ℝ)^d/3^u) := by
    rw [jj,hh]
    simpa using (growth A.scale s.j s.h d u 1)
  have bound : 1 ≤ (A.port R:ℝ) := by
    exact_mod_cast (show (1:ℤ) ≤ A.port R from port_pos A R)
  have pos : 0 < 2*(A.port R:ℝ)-1 := by linarith
  have strict : 1 < 1 + 1/(2*(A.port R:ℝ)-1) := lt_add_of_pos_right _ (by positivity)
  have first := fee_pos (scale_pos A) s.j s.h
  refine ⟨fun R' => nested e f (by omega),?_,?_⟩
  · rw [scale]
    exact mul_le_mul_of_nonneg_left fgt first.le
  rw [scale]
  exact lt_mul_of_one_lt_right first (strict.trans_le fgt)

#print axioms lap_budget
#print axioms repeated_dominated
end CollatzConjecture.WalletNaturalFare

/-!
Multiplicity of strictly slope-funded two-arm defects. All coordinates here
are shifted by one, and the two target ports are ordered by their size.
-/
namespace CollatzConjecture.WalletDefectMultiplicity
open WalletNaturalFare (suffix last_even)
open WalletPositiveFareFloor (positive_period numer)
local notation "ShiftPath" => WalletPositiveFareFloor.Path
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000

variable {i j a b d u h : ℕ} {X Y Z S L : ℤ}

theorem two_even (p : ShiftPath d u X S) (lt : u+2 ≤ d) :
    4 * (3:ℤ)^u * X + 3 * 2^d ≤ 4 * 2^d * S := by
  induction p with
  | nil => omega
  | @odd j h x y z p e ih =>
    have hv := ih (by omega)
    rw [pow_succ,pow_succ]
    have pos : 0 ≤ (2:ℤ)^j := by positivity
    linear_combination 3*hv - 4*2^j*e + 3*pos
  | @even j h x y z p e ih =>
    have hv := last_even p (by omega)
    rw [pow_succ]
    linear_combination 2*hv - 4*2^j*e

theorem period_even (p : ShiftPath d u S S) (hi : 3 < S) (pos : 0 < d) :
    u + 2 ≤ d := by
  by_contra! few
  have strict := positive_period p (by omega) pos
  have cmp : ∀ k : ℕ, 2 ≤ k → (2:ℤ)^(k+1) ≤ 3^k := by
    intro k
    induction k with
    | zero => omega
    | succ k ih =>
      intro h
      by_cases he : k = 1
      · subst k; decide
      have le := ih (by omega)
      calc
        _ = (2:ℤ)^(k+1)*2 := pow_succ _ _
        _ ≤ 3^k*3 := mul_le_mul le (by decide) (by decide) (by positivity)
        _ = _ := (pow_succ _ _).symm
  have sm : u < 2 := by
    by_contra! big
    exact strict.not_ge ((pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2)
      (show d ≤ u+1 by omega)).trans (cmp u big))
  have hd : d = 1 ∨ d = 2 := by omega
  rcases hd with rfl | rfl
  · cases p with
    | odd p e => cases p; omega
    | even p e => cases p; omega
  · cases p with
    | odd p e =>
      cases p with
      | odd p f => cases p; omega
      | even p f => cases p; omega
    | even p e =>
      cases p with
      | odd p f => cases p; omega
      | even p f => cases p; omega

/-- The shifted ports and a uniform bound E on the intercept excess at L. -/
structure Geometry (S L : ℤ) (m E : ℝ) : Prop where
  high : 3 < S
  larger : S < L
  mult : 0 < m
  same : 4*E*S ≤ 3*L
  flip : (L:ℝ)^2 ≤ m*S*(L-E)

/-- The first arm lands at S and the second at L. For donor slopes f,f',
P = 2^g D a / (W stride f) and Q uses f' instead, where a is the smaller
buyer slope. Parallelism means that the two fees are exactly the same r. -/
def Pair (S L X Z : ℤ) (m P Q : ℝ) (i : ℕ) : Prop :=
  ∃ (a b : ℕ) (r : ℝ), ShiftPath i a X S ∧ ShiftPath i b Z L ∧
    r*3^a = P*2^i ∧ r*3^b = (m*Q)*2^i ∧ r < 1

variable {m E P Q r t : ℝ}

theorem first_bound (q : ShiftPath i b Z L) (eq : r * 3^b = (m*Q) * 2^i)
    (cost : (L:ℝ) - E ≤ (m*Q)*Z) (hq : 0 < m*Q) :
    (L:ℝ) - E ≤ r*L := by
  have hp : (3:ℝ)^b * Z ≤ 2^i * L := by exact_mod_cast numer q
  apply cost.trans
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 3^b)
  calc
    _ = (m*Q)*(3^b * Z) := by ring
    _ ≤ (m*Q)*(2^i * L) := mul_le_mul_of_nonneg_left hp hq.le
    _ = _ := by rw [← mul_assoc, ← eq]; ring

private theorem relative {c : ℝ} (e : r * 3^a = P * 2^i)
    (f : t * 3^(a+u) = (c*P) * 2^(i+d)) (lt : t < 1) :
    c * r * 2^d < 3^u := by
  have eq : c*r*2^d = t*3^u := by
    apply mul_right_cancel₀ (show (3:ℝ)^a ≠ 0 by positivity)
    rw [pow_add,pow_add] at f
    calc
      _ = c*(r*3^a)*2^d := by ring
      _ = _ := by rw [e]; linear_combination -f
  rw [eq]
  exact mul_lt_of_lt_one_left (by positivity) lt

/-- A repeated orientation would have to pay for at least two even steps
while remaining inside the narrower large-port margin. -/
theorem no_later (G : Geometry S L m E) (hq : 0 < Q)
    (cost : (L:ℝ) - E ≤ (m*Q)*Z) (p : Pair S L X Z m P Q i)
    (lt : i < j) (q : Pair S L X Z m P Q j) : False := by
  obtain ⟨a,b,r,x,z,e,f,_⟩ := p
  obtain ⟨a',_,t,x',_,e',_,lt'⟩ := q
  have first := first_bound z f cost (mul_pos G.mult hq)
  obtain ⟨d,u,rfl,rfl,loop⟩ := suffix x x' lt.le
  have rel : r*2^d < 3^u := by
    simpa using relative (c:=1) e (by simpa using e') lt'
      (d:=d) (u:=u)
  have hi := G.high
  have large := G.larger
  have pos : (0:ℝ) < S := by exact_mod_cast (show (0:ℤ) < S by omega)
  have lp : (0:ℝ) < L := by exact_mod_cast (show (0:ℤ) < L by omega)
  have bound : 4*(3:ℝ)^u*S+3*2^d ≤ 4*2^d*S := by
    exact_mod_cast two_even loop (period_even loop hi (by omega))
  have upper : 4*r*S + 3 < 4*S := by
    apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ 2^d)
    linear_combination 4*(S:ℝ)*rel + bound
  apply lt_irrefl (0:ℝ)
  linear_combination 4*(S:ℝ)*first + (L:ℝ)*upper + G.same

/-- The opposite orientation would have to map S to L with too much
multiplicative growth. This also excludes simultaneous crossed hits. -/
theorem no_cross (G : Geometry S L m E) (hq : 0 < Q)
    (cost : (L:ℝ) - E ≤ (m*Q)*Z) (p : Pair S L X Z m P Q i)
    (le : i ≤ j) (q : Pair S L Z X m Q P j) : False := by
  obtain ⟨a,b,r,x,z,e,f,_⟩ := p
  obtain ⟨_,_,t,_,x',_,e',lt'⟩ := q
  have first := first_bound z f cost (mul_pos G.mult hq)
  obtain ⟨d,u,rfl,rfl,path⟩ := suffix x x' le
  have rel := relative e e' lt'
  have hi := G.high
  have large := G.larger
  have pos : (0:ℝ) < S := by exact_mod_cast (show (0:ℤ) < S by omega)
  have lp : (0:ℝ) < L := by exact_mod_cast (show (0:ℤ) < L by omega)
  have mult := G.mult
  have bound : (3:ℝ)^u*S ≤ 2^d*L := by exact_mod_cast numer path
  have upper : m*r*S < L := by
    apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ 2^d)
    linear_combination (S:ℝ)*rel + bound
  apply lt_irrefl (0:ℝ)
  linear_combination (m*(S:ℝ))*first + (L:ℝ)*upper + G.flip

def small40 (R : ℕ) : ℤ := 40125677256 + 31381059609 * (R:ℤ)
def large40 (R : ℕ) : ℤ := 120377031762 + 94143178827 * (R:ℤ)
def small24 (R : ℕ) : ℤ := 1271515240689 + 2541865828329 * (R:ℤ)
def large24 (R : ℕ) : ℤ := 2780803831384566 + 5559060566555523 * (R:ℤ)

theorem geometry40 (R : ℕ) : Geometry (small40 R) (large40 R) 3 2 := by
  have r : (0:ℝ) ≤ R := by positivity
  unfold small40 large40
  constructor <;> first | omega | (push_cast; linarith)

theorem geometry24 (R : ℕ) : Geometry (small24 R) (large24 R) 2187 15 := by
  have r : (0:ℝ) ≤ R := by positivity
  unfold small24 large24
  constructor <;> first | omega | (push_cast; linarith)

#print axioms no_later
#print axioms no_cross
#print axioms geometry40
#print axioms geometry24

def At (S L X Z : ℤ) (m P Q : ℝ) (i : ℕ) (cross : Bool) : Prop :=
  if cross then Pair S L Z X m Q P i else Pair S L X Z m P Q i

theorem unique (G : Geometry S L m E) (hp : 0 < P) (hq : 0 < Q)
    (cp : (L:ℝ) - E ≤ (m*P)*X) (cq : (L:ℝ) - E ≤ (m*Q)*Z)
    {b c : Bool} (p : At S L X Z m P Q i b) (q : At S L X Z m P Q j c) :
    i = j ∧ b = c := by
  cases b <;> cases c <;> simp only [At, ite_true, Bool.false_eq_true, ite_false] at p q
  · rcases lt_trichotomy i j with lt|eq|gt
    · exact (no_later G hq cq p lt q).elim
    · exact ⟨eq,rfl⟩
    exact (no_later G hq cq q gt p).elim
  · rcases le_total i j with le|ge
    · exact (no_cross G hq cq p le q).elim
    exact (no_cross G hp cp q ge p).elim
  · rcases le_total i j with le|ge
    · exact (no_cross G hp cp p le q).elim
    exact (no_cross G hq cq q ge p).elim
  · rcases lt_trichotomy i j with lt|eq|gt
    · exact (no_later G hp cp p lt q).elim
    · exact ⟨eq,rfl⟩
    exact (no_later G hp cp q gt p).elim

def low (n : ℕ) : ℤ := 3199029554 + 3^19 * (n:ℤ)
def high (n : ℕ) : ℤ := 2332092543642 + 3^25 * (n:ℤ)
def cost (n : ℕ) : ℕ := 170422476850 + 61917364224*n
noncomputable def rate (a stride f : ℝ) (g : ℕ) : ℝ :=
  2^g * 61917364224 * a / (2^30 * stride * f)

private theorem transfer {n g B : ℕ} {a s f : ℝ} {X L : ℤ}
    (hs : 0 < s) (hf : 0 < f) (ha : 0 < a) (hm : 0 < m)
    (margin : ((L:ℝ)-E)*s ≤ m*a*B)
    (raw : 2^30*B ≤ 2^g*cost n)
    (arm : f*cost n ≤ 61917364224*(X:ℝ)) :
    (L:ℝ) - E ≤ (m * rate a s f g)*X := by
  have cash : (2:ℝ)^30*B ≤ 2^g*(cost n:ℝ) := by exact_mod_cast raw
  unfold rate
  field_simp
  linear_combination (2^30*f)*margin + (m*a*f)*cash + (m*a*2^g)*arm

private theorem low_arm (n : ℕ) :
    (3:ℝ)^19*cost n ≤ 61917364224*(low n:ℝ) := by
  unfold cost low
  push_cast
  linarith

private theorem high_arm (n : ℕ) :
    (3:ℝ)^25*cost n ≤ 61917364224*(high n:ℝ) := by
  unfold cost high
  push_cast
  linarith

def Hit40 (R n g i : ℕ) (b : Bool) : Prop :=
  At (small40 R) (large40 R) (low n) (high n) 3
    (rate 31381059609 21134460321792 (3^19) g)
    (rate 31381059609 21134460321792 (3^25) g) i b

def Hit24 (R n g i : ℕ) (b : Bool) : Prop :=
  At (small24 R) (large24 R) (low n) (high n) 2187
    (rate 2541865828329 779100745302540288 (3^19) g)
    (rate 2541865828329 779100745302540288 (3^25) g) i b

theorem row40 {R n g : ℕ} {b c : Bool}
    (raw : 2^30*(27023769890578 + 21134460321792*R) ≤ 2^g*cost n)
    (p : Hit40 R n g i b) (q : Hit40 R n g j c) : i = j ∧ b = c := by
  have margin : ((large40 R:ℝ)-2)*21134460321792 ≤
      3*31381059609*((27023769890578 + 21134460321792*R : ℕ):ℝ) := by
    unfold large40
    push_cast
    linarith
  unfold Hit40 at p q
  refine unique (geometry40 R) (by unfold rate; positivity) (by unfold rate; positivity)
    ?_ ?_ p q
  · exact transfer (by norm_num) (by positivity) (by norm_num) (by norm_num)
      margin raw (low_arm n)
  exact transfer (by norm_num) (by positivity) (by norm_num) (by norm_num)
    margin raw (high_arm n)

theorem k24 {R n g : ℕ} {b c : Bool}
    (raw : 2^30*(178487402196754 + 190210142896128*2048 + 779100745302540288*R) ≤
      2^g*cost n)
    (p : Hit24 R n g i b) (q : Hit24 R n g j c) : i = j ∧ b = c := by
  have margin : ((large24 R:ℝ)-15)*779100745302540288 ≤ 2187*2541865828329*
      ((178487402196754 + 190210142896128*2048 + 779100745302540288*R : ℕ):ℝ) := by
    unfold large24
    push_cast
    linarith
  unfold Hit24 at p q
  refine unique (geometry24 R) (by unfold rate; positivity) (by unfold rate; positivity)
    ?_ ?_ p q
  · exact transfer (by norm_num) (by positivity) (by norm_num) (by norm_num)
      margin raw (low_arm n)
  exact transfer (by norm_num) (by positivity) (by norm_num) (by norm_num)
    margin raw (high_arm n)

#print axioms row40
#print axioms k24
end CollatzConjecture.WalletDefectMultiplicity
