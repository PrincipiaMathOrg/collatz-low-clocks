import Mathlib
import Collatz.Community.Ledger.Native113PhysicalTheoryA

/-! Native113 integration bundle, GPT-6.1-Sol.
Original C4/row/physical/profile/marked/lattice authors retain all credit.
Only imports and outer section/module boundaries are reorganized; each
original declaration/proof body is retained unchanged and separately hashed.
This changes no mathematical hypothesis, definition, finite data or checker.
Final canonical server checks, not this source generation, establish validity.
-/

set_option Elab.async false

-- BEGIN unchanged declaration bodies: Collatz.Community.Ledger.ConsecutiveRunCancellation
section

/-!
# Cancel shared actual-run quantities before interval evaluation

Algebraic improvement to the existing consecutive-master/determinant resource
(n-c4fc177bbf and n-c56bfa1a97). The original integer/log determinant and
physical complete-run authors retain all mathematical and proof credit.
These identities introduce no prime-distribution, Padé or growth assumption.
A_i denotes log_2(a_i)/H_0, not the cofactor fraction at its own endpoint.
-/
namespace CollatzConjecture.ConsecutiveRunCancellation
noncomputable section

structure PairData where
  theta : ℝ
  t : ℝ
  h1 : ℝ
  h2 : ℝ
  A0 : ℝ
  A1 : ℝ
  A2 : ℝ
  v0 : ℝ
  v1 : ℝ
  e0 : ℝ
  e1 : ℝ

def u0 (d : PairData) : ℝ := 1-d.A0-d.t
def u1 (d : PairData) : ℝ := d.h1-d.A1-d.t
def u2 (d : PairData) : ℝ := d.h2-d.A2-d.t
def S0 (d : PairData) : ℝ := 1+(d.theta-1)*u0 d-d.h1+d.theta*d.v0+d.e0
def S1 (d : PairData) : ℝ := d.h1+(d.theta-1)*u1 d-d.h2+d.theta*d.v1+d.e1
def M0 (d : PairData) : ℝ := u0 d+d.v0
def M1 (d : PairData) : ℝ := u1 d+d.v1
def L0 (d : PairData) : ℝ := u1 d+S0 d
def L1 (d : PairData) : ℝ := u2 d+S1 d

def right2A (d : PairData) : ℝ := d.A1+S0 d+d.theta*max (M1 d-M0 d) 0
def right2B (d : PairData) : ℝ := d.A0+S1 d+d.theta*max (M0 d-M1 d) 0
def right3A (d : PairData) : ℝ := d.A1+S1 d+max (L0 d-L1 d) 0
def right3B (d : PairData) : ℝ := d.A2+S0 d+max (L1 d-L0 d) 0

theorem deltaM_cancelled (d : PairData) :
    M0 d-M1 d=1-d.h1-d.A0+d.A1+d.v0-d.v1 := by
  dsimp [M0,M1,u0,u1]
  ring

theorem deltaL_cancelled (d : PairData) :
    L0 d-L1 d=d.theta*(1-d.h1)-(d.theta-1)*d.A0+
      (d.theta-2)*d.A1+d.A2+d.theta*(d.v0-d.v1)+d.e0-d.e1 := by
  dsimp [L0,L1,S0,S1,u0,u1,u2]
  ring

theorem L0_cancelled (d : PairData) :
    L0 d=d.theta*(1-d.t+d.v0)-(d.theta-1)*d.A0-d.A1+d.e0 := by
  dsimp [L0,S0,u0,u1]
  ring

theorem L1_cancelled (d : PairData) :
    L1 d=d.theta*(d.h1-d.t+d.v1)-(d.theta-1)*d.A1-d.A2+d.e1 := by
  dsimp [L1,S1,u1,u2]
  ring

/-- The two-adic max branches differ only by the relative endpoint height
change and the tiny difference of the physical descent errors. -/
theorem right2_difference (d : PairData) :
    right2B d-right2A d=d.h1-d.h2+d.e1-d.e0 := by
  rcases le_total (M0 d) (M1 d) with h | h
  · simp only [right2A,right2B,max_eq_left (sub_nonneg.mpr h),
      max_eq_right (sub_nonpos.mpr h)]
    dsimp [S0,S1,M0,M1,u0,u1]
    ring
  · simp only [right2A,right2B,max_eq_right (sub_nonpos.mpr h),
      max_eq_left (sub_nonneg.mpr h)]
    dsimp [S0,S1,M0,M1,u0,u1]
    ring

/-- The three-adic max branches differ EXACTLY by the endpoint height
change. No error estimate, exponent ordering, or numerical bound is used. -/
theorem right3_difference (d : PairData) :
    right3B d-right3A d=d.h2-d.h1 := by
  rcases le_total (L0 d) (L1 d) with h | h
  · simp only [right3A,right3B,max_eq_right (sub_nonpos.mpr h),
      max_eq_left (sub_nonneg.mpr h)]
    dsimp [S0,S1,L0,L1,u0,u1,u2]
    ring
  · simp only [right3A,right3B,max_eq_left (sub_nonneg.mpr h),
      max_eq_right (sub_nonpos.mpr h)]
    dsimp [S0,S1,L0,L1,u0,u1,u2]
    ring

theorem right2A_cancelled_of_Morder (d : PairData) (h : M0 d≤M1 d) :
    right2A d=d.A0+(d.theta-1)*u1 d+d.theta*d.v1+d.e0 := by
  simp only [right2A,max_eq_left (sub_nonneg.mpr h)]
  dsimp [S0,M0,M1,u0,u1]
  ring

theorem right3B_cancelled_of_Lorder (d : PairData) (h : L0 d≤L1 d) :
    right3B d=(d.theta-1)*d.h1+(2-d.theta)*d.A1-
      (d.theta-1)*d.t+d.theta*d.v1+d.e1 := by
  simp only [right3B,max_eq_left (sub_nonneg.mpr h)]
  dsimp [S0,S1,L0,L1,u0,u1,u2]
  ring

theorem two_max_of_increase (d : PairData)
    (h : d.h1-d.h2+d.e1-d.e0≤0) :
    max (right2A d) (right2B d)=right2A d := by
  apply max_eq_left
  linarith only [right2_difference d,h]

theorem three_max_of_increase (d : PairData) (h : d.h1≤d.h2) :
    max (right3A d) (right3B d)=right3B d := by
  apply max_eq_right
  linarith only [right3_difference d,h]

def margin2A (d : PairData) : ℝ := min (L0 d) (L1 d)-right2A d
def margin3B (d : PairData) : ℝ := d.theta*min (M0 d) (M1 d)-right3B d

theorem margin2A_of_Mle_Lle (d : PairData) (hm : M0 d≤M1 d) (hl : L0 d≤L1 d) :
    margin2A d=d.theta*(1-d.A0+d.v0-d.v1)-(d.theta-1)*d.h1-
      (2-d.theta)*d.A1-d.t := by
  simp only [margin2A,min_eq_left hl,right2A,max_eq_left (sub_nonneg.mpr hm)]
  dsimp [L0,S0,M0,M1,u0,u1]
  ring

theorem margin2A_of_Mge_Lle (d : PairData) (hm : M1 d≤M0 d) (hl : L0 d≤L1 d) :
    margin2A d=d.h1-2*d.A1-d.t := by
  simp only [margin2A,min_eq_left hl,right2A,max_eq_right (sub_nonpos.mpr hm)]
  dsimp [L0,S0,u1]
  ring

theorem margin2A_of_Mle_Lge (d : PairData) (hm : M0 d≤M1 d) (hl : L1 d≤L0 d) :
    margin2A d=d.h1-d.A0-d.A2-d.t+d.e1-d.e0 := by
  simp only [margin2A,min_eq_right hl,right2A,max_eq_left (sub_nonneg.mpr hm)]
  dsimp [L1,S0,S1,M0,M1,u0,u1,u2]
  ring

theorem margin2A_of_Mge_Lge (d : PairData) (hm : M1 d≤M0 d) (hl : L1 d≤L0 d) :
    margin2A d=(d.theta+1)*d.h1-d.theta-d.theta*d.A1+(d.theta-1)*d.A0-
      d.A2-d.t-d.theta*(d.v0-d.v1)+d.e1-d.e0 := by
  simp only [margin2A,min_eq_right hl,right2A,max_eq_right (sub_nonpos.mpr hm)]
  dsimp [L1,S0,S1,u0,u1,u2]
  ring

/-- The two determinant margins are exactly related, before any interval box. -/
theorem determinant_margin_duality (d : PairData) : margin2A d-margin3B d=d.e1 := by
  rcases le_total (M0 d) (M1 d) with hm | hm
  · rcases le_total (L0 d) (L1 d) with hl | hl
    · simp only [margin2A,margin3B,right2A,right3B,min_eq_left hm,min_eq_left hl,
        max_eq_left (sub_nonneg.mpr hm),max_eq_left (sub_nonneg.mpr hl)]
      dsimp [L0,L1,S0,S1,M0,M1,u0,u1,u2]
      ring
    · simp only [margin2A,margin3B,right2A,right3B,min_eq_left hm,min_eq_right hl,
        max_eq_left (sub_nonneg.mpr hm),max_eq_right (sub_nonpos.mpr hl)]
      dsimp [L0,L1,S0,S1,M0,M1,u0,u1,u2]
      ring
  · rcases le_total (L0 d) (L1 d) with hl | hl
    · simp only [margin2A,margin3B,right2A,right3B,min_eq_right hm,min_eq_left hl,
        max_eq_right (sub_nonpos.mpr hm),max_eq_left (sub_nonneg.mpr hl)]
      dsimp [L0,L1,S0,S1,M1,u0,u1,u2]
      ring
    · simp only [margin2A,margin3B,right2A,right3B,min_eq_right hm,min_eq_right hl,
        max_eq_right (sub_nonpos.mpr hm),max_eq_right (sub_nonpos.mpr hl)]
      dsimp [L0,L1,S0,S1,M1,u0,u1,u2]
      ring

#print axioms deltaL_cancelled
#print axioms right2_difference
#print axioms right3_difference
#print axioms two_max_of_increase
#print axioms three_max_of_increase
#print axioms margin2A_of_Mle_Lle
#print axioms margin2A_of_Mge_Lle
#print axioms margin2A_of_Mle_Lge
#print axioms margin2A_of_Mge_Lge
#print axioms determinant_margin_duality
end
end CollatzConjecture.ConsecutiveRunCancellation

end
-- END Collatz.Community.Ledger.ConsecutiveRunCancellation

-- BEGIN unchanged declaration bodies: Collatz.Community.Ledger.FastEndpointMargins
section

/-! Exact lower margins used in the improved prime-free cap169 resource.
The original physical/determinant authors retain all input credit.
No finite matrix, prime estimate, or Growth premise is used. -/
namespace CollatzConjecture.FastEndpointMargins
open ConsecutiveRunCancellation
noncomputable section

theorem lower_of_Mle_Lle (d : PairData) (T : ℝ) (hT : d.theta≤T)
    (hm : M0 d≤M1 d) (hl : L0 d≤L1 d) :
    T*(1-d.A0+d.v0-d.v1)-(T-1)*d.h1-(2-T)*d.A1-d.t ≤ margin2A d := by
  rw [margin2A_of_Mle_Lle d hm hl]
  have hp := mul_nonneg (sub_nonneg.mpr hT) (sub_nonneg.mpr hm)
  dsimp [M0,M1,u0,u1] at hp
  nlinarith only [hp]

theorem lower_of_Mle_Lge (d : PairData) (beta : ℝ)
    (hm : M0 d≤M1 d) (hl : L1 d≤L0 d) (hA : d.A2≤beta*d.h1) :
    (1-beta)*d.h1-d.A0-d.t+d.e1-d.e0 ≤ margin2A d := by
  rw [margin2A_of_Mle_Lge d hm hl]
  nlinarith only [hA]

theorem lower_of_Mge_Lge (d : PairData) (T beta : ℝ) (hT : d.theta≤T)
    (hm : M1 d≤M0 d) (hl : L1 d≤L0 d) (hA : d.A2≤beta*d.h1) :
    (1+T-beta)*d.h1-T-T*d.A1+(T-1)*d.A0-d.t-
      T*(d.v0-d.v1)+d.e1-d.e0 ≤ margin2A d := by
  rw [margin2A_of_Mge_Lge d hm hl]
  have hp := mul_nonneg (sub_nonneg.mpr hT) (sub_nonneg.mpr hm)
  dsimp [M0,M1,u0,u1] at hp
  nlinarith only [hp,hA]

/-- Preserve the shared intermediate height before interval evaluation. -/
theorem endpoint_cofactor_bound {alpha y gamma x beta : ℝ}
    (ha : 0≤alpha) (hy : y≤gamma*x) (hb : alpha*gamma≤beta) (hx : 0≤x) :
    alpha*y≤beta*x := by
  calc
    _ ≤ alpha*(gamma*x) := mul_le_mul_of_nonneg_left hy ha
    _ = (alpha*gamma)*x := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hb hx

#print axioms lower_of_Mle_Lle
#print axioms lower_of_Mle_Lge
#print axioms lower_of_Mge_Lge
#print axioms endpoint_cofactor_bound
end
end CollatzConjecture.FastEndpointMargins

end
-- END Collatz.Community.Ledger.FastEndpointMargins

-- BEGIN unchanged declaration bodies: Collatz.Community.Ledger.FastEndpointFiniteTheory
section

/-! Soundness of the minimal fast-endpoint finite checker.
Original interval, determinant, actual normalization and table authors
retain their proof credit. This adds no Growth or prime input.
GPT-6.1-Sol. -/
namespace CollatzConjecture.FastEndpointFinite
open ConsecutiveRunInterval ConsecutiveRunCancellation
noncomputable section
set_option maxHeartbeats 4000000
set_option autoImplicit false

inductive E where
  | atom : Fin 11 → E
  | rat : ℚ → E
  | add : E → E → E
  | sub : E → E → E
  | mul : E → E → E

instance instAddExpr : Add E := ⟨E.add⟩
instance instSubExpr : Sub E := ⟨E.sub⟩
instance instMulExpr : Mul E := ⟨E.mul⟩
instance instOfNatExpr (n : ℕ) : OfNat E n := ⟨E.rat n⟩

def E.real (v : Fin 11 → ℝ) : E → ℝ
  | atom i => v i
  | rat q => q
  | add x y => x.real v+y.real v
  | sub x y => x.real v-y.real v
  | mul x y => x.real v*y.real v

def E.box (v : Fin 11 → I) : E → I
  | atom i => v i
  | rat q => I.pt q
  | add x y => x.box v+y.box v
  | sub x y => x.box v-y.box v
  | mul x y => x.box v*y.box v

@[simp] theorem E.real_add (r : Fin 11 → ℝ) (a b : E) :
    (a+b).real r=a.real r+b.real r := rfl
@[simp] theorem E.real_sub (r : Fin 11 → ℝ) (a b : E) :
    (a-b).real r=a.real r-b.real r := rfl
@[simp] theorem E.real_mul (r : Fin 11 → ℝ) (a b : E) :
    (a*b).real r=a.real r*b.real r := rfl
@[simp] theorem E.real_nat (r : Fin 11 → ℝ) (n : ℕ) :
    (OfNat.ofNat n : E).real r=(n:ℝ) := by
  change ((n:ℚ):ℝ)=(n:ℝ)
  simp
@[simp] theorem E.real_rat (r : Fin 11 → ℝ) (q : ℚ) :
    (E.rat q).real r=(q:ℝ) := rfl
@[simp] theorem E.real_atom (r : Fin 11 → ℝ) (i : Fin 11) :
    (E.atom i).real r=r i := rfl

theorem E.sound (e : E) {b : Fin 11 → I} {v : Fin 11 → ℝ}
    (h : ∀ i,(b i).Mem (v i)) : (e.box b).Mem (e.real v) := by
  induction e with
  | atom i => exact h i
  | rat q => exact I.mem_pt q
  | add x y hx hy => exact I.mem_add hx hy
  | sub x y hx hy => exact I.mem_sub hx hy
  | mul x y hx hy => exact I.mem_mul hx hy

def th : E := .atom 0
def t : E := .atom 1
def a0 : E := .atom 2
def a1 : E := .atom 3
def a2 : E := .atom 4
def x : E := .atom 5
def y : E := .atom 6
def v0 : E := .atom 7
def v1 : E := .atom 8
def e0 : E := .atom 9
def e1 : E := .atom 10

def data (r : Fin 11 → ℝ) : PairData :=
  ⟨r 0,r 1,r 5,r 6,r 2,r 3*r 5,r 4*r 6,r 7,r 8,r 9,r 10⟩

def dm : E := 1-a0-(1-a1)*x+v0-v1
def dlA : E := th*(1-x)-(th-1)*a0+(th-2)*(a1*x)+a2*y+th*(v0-v1)+e0-e1
def dlB : E := th-(th+(2-th)*a1)*x-(th-1)*a0+a2*y+th*(v0-v1)+e0-e1

def f00 (T : ℚ) : E :=
  .rat T*(1-a0+v0-v1)-((.rat T-1)+(2-.rat T)*a1)*x-t
def f10 : E := (1-2*a1)*x-t
def f01 (G : ℚ) : E := (1-a2*(.rat G))*x-a0-t+e1-e0
def f11 (T G : ℚ) : E :=
  (1+.rat T-(.rat T)*a1-a2*(.rat G))*x-(.rat T)+
    ((.rat T)-1)*a0-t-(.rat T)*(v0-v1)+e1-e0

theorem real_dm (r : Fin 11 → ℝ) : dm.real r=M0 (data r)-M1 (data r) := by
  dsimp [instAddExpr,instSubExpr,instMulExpr,instOfNatExpr,dm,E.real,th,t,a0,a1,a2,x,y,v0,v1,e0,e1,data,M0,M1,u0,u1]
  ring

theorem real_dlA (r : Fin 11 → ℝ) : dlA.real r=L0 (data r)-L1 (data r) := by
  dsimp [instAddExpr,instSubExpr,instMulExpr,instOfNatExpr,dlA,E.real,th,t,a0,a1,a2,x,y,v0,v1,e0,e1,data,L0,L1,S0,S1,u0,u1,u2]
  ring

theorem real_dlB (r : Fin 11 → ℝ) : dlB.real r=L0 (data r)-L1 (data r) := by
  dsimp [instAddExpr,instSubExpr,instMulExpr,instOfNatExpr,dlB,E.real,th,t,a0,a1,a2,x,y,v0,v1,e0,e1,data,L0,L1,S0,S1,u0,u1,u2]
  ring

theorem f00_lower (r : Fin 11 → ℝ) (T : ℚ) (hT : r 0≤T)
    (hm : M0 (data r)≤M1 (data r)) (hl : L0 (data r)≤L1 (data r)) :
    (f00 T).real r ≤ margin2A (data r) := by
  convert FastEndpointMargins.lower_of_Mle_Lle (data r) (T:ℝ) hT hm hl using 1
  dsimp [instAddExpr,instSubExpr,instMulExpr,instOfNatExpr,f00,E.real,a0,a1,x,t,v0,v1,data]
  push_cast
  ring

theorem f10_eq (r : Fin 11 → ℝ)
    (hm : M1 (data r)≤M0 (data r)) (hl : L0 (data r)≤L1 (data r)) :
    f10.real r = margin2A (data r) := by
  rw [margin2A_of_Mge_Lle (data r) hm hl]
  dsimp [instAddExpr,instSubExpr,instMulExpr,instOfNatExpr,f10,E.real,a1,x,t,data]
  push_cast
  ring

theorem cofactor_bound (r : Fin 11 → ℝ) (G : ℚ)
    (ha : 0≤r 4) (hy : r 6≤G*r 5) : (data r).A2≤(r 4*G)*(data r).h1 := by
  dsimp [data]
  calc
    _≤r 4*((G:ℝ)*r 5) := mul_le_mul_of_nonneg_left hy ha
    _=_ := by ring

theorem f01_lower (r : Fin 11 → ℝ) (G : ℚ) (ha : 0≤r 4) (hy : r 6≤G*r 5)
    (hm : M0 (data r)≤M1 (data r)) (hl : L1 (data r)≤L0 (data r)) :
    (f01 G).real r ≤ margin2A (data r) := by
  convert FastEndpointMargins.lower_of_Mle_Lge (data r) (r 4*G) hm hl
    (cofactor_bound r G ha hy) using 1
  dsimp [instAddExpr,instSubExpr,instMulExpr,instOfNatExpr,f01,E.real,a0,a2,x,t,e0,e1,data]
  push_cast
  ring

theorem f11_lower (r : Fin 11 → ℝ) (T G : ℚ) (hT : r 0≤T)
    (ha : 0≤r 4) (hy : r 6≤G*r 5)
    (hm : M1 (data r)≤M0 (data r)) (hl : L1 (data r)≤L0 (data r)) :
    (f11 T G).real r ≤ margin2A (data r) := by
  convert FastEndpointMargins.lower_of_Mge_Lge (data r) (T:ℝ) (r 4*G) hT hm hl
    (cofactor_bound r G ha hy) using 1
  dsimp [instAddExpr,instSubExpr,instMulExpr,instOfNatExpr,f11,E.real,a0,a1,a2,x,t,v0,v1,e0,e1,data]
  push_cast
  ring

def meet (a b : I) : I := ⟨max a.lo b.lo,min a.hi b.hi⟩
theorem mem_meet {a b : I} {z : ℝ} (ha : a.Mem z) (hb : b.Mem z) :
    (meet a b).Mem z := by
  dsimp [I.Mem,meet]
  push_cast
  exact ⟨max_le ha.1 hb.1,le_min ha.2 hb.2⟩

def deltaL (b : Fin 11 → I) : I := meet (dlA.box b) (dlB.box b)

def check (b : Fin 11 → I) (T G sep : ℚ) : Bool :=
  decide ((b 5).hi+sep≤(b 6).lo ∧ (b 0).hi≤T ∧
    (deltaL b).hi<(deltaL b).lo ∨
    ((b 5).hi+sep≤(b 6).lo ∧ (b 0).hi≤T ∧
    (((dm.box b).lo≤0 ∧ (deltaL b).lo≤0) → 0≤((f00 T).box b).lo) ∧
    ((0≤(dm.box b).hi ∧ (deltaL b).lo≤0) → 0≤(f10.box b).lo) ∧
    (((dm.box b).lo≤0 ∧ 0≤(deltaL b).hi) → 0≤((f01 G).box b).lo) ∧
    ((0≤(dm.box b).hi ∧ 0≤(deltaL b).hi) → 0≤((f11 T G).box b).lo)))

theorem check_sound {b : Fin 11 → I} {r : Fin 11 → ℝ} {T G sep : ℚ}
    (hc : check b T G sep=true) (h : ∀ i,(b i).Mem (r i))
    (ha : 0≤r 4) (hy : r 6≤G*r 5)
    (hf : r 5+(sep:ℝ)≤r 6 → margin2A (data r)<0) : False := by
  have hdM : (dm.box b).Mem (M0 (data r)-M1 (data r)) := by
    simpa only [real_dm] using dm.sound h
  have hdL : (deltaL b).Mem (L0 (data r)-L1 (data r)) := by
    apply mem_meet
    · simpa only [real_dlA] using dlA.sound h
    · simpa only [real_dlB] using dlB.sound h
  have hq := of_decide_eq_true hc
  rcases hq with ⟨_,_,hempty⟩ | ⟨hsep,hT,h00,h10,h01,h11⟩
  · have hz : ((deltaL b).hi:ℝ)<(deltaL b).lo := by exact_mod_cast hempty
    linarith [hdL.1,hdL.2]
  have hsepR : (b 5).hi+(sep:ℝ)≤(b 6).lo := by exact_mod_cast hsep
  have hfast : r 5+(sep:ℝ)≤r 6 := by linarith [(h 5).2,(h 6).1]
  have hneg := hf hfast
  have htR : r 0≤(T:ℝ) := (h 0).2.trans (by exact_mod_cast hT)
  rcases le_total (M0 (data r)) (M1 (data r)) with hm | hm
  · have hdm : (dm.box b).lo≤0 := by
      have hh : ((dm.box b).lo:ℝ)≤0 := hdM.1.trans (sub_nonpos.mpr hm)
      exact_mod_cast hh
    rcases le_total (L0 (data r)) (L1 (data r)) with hl | hl
    · have hdl : (deltaL b).lo≤0 := by
        have hh : ((deltaL b).lo:ℝ)≤0 := hdL.1.trans (sub_nonpos.mpr hl)
        exact_mod_cast hh
      have hbR : (0:ℝ)≤((f00 T).box b).lo := by exact_mod_cast h00 ⟨hdm,hdl⟩
      have hp := (f00 T).sound h
      have hlower := f00_lower r T htR hm hl
      linarith [hp.1]
    · have hdl : 0≤(deltaL b).hi := by
        have hh : (0:ℝ)≤(deltaL b).hi := (sub_nonneg.mpr hl).trans hdL.2
        exact_mod_cast hh
      have hbR : (0:ℝ)≤((f01 G).box b).lo := by exact_mod_cast h01 ⟨hdm,hdl⟩
      have hp := (f01 G).sound h
      have hlower := f01_lower r G ha hy hm hl
      linarith [hp.1]
  · have hdm : 0≤(dm.box b).hi := by
      have hh : (0:ℝ)≤(dm.box b).hi := (sub_nonneg.mpr hm).trans hdM.2
      exact_mod_cast hh
    rcases le_total (L0 (data r)) (L1 (data r)) with hl | hl
    · have hdl : (deltaL b).lo≤0 := by
        have hh : ((deltaL b).lo:ℝ)≤0 := hdL.1.trans (sub_nonpos.mpr hl)
        exact_mod_cast hh
      have hbR : (0:ℝ)≤(f10.box b).lo := by exact_mod_cast h10 ⟨hdm,hdl⟩
      have hp := f10.sound h
      rw [f10_eq r hm hl] at hp
      linarith [hp.1]
    · have hdl : 0≤(deltaL b).hi := by
        have hh : (0:ℝ)≤(deltaL b).hi := (sub_nonneg.mpr hl).trans hdL.2
        exact_mod_cast hh
      have hbR : (0:ℝ)≤((f11 T G).box b).lo := by exact_mod_cast h11 ⟨hdm,hdl⟩
      have hp := (f11 T G).sound h
      have hlower := f11_lower r T G htR ha hy hm hl
      linarith [hp.1]

#print axioms check_sound
end
end CollatzConjecture.FastEndpointFinite

end
-- END Collatz.Community.Ledger.FastEndpointFiniteTheory

-- BEGIN unchanged declaration bodies: Collatz.Community.Ledger.ActualFastEndpoint
section

/-! Actual fast-endpoint consequence in the shared Point coordinates.
Uses the exact physical Point adapter and normalization authors' results.
Their proof credit is retained. No Growth or prime hypothesis is supplied.
GPT-6.1-Sol. -/
namespace CollatzConjecture.ActualFastEndpoint
open HeavyCyclic HercherFloor HercherThreeRise ActualTrueTrough
open CompleteRunNormalization ConsecutiveRunInterval ActualConsecutiveRunPoint
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

theorem nat_sub_div (a b : ℕ) {H : ℝ} (hH : 0<H) :
    ((a-b:ℕ):ℝ)/H=max 0 ((a:ℝ)/H-(b:ℝ)/H) := by
  rcases le_total b a with hba | hab
  · have hR : (b:ℝ)≤a := by exact_mod_cast hba
    have hx : 0≤(a:ℝ)/H-(b:ℝ)/H :=
      sub_nonneg.mpr (div_le_div_of_nonneg_right hR hH.le)
    rw [Nat.cast_sub hba,sub_div,max_eq_right hx]
  · have hR : (a:ℝ)≤b := by exact_mod_cast hab
    have hx : (a:ℝ)/H-(b:ℝ)/H≤0 :=
      sub_nonpos.mpr (div_le_div_of_nonneg_right hR hH.le)
    rw [Nat.sub_eq_zero_of_le hab,Nat.cast_zero,zero_div,max_eq_left hx]

theorem normalized_log_bound {L0 L1 M0 M1 S0 a1 : ℕ} {H : ℝ} (hH : 0<H)
    (h : ((min L0 L1:ℕ):ℝ)<
      Real.logb 2 (a1:ℝ)+(S0:ℝ)+(M1-M0:ℕ)*Real.logb 2 3) :
    min ((L0:ℝ)/H) ((L1:ℝ)/H)<Real.logb 2 (a1:ℝ)/H+(S0:ℝ)/H+
      theta*max 0 ((M1:ℝ)/H-(M0:ℝ)/H) := by
  calc
    _=((min L0 L1:ℕ):ℝ)/H := by rw [min_div_div_right hH.le,Nat.cast_min]
    _<(Real.logb 2 (a1:ℝ)+(S0:ℝ)+(M1-M0:ℕ)*Real.logb 2 3)/H :=
      div_lt_div_of_pos_right h hH
    _=_ := by
      rw [←nat_sub_div M1 M0 hH]
      dsimp only [theta]
      simp only [div_eq_mul_inv]
      ring

variable (w : List ℕ) [NeZero (heavy w).card]
variable (ha : ∀ a∈w,0<a) (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
include ha hd hi

/-- Derived one-sided determinant inequality at the actual normalized point.
The same H0 is used in both error/run coordinates. -/
theorem actual_one_sided (s : Fin (heavy w).card) {b j k : ℕ}
    (he0 : edge w s b j) (he1 : edge w s j k)
    (hb : 20000≤height w s b) (hj : 20000≤height w s j) (hk : 20000≤height w s k)
    (hgap : (actualPoint w s b j k).h1+1/5000≤(actualPoint w s b j k).h2) :
    min (actualPoint w s b j k).l0 (actualPoint w s b j k).l1<
      (actualPoint w s b j k).r2a := by
  have hH := height_pos w ha hd hi s b
  have hq0 : 2≤descentNodes w s b (j-b) := by
    rw [edge_terminal w s he0]
    have hfloor : 2^42≤endpoint w (phase w s j) := floor_of_clock (by linarith : 43≤height w s j)
    exact (show 2≤(2:ℕ)^42 by norm_num).trans hfloor
  have hq1 : 2≤descentNodes w s j (k-j) := by
    rw [edge_terminal w s he1]
    have hfloor : 2^42≤endpoint w (phase w s k) := floor_of_clock (by linarith : 43≤height w s k)
    exact (show 2≤(2:ℕ)^42 by norm_num).trans hfloor
  have hnorm : (4:ℝ)/20000≤clock (endpoint w (phase w s k))/height w s b-
      clock (endpoint w (phase w s j))/height w s b := by
    change height w s j/height w s b+1/5000≤height w s k/height w s b at hgap
    change (4:ℝ)/20000≤height w s k/height w s b-height w s j/height w s b
    linarith
  have hsep := FastEndpointDeterminant.clock_separation_of_normalized
    (by norm_num : (0:ℝ)<20000) hb hnorm
  have hsepD : clock (descentNodes w s b (j-b))+4≤clock (descentNodes w s j (k-j)) := by
    rw [edge_terminal w s he0,edge_terminal w s he1]
    exact hsep
  have hp0 : descentNodes w s b 0+1=2*3^(rise w s b-1)*cofactor w (phase w s b) := by
    simpa only [descentNodes,ite_true,rise] using actual_peak_cofactor w ha hd hi (phase w s b)
  have hp1 : descentNodes w s j 0+1=2*3^(rise w s j-1)*cofactor w (phase w s j) := by
    simpa only [descentNodes,ite_true,rise] using actual_peak_cofactor w ha hd hi (phase w s j)
  have hy0 : descentNodes w s b (j-b)+1=2^((rise w s j-1)+1)*cofactor w (phase w s j) := by
    rw [edge_terminal w s he0,Nat.sub_add_cancel (rise_pos w s j)]
    exact (cofactor_spec w ha hd hi (phase w s j)).2
  have hy1 : descentNodes w s j (k-j)+1=2^((rise w s k-1)+1)*cofactor w (phase w s k) := by
    rw [edge_terminal w s he1,Nat.sub_add_cancel (rise_pos w s k)]
    exact (cofactor_spec w ha hd hi (phase w s k)).2
  obtain ⟨c0,c1,hc0,hc0b,hc1,hc1b,hm0,hm1,hD,hlog⟩ :=
    FastEndpointDeterminant.actual_fast_pair
      (descentNodes w s b) (descentValuations w s b)
      (descentNodes w s j) (descentValuations w s j)
      (j-b) (k-j) (rise w s b-1) (rise w s j-1) (rise w s k-1)
      (cofactor w (phase w s b)) (cofactor w (phase w s j)) (cofactor w (phase w s k))
      (edge_descends w ha hd hi s he0) (edge_descends w ha hd hi s he1)
      (Nat.sub_pos_of_lt he0.1) (Nat.sub_pos_of_lt he1.1)
      hq0 hq1 hp0 hy0 hp1 hy1 hsepD
  have hlogN :
      ((min ((rise w s j-1)+descentSum w s b (j-b))
        ((rise w s k-1)+descentSum w s j (k-j)):ℕ):ℝ)<
      Real.logb 2 (cofactor w (phase w s j):ℝ)+(descentSum w s b (j-b):ℝ)+
        (((rise w s j-1)+(k-j))-((rise w s b-1)+(j-b)):ℕ)*Real.logb 2 3 := by
    simpa only [descentSum,Nat.cast_min,Nat.cast_add] using hlog
  have hn := normalized_log_bound hH hlogN
  rw [actual_l0 w ha hd hi s k he0,actual_l1 w ha hd hi s b he1,
      Point.r2a,actual_a1h1 w ha hd hi s b j k,actual_s0 w ha hd hi s k he0,
      actual_m1 w ha hd hi s b j k,actual_m0 w ha hd hi s b j k]
  exact hn

def realEnv (p : Point) : Fin 11 → ℝ :=
  ![p.theta,p.t,p.a0,p.a1,p.a2,p.h1,p.h2,p.v0,p.v1,p.e0,p.e1]

omit ha hd hi in
theorem point_margin (p : Point) :
    ConsecutiveRunCancellation.margin2A (FastEndpointFinite.data (realEnv p))=
      min p.l0 p.l1-p.r2a := by
  have hm0 : ConsecutiveRunCancellation.M0 (FastEndpointFinite.data (realEnv p))=p.m0 := by
    dsimp [FastEndpointFinite.data,realEnv,ConsecutiveRunCancellation.M0,
      ConsecutiveRunCancellation.u0,Point.m0,Point.u0]
  have hm1 : ConsecutiveRunCancellation.M1 (FastEndpointFinite.data (realEnv p))=p.m1 := by
    dsimp [FastEndpointFinite.data,realEnv,ConsecutiveRunCancellation.M1,
      ConsecutiveRunCancellation.u1,Point.m1,Point.u1]
    ring
  have hs0 : ConsecutiveRunCancellation.S0 (FastEndpointFinite.data (realEnv p))=p.s0 := by
    dsimp [FastEndpointFinite.data,realEnv,ConsecutiveRunCancellation.S0,
      ConsecutiveRunCancellation.u0,Point.s0,Point.u0]
  have hl0 : ConsecutiveRunCancellation.L0 (FastEndpointFinite.data (realEnv p))=p.l0 := by
    dsimp [FastEndpointFinite.data,realEnv,ConsecutiveRunCancellation.L0,
      ConsecutiveRunCancellation.S0,ConsecutiveRunCancellation.u0,ConsecutiveRunCancellation.u1,
      Point.l0,Point.s0,Point.u0,Point.u1]
    ring
  have hl1 : ConsecutiveRunCancellation.L1 (FastEndpointFinite.data (realEnv p))=p.l1 := by
    dsimp [FastEndpointFinite.data,realEnv,ConsecutiveRunCancellation.L1,
      ConsecutiveRunCancellation.S1,ConsecutiveRunCancellation.u1,ConsecutiveRunCancellation.u2,
      Point.l1,Point.s1,Point.u1,Point.u2]
    ring
  simp only [ConsecutiveRunCancellation.margin2A,ConsecutiveRunCancellation.right2A,
    hl0,hl1,hs0,hm0,hm1]
  dsimp [FastEndpointFinite.data,realEnv,Point.r2a]
  rw [max_comm]

theorem actual_fast_margin (s : Fin (heavy w).card) {b j k : ℕ}
    (he0 : edge w s b j) (he1 : edge w s j k)
    (hb : 20000≤height w s b) (hj : 20000≤height w s j) (hk : 20000≤height w s k) :
    (actualPoint w s b j k).h1+1/5000≤(actualPoint w s b j k).h2 →
    ConsecutiveRunCancellation.margin2A (FastEndpointFinite.data (realEnv (actualPoint w s b j k)))<0 := by
  intro hg
  rw [point_margin]
  exact sub_neg.mpr (actual_one_sided w ha hd hi s he0 he1 hb hj hk hg)

#print axioms actual_one_sided
#print axioms actual_fast_margin
end
end CollatzConjecture.ActualFastEndpoint

end
-- END Collatz.Community.Ledger.ActualFastEndpoint
