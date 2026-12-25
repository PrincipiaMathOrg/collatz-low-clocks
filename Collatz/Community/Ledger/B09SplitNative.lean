import Collatz.Community.Ledger.B09SplitRank
import Collatz.Community.Ledger.TriplingEightCommon82Cover

/-! A common rank for the B09 split, with an explicit interval interface. -/
namespace CollatzConjecture.B09SplitCover
open AdjacentSmoothTransport B09ThreeSmaller B09SplitRank
set_option autoImplicit false
set_option maxHeartbeats 1800000

def marks : List (ℕ × ℕ) :=
  [(36,1),(72,55),(144,19),(144,64),(288,100),(288,226),(288,262),(288,136),
    (576,172),(576,280),(576,460),(288,82)]
def keep (n : ℕ) : Prop := ∀ c ∈ marks, n % c.1 ≠ c.2
instance (n : ℕ) : Decidable (keep n) := by unfold keep; infer_instance

def Before (V : ℕ → ℕ) (P : ℕ → Prop) (cut : ℕ) : Prop :=
  ∀ n, 0<n → n%9=1 → V n<cut → Q P n

def FreeBefore (P : ℕ → Prop) (cut : ℕ) : Prop :=
  ∀ n, 0<n → n%9=1 → keep n → n<cut → Q P n

def Interval (P : ℕ → Prop) : Prop :=
  ∀ cut, FreeBefore P cut → ∀ x, 0<x → 38*x<cut → (P x ↔ P 1)

def old (n : ℕ) := if keep n then n else 152*n
def cost (n : ℕ) := if n%294912=241426 then price (n/294912) else old n

theorem excluded (j : ℕ) : ¬keep (b9 j) := by
  intro h
  exact h (288,82) (by decide +kernel) (rows j).1

theorem keep_req (n : ℕ) (h : n%144=91 ∨ n%144=46) : keep n := by
  simp [keep,marks]
  omega

theorem free_cost {n : ℕ} (h : keep n) : cost n=n := by
  have ne : n%294912≠241426 := by
    intro e
    exact excluded (n/294912) (by rwa [show b9 (n/294912)=n by unfold b9; omega])
  simp [cost,ne,old,h]

theorem root_cost (j : ℕ) : cost (b9 j)=price j ∧ old (b9 j)=152*b9 j := by
  have m : b9 j%294912=241426 := by unfold b9; omega
  have d : b9 j/294912=j := by unfold b9; omega
  simp [cost,m,d,old,excluded]

theorem cheaper (n : ℕ) : cost n≤old n := by
  by_cases h : n%294912=241426
  · obtain ⟨j,rfl⟩ : ∃ j, n=b9 j := ⟨n/294912,by unfold b9;omega⟩
    rw [(root_cost j).1,(root_cost j).2]
    have h' := (fees j).2.2.2.2.2
    omega
  · simp [cost,h]

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (cert : Interval P)
include inv cert

theorem fromFree (j cut : ℕ) (fee : price j≤cut) (pay : FreeBefore P cut) :
    Q P (a j) ∧ Q P (b j) ∧ Q P (c j) ∧ Q P (b9 j) := by
  exact atBudget inv j cut fee (fun n p h f => pay n p (by omega) (keep_req n h) f) (cert cut pay)

theorem atOwnRank (j : ℕ) (pay : Before cost P (cost (b9 j))) :
    Q P (a j) ∧ Q P (b j) ∧ Q P (c j) ∧ Q P (b9 j) := by
  apply fromFree inv cert j (cost (b9 j)) (le_of_eq (root_cost j).1.symm)
  exact fun n p e h f => pay n p e (by rwa [free_cost h])

/-- Lowering B09 to this price leaves every fixed-cut induction hypothesis equivalent. -/
theorem sameBelow (cut : ℕ) : Before cost P cut ↔ Before old P cut := by
  constructor
  · exact fun h n p e f => h n p e (lt_of_le_of_lt (cheaper n) f)
  intro h n p e f
  by_cases m : n%294912=241426
  · obtain ⟨j,rfl⟩ : ∃ j, n=b9 j := ⟨n/294912,by unfold b9;omega⟩
    rw [(root_cost j).1] at f
    have free : FreeBefore P cut := fun v hv a k b => h v hv a (by simpa [old,k] using b)
    exact (fromFree inv cert j cut f.le free).2.2.2
  simp only [cost,ite_eq_right m] at f
  exact h n p e f

omit inv cert in
theorem plug
    (src : ∀ V : ℕ → ℕ, (∀ n, keep n → V n≤n) → ∀ B x,
      Before V P (V B) → 0<x → 38*x<V B → (P x ↔ P 1)) :
    Interval P := by
  intro cut paid x p f
  let V : ℕ → ℕ := fun n => if keep n then n else cut
  have cp : ∀ n, keep n → V n≤n := fun n h => by simp [V,h]
  have root : V (b9 0)=cut := by simp [V,excluded]
  refine src V cp (b9 0) x ?_ p (by rwa [root])
  intro n pos e h
  rw [root] at h
  by_cases a : keep n
  · exact paid n pos e a (by simpa [V,a] using h)
  simp [V,a] at h

end CollatzConjecture.B09SplitCover

/-! Simultaneous closure on a dyadic tail under Paid alone.
The faster 384 specialization accepts an explicit interval. -/
namespace CollatzConjecture.B09SplitTail
open AdjacentSmoothTransport B09BottomDescent B09ThreeSmaller B09SplitRank
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

private theorem grow (F : ℕ) (r : ℕ)
    (h : F*3^((r+1)/2) ≤ 19*2^r) (k : ℕ) :
    F*3^((r+2*k+1)/2) ≤ 19*2^(r+2*k) := by
  rw [show (r+2*k+1)/2=(r+1)/2+k by omega,pow_add,pow_add,pow_mul,
      ←mul_assoc,←mul_assoc]
  exact Nat.mul_le_mul h (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) k)

theorem bound384 {r : ℕ} (h : r=22 ∨ 24≤r) :
    384*3^((r+1)/2) ≤ 19*2^r := by
  by_cases e : r%2=0
  · obtain ⟨k,rfl⟩ : ∃ k, r=22+2*k := ⟨(r-22)/2,by omega⟩
    exact grow _ 22 (by decide) k
  obtain ⟨k,rfl⟩ : ∃ k, r=25+2*k := ⟨(r-25)/2,by omega⟩
  exact grow _ 25 (by decide) k

theorem bound2048 {r : ℕ} (h : r=34 ∨ 36≤r) :
    2048*3^((r+1)/2) ≤ 19*2^r := by
  by_cases e : r%2=0
  · obtain ⟨k,rfl⟩ : ∃ k, r=34+2*k := ⟨(r-34)/2,by omega⟩
    exact grow _ 34 (by decide) k
  obtain ⟨k,rfl⟩ : ∃ k, r=37+2*k := ⟨(r-37)/2,by omega⟩
  exact grow _ 37 (by decide) k

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

theorem smallPlus (r t : ℕ) (h : 0<r) (o : t%2=1) :
    ∃ z, 0<z ∧ z≤3^((r+1)/2)*t ∧ (P (2^r*t+1) ↔ P z) := by
  induction r using Nat.strong_induction_on generalizing t with
  | ind r ih =>
    by_cases a : r=1
    · subst r
      exact ⟨2*t+1,by omega,by norm_num; omega,Iff.rfl⟩
    by_cases b : r=2
    · subst r
      refine ⟨t,by omega,by norm_num;omega,?_⟩
      rw [show 2^2*t+1=4*t+1 by omega,B09LoopKernel.down inv,
          show 3*t+1=2*((3*t+1)/2) by omega,double_label inv]
      exact (odd_label inv o (by omega)).symm
    obtain ⟨k,rfl⟩ : ∃ k, r=k+2 := ⟨r-2,by omega⟩
    obtain ⟨z,p,f,g⟩ := ih k (by omega) (3*t) (by omega) (by omega)
    rw [show (k+2+1)/2=(k+1)/2+1 by omega,pow_succ, mul_assoc,
        show 2^(k+2)*t=4*(2^k*t) by rw [pow_add];ring, B09LoopKernel.down inv,
        show 3*(2^k*t)=2^k*(3*t) by ring]
    exact ⟨z,p,f,g⟩

theorem auxiliaryU (j d : ℕ) (h : w j=4*d+1) : P (U j) ↔ P (d+1) := by
  unfold w at h
  rw [show U j=2*(U j/2) by unfold U;omega,double_label inv]
  exact odd_label inv (by unfold U;omega) (by unfold U;omega)

theorem auxiliaryX (j d : ℕ) (h : w j=4096*d+1) : P (X j) ↔ P (16*d+1) := by
  unfold w at h
  have rel : 243*X j = 4096*d+17 := by unfold X;omega
  obtain ⟨k,e,f⟩ : ∃ k, X j=3051+4096*k ∧ d=181+243*k :=
    ⟨X j/4096,by omega,by omega⟩
  have g := shortcutLabel_add_mul_of_eq (k:=12) (r:=3051) (y:=1630) (c:=7)
    (β:=4096) (γ:=2187) (u:=1) inv (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) k
  rw [e,g,show 16*d+1=4*(4*d)+1 by omega,B09LoopKernel.down inv,
      show 3*(4*d)+1=4*(3*d)+1 by omega,B09LoopKernel.down inv,
      show 3*(3*d)+1=1630+2187*k by omega]

theorem allSmall (j r t : ℕ) (paid : Paid P (b9 j)) (o : t%2=1)
    (h : w j=4*(2^r*t)+1) (long : 10≤r)
    (small : ∀ z, 0<z → z≤3^((r+1)/2)*t → (P z ↔ P 1)) :
    Q P (a j) ∧ Q P (b j) ∧ Q P (c j) ∧ Q P (b9 j) := by
  have tp : 0<t := by omega
  have ts := small t tp (by
    simpa only [one_mul] using Nat.mul_le_mul_right t
      (show 1≤3^((r+1)/2) from Nat.one_le_pow _ _ (by decide)))
  have wh := (oddBranch inv j r t paid o h).mpr
    (ts.trans (small _ (by positivity) le_rfl).symm)
  have lm : P (48340+59049*j) ↔ P 1 := by
    rw [show 48340+59049*j=2^(r+2)*t by
      unfold w at h;rw [pow_add];rw [show 2^r*2^2*t=4*(2^r*t) by ring];omega]
    suffices ∀ k : ℕ, P (2^k*t) ↔ P 1 from this _
    intro k
    induction k with
    | zero => simpa using ts
    | succ k ih => rw [pow_succ',mul_assoc,double_label inv,ih]
  have lw : P (48341+59049*j) ↔ P 1 := by
    have e := (nine inv j).mp wh
    unfold Near at e
    rw [show 1+(48339+59049*j)=48340+59049*j by omega,
      show 2+(48339+59049*j)=48341+59049*j by omega] at e
    exact e.symm.trans lm
  have lu : P (U j) ↔ P 1 := by
    obtain ⟨z,p,b,g⟩ := smallPlus inv r t (by omega) o
    exact (auxiliaryU inv j _ h).trans (g.trans (small z p b))
  have lx : P (X j) ↔ P 1 := by
    obtain ⟨k,rfl⟩ : ∃ k, r=k+10 := ⟨r-10,by omega⟩
    have eq : w j=4096*(2^k*t)+1 := by rw [h,pow_add];ring
    rw [auxiliaryX inv j _ eq,show 16*(2^k*t)=2^(k+4)*t by rw [pow_add];ring]
    obtain ⟨z,p,b,g⟩ := smallPlus inv (k+4) t (by omega) o
    exact g.trans (small z p (b.trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide : 0<3) (by omega)))))
  exact ⟨(one inv j).mpr (lu.trans lm.symm), (two inv j).mpr (lx.trans lw.symm),
    (three inv j).mpr (lx.trans lu.symm),wh⟩

theorem byInterval (j r t F : ℕ) (paid : Paid P (b9 j)) (o : t%2=1)
    (h : w j=4*(2^r*t)+1) (long : 10≤r)
    (fee : F*3^((r+1)/2)≤19*2^r)
    (base : ∀ z, 0<z → F*z<b9 j → (P z ↔ P 1)) :
    Q P (a j) ∧ Q P (b j) ∧ Q P (c j) ∧ Q P (b9 j) := by
  apply allSmall inv j r t paid o h long
  intro z p b
  apply base z p
  calc
    F*z ≤ F*(3^((r+1)/2)*t) := Nat.mul_le_mul_left _ b
    _ = F*3^((r+1)/2)*t := by rw [mul_assoc]
    _ ≤ 19*2^r*t := Nat.mul_le_mul_right _ fee
    _ < b9 j := by rw [mul_assoc];unfold w at h;unfold b9;omega

theorem paidOnly (j r t : ℕ) (paid : Paid P (b9 j)) (o : t%2=1)
    (h : w j=4*(2^r*t)+1) (long : r=34 ∨ 36≤r) :
    Q P (a j) ∧ Q P (b j) ∧ Q P (c j) ∧ Q P (b9 j) :=
  byInterval inv j r t 2048 paid o h (by omega) (bound2048 long)
    (fun _ p f => B09BottomDescent.interval inv paid p f)

theorem via384 (j r t : ℕ) (paid : Paid P (b9 j)) (o : t%2=1)
    (h : w j=4*(2^r*t)+1) (long : r=22 ∨ 24≤r)
    (base : ∀ z, 0<z → 384*z<b9 j → (P z ↔ P 1)) :
    Q P (a j) ∧ Q P (b j) ∧ Q P (c j) ∧ Q P (b9 j) :=
  byInterval inv j r t 384 paid o h (by omega) (bound384 long) base

end CollatzConjecture.B09SplitTail

namespace CollatzConjecture.B09SplitNative
open AdjacentSmoothTransport B09ThreeSmaller B09SplitCover
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

theorem certified : Interval P :=
  plug (fun V hv B x f pos fee =>
    TriplingEightCommon82Cover.interval (V:=V) (B:=B) (n:=x) inv
      (fun _ k h => hv _ (TriplingChargedClassRank.permit_free h k)) f pos fee)

theorem together (j : ℕ) (below : TriplingAgreementBelowWith cost P (b9 j)) :
    Q P (a j) ∧ Q P (b j) ∧ Q P (c j) ∧ Q P (b9 j) :=
  atOwnRank inv (certified inv) j below

theorem unchanged (cut : ℕ) : Before cost P cut ↔ Before old P cut :=
  sameBelow inv (certified inv) cut

end CollatzConjecture.B09SplitNative
