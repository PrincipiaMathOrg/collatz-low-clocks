import Collatz.Community.Ledger.PowerCycleLifts
import Collatz.Community.Ledger.Row314CommonSparse

/-!
# Independent phase contacts at the common sparse price

Every comparison is charged at the actual caller. The two sides may
use different positive factors, including arbitrary powers of 2.
-/
namespace CollatzConjecture.PowerSparseCycle
open Row314CriticalTransfer (Inv Valid Active)
open Row314CriticalOriginal (L old)
open Row314CommonRank (Below)
open Row314CommonSparse (cost Paid Needed Moved)
open Row314PositiveFloor (Pool line)
open PowerCycleBudget (Zone root)
open Row314FundedBasin (Path label)
open ThreeLowPairRank (Q)
open OneFamilyChainEndToEnd (reachesOne_shortcut_invariant)
set_option maxRecDepth 80000
set_option maxHeartbeats 42000000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {b d B w v x y a j : ℕ}

def Funds (b B : ℕ) := 1729*(L*B) ≤ cost b

def Fits (B w : ℕ) := 1917*(3^39*w) ≤ B

theorem reserve (fit : Fits B w) : 3^43*w ≤ B := by
  unfold Fits at fit
  rw [←Nat.mul_assoc] at fit
  exact (Nat.mul_le_mul_right w (by decide +kernel)).trans fit

theorem pool (funds : Funds b B) (low : Below cost P b) : Pool P (L*B) := by
  intro c p u less
  exact low c p u ((Row314CommonSparse.ceiling c).trans_lt
    ((Nat.mul_lt_mul_of_pos_left less (by decide : 0 < 1729)).trans_le funds))

theorem small (inv : Inv P) (funds : Funds b B) (low : Below cost P b)
    (p : 0 < x) (cash : 1917*x ≤ B) : P x ↔ P 1 := by
  apply Row314CommonSparse.interval inv low p
  rw [show 1917*(L*(1729*x))=1729*(L*(1917*x)) by ring]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ cash)).trans funds

/-- Even factors are removed by changing the phase. The final call
on an odd factor uses an earlier point on the ordinary orbit. -/
theorem at_root (inv : Inv P) (funds : Funds b B) (low : Below cost P b)
    (p : 0 < w) (fit : Fits B w) : P (root w) ↔ P 1 := by
  have pay:=pool funds low
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    by_cases odd : w%2=1
    · have price : 3*(3^39*w) ≤ 88*B := by
        unfold Fits at fit
        omega
      have h:=PowerCycleBudget.zero inv pay p (reserve fit) odd
        (by decide : 39 ≤ 39) price 0
      rw [pow_zero,one_mul] at h
      exact h.symm.trans (small inv funds low (by positivity) fit)
    obtain ⟨v,rfl⟩ : ∃ v, w=2*v := ⟨w/2,by omega⟩
    have vp : 0 < v := by omega
    have lt : v < 2*v := by omega
    have h : Fits B v := (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ lt.le)).trans fit
    have r : 3^42*v ≤ 176*B := by
      have turn:=reserve h
      norm_num at turn ⊢
      omega
    have step:=PowerCycleBudget.two inv pay vp (reserve h) (by decide : 41 ≤ 42) r
    have link:=PowerCycleBudget.toEven inv (3^41*v)
    rw [show 3*(3^41*v)=3^42*v by rw [←Nat.mul_assoc];rfl,
        show 2*(3^41*v)=3^41*(2*v) by ac_rfl] at link
    exact link.trans (step.trans (ih v lt vp h))

theorem phase (inv : Inv P) (funds : Funds b B) (low : Below cost P b)
    (p : 0 < w) (fit : Fits B w) (hit : Zone B w x) : P x ↔ P 1 :=
  (PowerCycleBudget.join inv (pool funds low) p (reserve fit) hit).trans
    (at_root inv funds low p fit)

/-- A concrete terminal for any path paid strictly below b. -/
def Terminal (b x : ℕ) :=
  x=1 ∨ ∃ B, Funds b B ∧ ((0 < x ∧ 1917*x ≤ B) ∨ ∃ w, 0 < w ∧ Fits B w ∧ Zone B w x)

def Exit (b x : ℕ) :=
  ∃ y, Path cost (cost b) x y ∧ Terminal b y

theorem enter (hit : Terminal b x) : Exit b x := ⟨x,Relation.EqvGen.refl _,hit⟩

theorem travel (k : ℕ) (hit : Terminal b (shortcutStep^[k] x)) : Exit b x :=
  ⟨_,Row314FundedBasin.of_meets ⟨k,0,rfl⟩,hit⟩

theorem done (inv : Inv P) (low : Below cost P b) (hit : Exit b x) : P x ↔ P 1 := by
  obtain ⟨y,path,l⟩:=hit
  apply (label inv low path).trans
  rcases l with rfl|⟨B,funds,cash⟩
  · exact Iff.rfl
  rcases cash with ⟨p,v⟩|⟨w,p,fit,z⟩
  · exact small inv funds low p v
  exact phase inv funds low p fit z

theorem paid (l : Exit b b) (u : Exit b (9*b-1)) : Paid b :=
  fun _ inv low => (done inv low l).trans (done inv low u).symm

theorem moved (h : Moved b) : Funds b b := by
  rw [Funds,h.exact_cost]
  exact Nat.mul_le_mul_right _ (by decide)

theorem unmarked (h : b%576=82) (fee : L*b ≤ old b) : Funds b b := by
  rw [Funds,Row314CommonSparse.protected_at (by omega : b%144≠10)]
  exact Nat.mul_le_mul_left _ fee

/-- This is valid for every positive caller that can afford its
own original linear fee, regardless of its old mark. -/
theorem full (p : 0 < b) (tag : b%3^46=1) (funds : Funds b b) : Exit b b := by
  by_cases base : b=1
  · exact enter (.inl base)
  obtain ⟨w,e⟩ : ∃ w, b=1+3^46*w := ⟨b/3^46,by omega⟩
  have wp : 0 < w := by omega
  have fit : Fits b w := by
    unfold Fits
    rw [←Nat.mul_assoc]
    exact (Nat.mul_le_mul_right w (by decide +kernel : 1917*3^39 ≤ (3:ℕ)^46)).trans (by omega)
  have zone : Zone b w b := by
    have z:=Zone.atOne (B:=b) (w:=w) 0 46 (by decide) (by rw [pow_zero,one_mul];omega)
    simpa only [pow_zero,one_mul,←e] using z
  exact enter (.inr ⟨b,funds,Or.inr ⟨w,wp,fit,zone⟩⟩)

open PowerCycleLifts (Ready)
variable {c k r : ℕ}

theorem ready (h : Ready x k) : Exit b x := by
  rcases h with h|h
  · exact travel k (.inl h)
  apply travel (k+1)
  rw [Function.iterate_succ_apply',h]
  exact .inl (by decide)

/-- A complete center and an independent displacement, measured at b. -/
theorem lift (funds : Funds b B) (pos : 0 < c) (h : Ready c k)
    (e : x=c+2^k*(2^a*(3^r*w))) (size : x ≤ 9*B)
    (deep : 81 ≤ a+2*(shortcutOddCount k c+r))
    (fit : Fits B w) : Exit b x := by
  by_cases wp : 0 < w
  · apply travel k
    rw [e,shortcutIterate_add_pow]
    refine .inr ⟨B,funds,.inr ⟨w,wp,fit,PowerCycleLifts.zone h deep ?_⟩⟩
    have raw : shortcutSlope k c*c ≤ 2^k*2 :=
      (shortcutSlope_mul_le_shortcutIterate k c).trans
        (Nat.mul_le_mul_left _ (by unfold Ready at h;omega))
    have slope : shortcutSlope k c ≤ 2*2^k := by
      have f := (Nat.mul_le_mul_left (shortcutSlope k c) pos).trans raw
      omega
    apply (Nat.mul_le_mul_right _ slope).trans
    rw [Nat.mul_assoc]
    omega
  have g : x=c := by rw [e,show w=0 by omega];simp
  exact g.symm ▸ ready h

/-- For a binary window the caller can afford the cofactor directly. -/
theorem binary (funds : Funds b B) (pos : 0 < c) (h : Ready c k)
    (e : x=c+2^(k+81)*w) (size : x ≤ 9*B) : Exit b x := by
  have big : 9*(1917*3^39) ≤ 2^(k+81) := by
    exact (by decide +kernel : 9*(1917*(3:ℕ)^39) ≤ 2^81).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have f:=Nat.mul_le_mul_right w big
  rw [Nat.mul_assoc,Nat.mul_assoc] at f
  exact lift (w:=w) (a:=81) (r:=0) funds pos h
    (by rw [e,pow_add,Nat.mul_assoc];simp) size (by omega)
    (by unfold Fits;omega)

theorem ternary (funds : Funds b B) (pos : 0 < c) (h : Ready c k)
    (e : x=c+2^k*(3^48*w)) (size : x ≤ 9*B) : Exit b x := by
  have f : 9*(1917*(3^39*w)) ≤ 2^k*(3^48*w) := by
    rw [←Nat.mul_assoc,←Nat.mul_assoc,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ ((by decide +kernel : 9*1917*(3:ℕ)^39 ≤ 3^48).trans
      (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos k)))
  exact lift (w:=w) (a:=0) (r:=48) funds pos h
    (by simpa using e) size (by omega) (by unfold Fits;omega)

def Window (B x : ℕ) :=
  ∃ c k a r w, 0 < c ∧ Ready c k ∧ x=c+2^k*(2^a*(3^r*w)) ∧
    81 ≤ a+2*(shortcutOddCount k c+r) ∧ Fits B w

theorem pair (funds : Funds b b) (lo : Window b b) (hi : Window b (9*b-1)) : Paid b := by
  obtain ⟨_,_,_,_,_,p,h,e,d,f⟩:=lo
  obtain ⟨_,_,_,_,_,p',h',e',d',f'⟩:=hi
  exact paid (lift funds p h e (by omega) d f) (lift funds p' h' e' (by omega) d' f')

theorem mixed (funds : Funds b b) (p : 0 < b) (lo : b%3^46=1)
    (pos : 0 < c) (h : Ready (9*c-1) k)
    (e : b=c+2^(k+81)*w) : Paid b := by
  apply paid (full p lo funds)
  apply binary (w:=9*w) funds (by omega) h _ (by omega)
  rw [e,show 2^(k+81)*(9*w)=9*(2^(k+81)*w) by ring]
  omega

theorem ordinary (funds : Funds b B) (k : ℕ) (p : 0 < shortcutStep^[k] x)
    (cash : 1917*shortcutStep^[k] x ≤ B) : Exit b x :=
  travel k (.inr ⟨B,funds,.inl ⟨p,cash⟩⟩)

theorem split (funds : Funds b b) (p : 0 < b) (lo : b%3^46=1)
    (k : ℕ) (u : 0 < shortcutStep^[k] (9*b-1))
    (cash : 1917*shortcutStep^[k] (9*b-1) ≤ b) : Paid b :=
  paid (full p lo funds) (ordinary funds k u cash)

#print axioms reserve
#print axioms pool
#print axioms small
#print axioms at_root
#print axioms phase
#print axioms enter
#print axioms travel
#print axioms done
#print axioms paid
#print axioms moved
#print axioms unmarked
#print axioms full
#print axioms ready
#print axioms lift
#print axioms binary
#print axioms ternary
#print axioms pair
#print axioms mixed
#print axioms ordinary
#print axioms split
end CollatzConjecture.PowerSparseCycle
