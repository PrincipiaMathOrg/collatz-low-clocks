import Collatz.Ledger.PowerDepth13Both

/-!
# Floor paths at an adjustable tariff
The same certificate can be used at any schedule in which all helpers
cost at most K times stock and the buyer is worth at least L*b.
-/
namespace CollatzConjecture.PowerTariffPaths
open ThreeLowPairRank (Q)
open Row314CommonRank (Below)
open Row314CriticalOriginal (L)
open Row314CostedPointed (K)
open Row314CriticalTransfer (Inv)
open Row314BatchRetainedShield (stock)
open PowerThreadTernary (Token Fits Route floor sub sub_value)
open PowerThreadProof (Book Tree)
open PowerGate504Fast (test fromWords)
open ThreeHeightSixGateCertificates (Form value)
open AffineHelperChain (Chain)
open private mod_val avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxHeartbeats 20000000
set_option maxRecDepth 60000
set_option exponentiation.threshold 4096
variable {W : ℕ → ℕ} {P : ℕ → Prop} {b : Form} {n : ℕ}

def Funded (c : ℕ) := ∀ W : ℕ → ℕ, (∀ d, W d≤K*stock d) → L*c ≤ W c →
   ∀ P : ℕ → Prop, Row314CriticalTransfer.Inv P → Below W P c → Q P c

theorem charge {r : Token} (ok : r.hop.Valid) (fit : Fits b r)
    (ceiling : ∀ d, W d≤K*stock d) (high : L*value b n ≤ W (value b n)) :
    0<value r.hop.form n ∧ value r.hop.form n%9=1 ∧ W (value r.hop.form n)<W (value b n) := by
  obtain ⟨lo,flat,safe,lt,le⟩:=fit
  have five:=mod_val _ n _ _ lo flat
  have small : value r.hop.form n<2^30*value b n := by
    unfold value
    rw [Nat.mul_add,←Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le lt (Nat.mul_le_mul_right n le)
  refine ⟨ok.1.trans_le (Nat.le_add_right ..),by omega,lt_of_le_of_lt (ceiling _) ?_⟩
  refine lt_of_lt_of_le ?_ high
  rw [floor five (r.duty n) (avoids_at safe n),L,Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left small (Nat.succ_pos _)

theorem literal {k l : ℕ} {rs : List Token} (ok : Route b k l rs) (n : ℕ) :
    Funded (value b n) := by
  intro W ceiling high P inv hyp
  refine Chain.pay (W:=W) inv ok.1 n ?_ hyp
  intro h hm
  have valid : h.Valid := of_decide_eq_true (List.all_eq_true.mp ok.1.2.2.2.1 h hm)
  change h ∈ rs.map Token.hop at hm
  obtain ⟨r,hr,rfl⟩:=List.mem_map.mp hm
  exact charge valid (of_decide_eq_true (List.all_eq_true.mp ok.2 r hr)) ceiling high

theorem recover {c : ℕ} (p : PowerThreadTernary.Covered c) : Funded c := by
  obtain ⟨_,_,_,t,k,l,rs,_,rfl,ok⟩:=p
  exact literal ok t

def Holds (f : Form) (r m : ℕ) := ∀ t, Funded (value f (r+m*t))

theorem split {f : Form} {r m : ℕ}
    (a : Holds f r (3*m)) (b : Holds f (r+m) (3*m)) (c : Holds f (r+2*m) (3*m)) :
    Holds f r m := by
  intro t
  obtain ⟨k,h|h|h⟩:=PowerThreadLine.trits t
  · rw [h,show r+m*(3*k)=r+3*m*k by ring]
    exact a k
  · rw [h,show r+m*(1+3*k)=r+m+3*m*k by ring]
    exact b k
  rw [h,show r+m*(2+3*k)=r+2*m+3*m*k by ring]
  exact c k

theorem part {f : Form} {r m k : ℕ} (book : Book) (t : Tree)
    (valid : test (fromWords book) f k r m t=true) : Holds f r m := by
  induction t generalizing r m with
  | path y =>
    simp only [test,decide_eq_true_eq] at valid
    obtain ⟨a,b⟩:=PowerGate504Fast.convert valid
    intro j
    rw [show value f (r+m*j)=value (sub f ⟨r,m⟩) j from (sub_value f ⟨r,m⟩ j).symm]
    exact literal b j
  | three a b c ha hb hc =>
    simp only [test,Bool.and_eq_true] at valid
    exact split (ha valid.1.1) (hb valid.1.2) (hc valid.2)

#print axioms charge
#print axioms literal
#print axioms recover
#print axioms part
end CollatzConjecture.PowerTariffPaths
