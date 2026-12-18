import Collatz.Community.Ledger.RayFortyTariffs
namespace CollatzConjecture.RayFortyCap
open RayFortyReturns RayFortyTariffs
set_option maxRecDepth 30000
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 8192

def base : ℕ := 985396197313679713038786429090260988109145643333612735294308052108841611566674913189537905706532864+1

def Enough (w : List Bool) := 2^4096≤base*(2^30*(5387*credit w))

theorem fast (n : ℕ) (h : 1327≤n) : Enough (sixes n) := by
  unfold Enough
  rw [(powers ..).1]
  have e : 2^4096≤base*(2^30*(5387*7^1327)) := by decide +kernel
  exact e.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide) h))))

theorem all_order {w : List Bool} (h : 2351≤w.length) : Enough w := by
  have e : 2^4096≤base*(2^30*(5387*3^2351)) := by decide +kernel
  exact e.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    ((Nat.pow_le_pow_right (by decide) h).trans (lower w)))))

theorem universal {w : List Bool} (h : Enough w) {d v : ℕ} (tr : Trace w (E v) d)
    {W : ℕ → ℕ} (buy : W (B v)=base*(2^30*B v)) (price : W d≤2^4096*d) :
    Row314CommonRank.Paid W (ix v) := by
  have fit : W d ≤ base*(2^30*(5387*credit w)*d) := by
    rw [←mul_assoc]
    exact price.trans (Nat.mul_le_mul_right _ h)
  exact paid tr (by decide : 0<base) buy fit le_rfl

theorem whole {w : List Bool} (h : Enough w) :
    ∃ p, p < 2^clock w ∧ ∀ z : ℕ, ∀ W : ℕ → ℕ,
      W (B (p+2^clock w*z))=base*(2^30*B (p+2^clock w*z)) →
      (∀ x, W x≤2^4096*x) → Row314CommonRank.Paid W (ix (p+2^clock w*z)) := by
  obtain ⟨p,hp,t⟩:=occurs w 0 0 (by decide)
  simp only [Nat.add_zero] at hp t
  refine ⟨p,hp,?_⟩
  intro z W buy bound
  obtain ⟨d,tr,_⟩:=t z
  exact universal h tr buy (bound d)

theorem distinct {x d d' : ℕ} {w w' : List Bool} (a : Trace w x d) (b : Trace w' x d')
    (eq : w.length=w'.length) : w=w' := by
  induction w generalizing w' x with
  | nil => cases w' <;> simp_all
  | cons k w ih =>
    cases w' with
    | nil => simp at eq
    | cons l u =>
      obtain ⟨p,xp,t⟩:=a
      obtain ⟨q,xq,s⟩:=b
      have id : k=l ∧ p=q := by
        cases k <;> cases l <;> norm_num [input,residue,width] at xp xq ⊢ <;> omega
      obtain ⟨rfl,rfl⟩:=id
      exact congrArg (List.cons k) (ih t s (by simpa using eq))

#print axioms fast
#print axioms all_order
#print axioms whole
#print axioms distinct
end CollatzConjecture.RayFortyCap
