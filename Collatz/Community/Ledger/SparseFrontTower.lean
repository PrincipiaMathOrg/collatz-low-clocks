import Collatz.Community.Ledger.SparseFrontPrice
import Collatz.Community.Ledger.SparseBranchBlocks
namespace CollatzConjecture.SparseFrontTower
open Function SparseReverseBlocks SparseFrontPrice SparseAddressBound
open SparseBranchBlocks (index Live)
set_option maxRecDepth 26000
set_option maxHeartbeats 1450000

def span (M : ℕ) := 4*M+100
def Z (k j : ℕ) := shortcutStep^[j] (shortcutStep^[3] (9*buyer k-1))
def Contact (M k : ℕ) := ∃ y m j, j ≤ span M ∧ 0<y ∧ 196609*y≤buyer k ∧
  shortcutStep^[m] y=Z k j ∧ shortcutOddCount m y≤M+6+j

theorem extend (m i y : ℕ) : shortcutOddCount (i+m) y ≤ shortcutOddCount m y+i := by
  induction m generalizing y with
  | zero => simpa [shortcutOddCount] using shortcutOddCount_le i y
  | succ m ih =>
    rw [←Nat.add_assoc,shortcutOddCount,shortcutOddCount]
    have := ih (shortcutStep y)
    omega

theorem foot (k : ℕ) : shortcutStep^[3] (9*buyer k-1)=6*tower k-1 := by
  have e:=shortcutIterate_add_pow 3 89 (162*k)
  unfold buyer tower
  rw [show 9*(10+144*k)-1=89+2^3*(162*k) by omega,e,
    show shortcutStep^[3] 89=101 by decide,show shortcutSlope 3 89=9 by decide]
  omega

theorem top {M k : ℕ} (f : Fits M k) :
    0<Z k (span M) ∧ 2^span M*(Z k (span M)+1)=3^span M*(6*tower k) := by
  obtain ⟨c,hc⟩:=f.1
  change tower k=2^span M*c at hc
  have cp : 0<c := by
    by_contra! h
    rw [show c=0 by omega,mul_zero] at hc
    unfold tower at hc;omega
  have a : 1<3^span M*(6*c) := lt_of_lt_of_le (by omega : 1<6*c) (Nat.le_mul_of_pos_left _ (by positivity))
  unfold Z
  rw [foot,hc,show 6*(2^span M*c)=2^span M*(6*c) by ring,
    (Row314HeavyEscape.ascent (span M) (6*c) (by omega)).1,Nat.sub_add_cancel (by omega)]
  exact ⟨by omega,by ring⟩

theorem large {M k : ℕ} (f : Fits M k) :
    3^span M*(10*buyer k+3^(M+6))≤2^span M*(Z k (span M)+1) := by
  have lo:=(SparseDigitBlocks.height f).1
  have bound : 10*3^(M+6)≤buyer k := by
    calc
      _ ≤ 2^4*4^(M+6) := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)
      _ = 2^(4+2*(M+6)) := by rw [pow_add (2:ℕ) 4,pow_mul];rfl
      _ ≤ 2^(4*M+99) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := lo
  rw [(top f).2];apply Nat.mul_le_mul_left
  unfold buyer tower at *;omega

theorem charge {M k : ℕ} (f : Fits M k) (h : Contact M k) :
    Can (price (span M)) (M+6+span M) (Z k (span M)) := by
  obtain ⟨y,m,j,l,yp,pay,path,budget⟩:=h
  apply priced (top f).1 yp (large f) pay (m:=span M-j+m)
  · rw [iterate_add_apply,path,Z,←iterate_add_apply,Nat.sub_add_cancel l];rfl
  have t:=extend m (span M-j) y
  omega

theorem graph {N H r : ℕ} (live : Live N H r) {i : ℕ} (sm : i<3^N) :
    let L:=span (N+H)
    Z (index N H r i) L=Z (index N H r 0) L+3^(L+6+H)*(2*i) := by
  have a:=(top (live i sm).1).2
  have b:=(top (live 0 (by positivity)).1).2
  dsimp only
  apply Nat.eq_of_mul_eq_mul_left (show 0<2^span (N+H) by positivity)
  have eq : tower (index N H r i)=tower (index N H r 0)+243*(3^H*(2^span (N+H)*i)) := by
    unfold index tower;change 17+243*(3^H*(r+2^span (N+H)*i))=_;ring
  rw [eq,mul_add,mul_add,Nat.mul_one] at a
  rw [mul_add,Nat.mul_one] at b
  rw [mul_add,pow_add,pow_add]
  linear_combination a-b

#print axioms extend
#print axioms top
#print axioms charge
#print axioms graph
end CollatzConjecture.SparseFrontTower
