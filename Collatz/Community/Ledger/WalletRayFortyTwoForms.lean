import Collatz.Community.Ledger.WalletProfileSlopes
namespace CollatzConjecture.WalletRayFortyTwoForms
open WalletWholeH1 (b low high)
open private baseSix from Collatz.Community.Ledger.WalletWholeH1
set_option maxRecDepth 10000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 9000
def q (R : ℕ) :=46916267171+2^24*2187*R
def B (R : ℕ) :=27023769890578+21134460321792*R
def n (R : ℕ) :=40125677255+31381059609*R
theorem original (R : ℕ) : b (q R)=B R:=by dsimp [b,q,B];omega
theorem chart (R : ℕ) :
    shortcutStep^[24] (low (q R))=n R ∧ shortcutSlope 24 (low (q R))=3^9 ∧
    shortcutStep^[24] (high (q R))=3*n R-4 ∧ shortcutSlope 24 (high (q R))=3^8 :=by
  have l : low (q R)=34201958767766+2^24*(1594323*R):=by dsimp [low,q];omega
  have h : high (q R)=307817628909866+2^24*(14348907*R):=by dsimp [high,q];omega
  rw [l,h,shortcutIterate_add_pow,shortcutIterate_add_pow,WalletProfileSlopes.periodic,WalletProfileSlopes.periodic,
    show shortcutStep^[24] 34201958767766=40125677255 by decide +kernel,
    show shortcutSlope 24 34201958767766=3^9 by decide +kernel,
    show shortcutStep^[24] 307817628909866=120377031761 by decide +kernel,
    show shortcutSlope 24 307817628909866=3^8 by decide +kernel]
  dsimp [n];omega
theorem raw (R : ℕ) : shortcutStep^[30] (B R)=n R ∧ shortcutStep^[30] (9*B R-1)=3*n R-4 :=by
  rw [←original,show 30=24+6 by decide,Function.iterate_add_apply (m:=24) (n:=6),
    Function.iterate_add_apply (m:=24) (n:=6),(baseSix (q R)).1,(baseSix (q R)).2]
  exact ⟨(chart R).1,(chart R).2.2.1⟩
def Expensive (R : ℕ) :=9 ≤ shortcutSlope 4 (n R) ∨ 3 ≤ shortcutSlope 4 (3*n R-4)
instance (R : ℕ) : Decidable (Expensive R):=by unfold Expensive;infer_instance
private theorem tiny : ∀ r : Fin 16,Expensive r:=by decide_cbv
theorem blocked (R : ℕ) : 3^11 ≤ shortcutSlope 28 (low (q R)) ∨ 3^9 ≤ shortcutSlope 28 (high (q R)) :=by
  let a:=R%16
  let k:=R/16
  have add : a+16*k=R:=Nat.mod_add_div ..
  have ll : n R=n a+2^4*(31381059609*k):=by dsimp [n];omega
  have hh : 3*n R-4=(3*n a-4)+2^4*(94143178827*k):=by dsimp [n];omega
  obtain ⟨l,sl,h,sh⟩:=chart R
  rw [show 28=24+4 by decide,WalletProfileSlopes.product,WalletProfileSlopes.product,l,h,sl,sh,ll,
    WalletProfileSlopes.periodic]
  have pr : shortcutSlope 4 (3*(n a+2^4*(31381059609*k))-4)=shortcutSlope 4 (3*n a-4):=by
    rw [←ll,hh,WalletProfileSlopes.periodic]
  rw [pr]
  rcases tiny ⟨a,Nat.mod_lt _ (by decide)⟩ with low|high
  · change 9 ≤ shortcutSlope 4 (n a) at low;left;omega
  · change 3 ≤ shortcutSlope 4 (3*n a-4) at high;right;omega
#print axioms blocked
#print axioms raw
end CollatzConjecture.WalletRayFortyTwoForms
