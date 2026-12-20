import Collatz.Community.Ledger.Cell28Triangle
namespace CollatzConjecture.Cell28CrossLoop
open Function
open Original54HeightOneBook (pair)
open private lift from Collatz.Community.Ledger.Original54HeightOneBook
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

def helper (w : ℕ) := 571723570+301989888*w

private theorem pump (a : ℕ) (step : ∀ u,shortcutStep^[2] (a+4*u)=a+3*u)
    (j q : ℕ) : shortcutStep^[2*j] (a+4^j*q)=a+3^j*q := by
  induction j generalizing q with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ,iterate_add_apply,pow_succ,pow_succ,
      show 4^j*4*q=4*(4^j*q) by ring,step,
      show 3*(4^j*q)=4^j*(3*q) by ring,ih]
    congr 1
    ring

theorem contacts (t j m w : ℕ) (x : Cell28Triangle.x t=11+1024*(4^j*m))
    (phase : 27*(3^j*m)=4065589829+2147483648*w) :
    shortcutStep^[61+2*j] (TwoHelperCatalog.B 4 t)=9*helper w-1 ∧
    shortcutStep^[61+2*j] (9*TwoHelperCatalog.B 4 t-1)=helper w := by
  obtain ⟨by0,bx0⟩:=Cell28Triangle.endpointsB t
  have entryX:=lift (by decide +kernel : pair 9 0 11 2 1024 162) (4^j*m)
  have entryY:=lift (by decide +kernel : pair 9 0 128 1 9216 54) (4^j*m)
  have low (u : ℕ) : shortcutStep^[2] (1+4*u)=1+3*u :=
    lift (by decide +kernel : pair 2 0 1 1 4 3) u
  have high (u : ℕ) : shortcutStep^[2] (2+4*u)=2+3*u :=
    lift (by decide +kernel : pair 2 0 2 2 4 3) u
  let v:=63524841+33554432*w
  have endLo:=lift (by decide +kernel : pair 7 0 11 8 128 81) v
  have endHi:=lift (by decide +kernel : pair 7 0 32 1 384 9) v
  have p : 27*(3^j*m)=5+64*v := by dsimp [v];omega
  have yp : Cell28Triangle.y t=128+9216*(4^j*m) := by unfold Cell28Triangle.y;rw [x];omega
  rw [show 61+2*j=7+(2*j+(9+45)) by omega]
  simp only [iterate_add_apply,by0,bx0,yp,x,entryY,entryX,iterate_zero,id_eq]
  rw [show 54*(4^j*m)=4^j*(54*m) by ring,show 162*(4^j*m)=4^j*(162*m) by ring,
    pump 1 low,pump 2 high,show 3^j*(54*m)=2*(27*(3^j*m)) by ring,
    show 3^j*(162*m)=6*(27*(3^j*m)) by ring,p]
  rw [show 1+2*(5+64*v)=11+128*v by omega,show 2+6*(5+64*v)=32+384*v by omega,endLo,endHi]
  change 8+81*v=9*helper w-1 ∧ 1+9*v=helper w
  dsimp [v,helper]
  omega

theorem geometry (t j m w : ℕ) (x : Cell28Triangle.x t=11+1024*(4^j*m))
    (phase : 27*(3^j*m)=4065589829+2147483648*w) :
    0<helper w ∧ helper w%9=1 ∧ helper w%2304=2098 ∧ helper w%9437184≠6010930 ∧
    helper w%301989888=571723570%301989888 ∧ helper w<TwoHelperCatalog.B 4 t := by
  have bound:=Nat.mul_le_mul_right m (Nat.pow_le_pow_left (by decide : 3≤4) j)
  change 458780416876107908+12157665459056928801*t=_ at x
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ helper w<19051242651603663922+504857282956046106624*t
  unfold helper
  omega

theorem purchase {W : ℕ→ℕ} {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    (t j m w : ℕ) (x : Cell28Triangle.x t=11+1024*(4^j*m))
    (phase : 27*(3^j*m)=4065589829+2147483648*w)
    (price : W (helper w)<W (TwoHelperCatalog.B 4 t))
    (below : TriplingAgreementBelowWith W P (TwoHelperCatalog.B 4 t)) :
    TwoHelperRankReplay.Q P (TwoHelperCatalog.B 4 t) := by
  obtain ⟨lo,hi⟩:=contacts t j m w x phase
  have a:=OriginalGate54Contacts.labels inv (61+2*j) (TwoHelperCatalog.B 4 t)
  have b:=OriginalGate54Contacts.labels inv (61+2*j) (9*TwoHelperCatalog.B 4 t-1)
  rw [lo] at a
  rw [hi] at b
  obtain ⟨pos,unit,_⟩:=geometry t j m w x phase
  exact a.trans ((below _ pos unit price).symm.trans b.symm)

#print axioms contacts
#print axioms geometry
#print axioms purchase
end CollatzConjecture.Cell28CrossLoop
