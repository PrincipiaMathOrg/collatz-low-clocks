import Collatz.Community.Ledger.OneFamilySparseTernaryRefinement
import Collatz.Community.Ledger.OneFamilySparseCofinal243Ports

namespace CollatzConjecture.OneFamilySparseFourClockTritRefinement
open HeightOneTernaryRefinement TriplingOneFamilySparseRequests
open OneFamilyChainEndToEnd (V label_iterate)
open private port from Collatz.Community.Ledger.OneFamilySparseTernaryRefinement
open private row from Collatz.Community.Ledger.OneFamilySparse15063Direct

private theorem paid (v l u : ℕ)
    (lo : IncomingAt 18 l (10+144*v) (2+27*v))
    (hi : IncomingAt 18 u (10+144*v) (152+2187*v))
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (10+144*v)) : Q P (10+144*v) := by
  have left := label_iterate inv 4 (10+144*v)
  have right := label_iterate inv 4 (89+1296*v)
  rw [row 10 144 4 2 27 v (by decide) (by decide +kernel)] at left
  rw [row 89 1296 4 152 2187 v (by decide) (by decide +kernel)] at right
  change P (10+144*v) ↔ P (9*(10+144*v)-1)
  rw [show 9*(10+144*v)-1=89+1296*v by omega]
  exact (left.trans (port inv below lo)).trans (right.trans (port inv below hi)).symm

/-- Uniform continuation at the actual fourth-clock heads, with the budget of
the least original buyer and of every further lift of the same trit class. -/
theorem every_progression (v s g : ℕ) (unit : g%3≠0) :
    ∃ r<3^(35*s+399), ∃ l≤9*s+65, ∃ u≤54*s+586, ∀ j,
      let x := v+3^s*g*(r+3^(35*s+399)*j)
      let B := 10+144*x
      IncomingAt 18 l B (2+27*x) ∧ IncomingAt 18 u B (152+2187*x) ∧
      ∀ P : ℕ → Prop, (∀ n,P n ↔ P (shortcutStep n)) →
        TriplingAgreementBelowWith V P B → Q P B := by
  let h := oneWidth (s+3) 18
  let f := oneWidth (s+7+h) 22
  have width : 35*s+399=h+f := by dsimp [f,h,oneWidth];omega
  obtain ⟨a,ha,l,hl,first⟩ := one_port (2+27*v) g (s+3) 18 (by omega) (by omega) unit
  let t0 := v+3^s*g*a
  obtain ⟨b,hb,u,hu,second⟩ := one_port (152+2187*t0) g (s+7+h) 22 (by omega) (by omega) unit
  rw [width]
  refine ⟨a+3^h*b,?_,l,?_,u,?_,?_⟩
  · calc
      _ < 3^h + 3^h*b := Nat.add_lt_add_right ha _
      _ = 3^h*(b+1) := by ring
      _ ≤ 3^h*3^f := Nat.mul_le_mul_left _ hb
      _ = 3^(h+f) := (pow_add _ _ _).symm
  · dsimp [oneWidth] at hl;omega
  · dsimp [h,oneWidth] at hu;omega
  intro j
  let z := b+3^f*j
  let x := v+3^s*g*(a+3^h*b+3^(h+f)*j)
  let B := 10+144*x
  have low : 2+27*x=(2+27*v)+3^(s+3)*g*(a+3^h*z) := by
    dsimp [x,z]; rw [pow_add,pow_add (3:ℕ) s 3];ring
  have upper : 152+2187*x=(152+2187*t0)+3^(s+7+h)*g*(b+3^f*j) := by
    dsimp [x,t0];rw [pow_add (3:ℕ) h f,pow_add (3:ℕ) (s+7) h,pow_add (3:ℕ) s 7];ring
  obtain ⟨A,pA,cA,mA⟩ := (first z).input
  obtain ⟨D,pD,cD,mD⟩ := (second j).input
  rw [←low] at cA mA
  rw [←upper] at cD mD
  have lc : IncomingAt 18 l B (2+27*x) := ⟨⟨A,pA,by dsimp [B];omega,mA⟩⟩
  have rc : IncomingAt 18 u B (152+2187*x) := ⟨⟨D,pD,by dsimp [B];omega,mD⟩⟩
  exact ⟨lc,rc,fun _ inv be => paid x l u lc rc inv be⟩

#print axioms every_progression
end CollatzConjecture.OneFamilySparseFourClockTritRefinement
