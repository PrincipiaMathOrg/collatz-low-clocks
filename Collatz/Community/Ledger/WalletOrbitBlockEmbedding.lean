import Collatz.Community.Ledger.WalletUniformTernaryPhase
import Collatz.Community.Ledger.WalletInverseOddGrowth
import Collatz.Community.Ledger.WalletThickOrbitBasins
namespace CollatzConjecture.WalletOrbitBlockEmbedding
open WalletWholeWindow (T)
open WalletThickOrbitBasins (FirstAt)
abbrev UnitTarget := { y : ℕ // Odd y ∧ ¬3∣y }

private theorem positive (y : UnitTarget) : 0<y.val :=by obtain ⟨v,eq⟩:=y.property.1;omega

private theorem separated {s a b i j : ℕ} (p : i<s) (q : j<s)
    (eq : s*a+i=s*b+j) : a=b :=by
  by_contra! n
  rcases lt_or_gt_of_ne n with h|h
  · have u:=Nat.mul_le_mul_left s (show a+1≤b from h)
    rw [Nat.mul_add,Nat.mul_one] at u;omega
  · have u:=Nat.mul_le_mul_left s (show b+1≤a from h)
    rw [Nat.mul_add,Nat.mul_one] at u;omega

theorem embedding (L m s H : ℕ) (mp : 0 < m) :
    ∃ (C : ℕ) (start clk : UnitTarget → ℕ),Function.Injective start ∧
    ∀ y,H ≤ start y ∧ start y≤C*y.val ∧ clk y≤C ∧ start y ≡ s [MOD m] ∧
      ∀ i≤L,FirstAt (start y+i) y.val (clk y) :=by
  classical
  obtain ⟨f,r,fd,_,join⟩:=WalletWholeWindow.extend (L+2*m) (2*m) 0
  let A:=T^[f] r
  let p:=3^(shortcutOddCount f r)
  have pp : 0<p :=by dsimp [p];positivity
  have au : shortcutOddCount f r=0 ∨ ¬3∣A :=by
    by_cases h : 3∣A
    · exact Or.inl (WalletWholeWindow.endpoint f r h).2
    · exact Or.inr h
  obtain ⟨E,all⟩:=WalletUniformTernaryPhase.bound _ A (A+p*(H+2)) au
  choose e minE maxE residue using fun y : UnitTarget => all y.val y.property.2
  have bright (y : UnitTarget) : A+p*((H+2)*y.val) ≤ 2^(e y)*y.val :=by
    have lower : A+p*(H+2)≤2^(e y) :=(minE y).trans (Nat.lt_two_pow_self.le)
    have x:=Nat.mul_le_mul_right y.val lower
    rw [Nat.add_mul,Nat.mul_assoc] at x
    have grow:=Nat.le_mul_of_pos_right A (positive y)
    omega
  have divis (y : UnitTarget) : p ∣ 2^(e y)*y.val-A :=by
    exact (Nat.modEq_iff_dvd' (by have:=bright y;omega)).mp (residue y).symm
  choose u certificate using divis
  have endpoint (y : UnitTarget) : A+p*u y=2^(e y)*y.val :=by
    have:=bright y;have:=certificate y;omega
  have roomy (y : UnitTarget) : H+y.val+1 ≤ u y :=by
    have usable : (H+2)*y.val≤u y :=Nat.le_of_mul_le_mul_left
      (show p*((H+2)*y.val) ≤ p*u y by have:=endpoint y;have:=bright y;omega) pp
    have hh:=Nat.le_mul_of_pos_right H (positive y)
    have yp:=positive y
    rw [Nat.add_mul] at usable;omega
  let root := fun y : UnitTarget=>r+2^f*u y
  choose v vcap phase using fun y=>WalletThickOrbitBasins.offset (root y) m s mp
  let start := fun y=>root y+v y
  let C := r+2*m+2^f*2^E+E+f
  refine ⟨C,start,fun y=>e y+f,?_,?_⟩
  · intro x y eq
    have sep : 2*m<2^f :=Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) fd)
    have same:=separated ((vcap x).trans_lt sep) ((vcap y).trans_lt sep)
      (show 2^f*u x+v x=2^f*u y+v y by dsimp [start,root] at eq;omega)
    apply Subtype.ext
    apply WalletInverseOddGrowth.odd_core x.property.1 y.property.1
    rw [←endpoint,←endpoint,same]
  intro y
  have yp:=positive y
  have room:=roomy y
  have ur : u y≤root y :=by have:=Nat.le_mul_of_pos_left (u y) (Nat.two_pow_pos f);dsimp [root];omega
  have umax : u y ≤ 2^E*y.val :=by
    have less:=Nat.le_mul_of_pos_left (u y) pp
    have edge:=endpoint y
    exact (show u y≤2^(e y)*y.val by omega).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (maxE y)))
  have cost : start y≤C*y.val :=by
    have phys:=Nat.mul_le_mul_left (2^f) umax
    have fixed:=Nat.le_mul_of_pos_right (r+2*m) yp
    have sub : (r+2*m+2^f*2^E)*y.val≤C*y.val :=Nat.mul_le_mul_right _ (by dsimp [C];omega)
    apply le_trans _ sub
    rw [Nat.add_mul,Nat.mul_assoc]
    dsimp [start,root]
    have:=vcap y;omega
  refine ⟨by dsimp [start];omega,cost,by dsimp [C];have:=maxE y;omega,phase y,?_⟩
  intro i il
  have atf : T^[f] (start y+i)=2^(e y)*y.val :=by
    have visit:=join (v y+i) (by have:=vcap y;omega) (u y)
    change T^[f] ((r+2^f*u y+v y)+i)=_
    rw [Nat.add_assoc,visit]
    simpa [T,A,p,shortcutIterate_add_pow,shortcutSlope_eq_three_pow] using endpoint y
  refine ⟨?_,?_⟩
  · rw [Function.iterate_add_apply,atf,WalletWholeWindow.halves]
  intro z zlt
  change z<e y+f at zlt
  by_cases before : z<f
  · by_contra! small
    have lt : 2^f*y.val < 2^f*u y :=Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos f)
    have endbound:=(WalletWholeWindow.lower (start y+i) z).trans
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) before.le) small)
    dsimp [start,root] at endbound;omega
  obtain ⟨l,rfl⟩:=Nat.exists_eq_add_of_le (show f≤z by omega)
  rw [Nat.add_comm f l,Function.iterate_add_apply,atf]
  by_contra! small
  have less : 2^l<2^(e y) :=Nat.pow_lt_pow_right (by decide) (by omega)
  have h:=(WalletWholeWindow.lower (2^(e y)*y.val) l).trans (Nat.mul_le_mul_left _ small)
  exact (Nat.mul_lt_mul_of_pos_right less yp).not_ge h
#print axioms embedding
end CollatzConjecture.WalletOrbitBlockEmbedding
