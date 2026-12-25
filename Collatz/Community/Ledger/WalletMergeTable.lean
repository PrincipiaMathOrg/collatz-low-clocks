import Collatz.Community.Ledger.WalletMergeClasses
namespace CollatzConjecture.WalletMergeTable
open WalletMergeClasses (atDepth bounded)
set_option maxHeartbeats 650000
set_option cbv.maxSteps 5500000
set_option maxRecDepth 10000
theorem periodic (u a v b d r t : ℕ) : atDepth u a v b d (r+2^d*t) ↔ atDepth u a v b d r :=by
  have ar (p s : ℕ) : p+s*(r+2^d*t)=(p+s*r)+2^d*(s*t):=by ring
  unfold atDepth;rw [ar u a,ar v b,WalletProfileSlopes.periodic,WalletProfileSlopes.periodic,shortcutIterate_add_pow,shortcutIterate_add_pow,
    ←Nat.mul_assoc,←Nat.mul_assoc]
  constructor
  · rintro ⟨eq,sl⟩;rw [sl] at eq;exact ⟨Nat.add_right_cancel eq,sl⟩
  · rintro ⟨eq,sl⟩;rw [eq,sl];exact ⟨rfl,rfl⟩
theorem mod_d (u a v b d r : ℕ) : atDepth u a v b d r ↔ atDepth u a v b d (r%2^d):=by
  have h:=periodic u a v b d (r%2^d) (r/2^d)
  rw [Nat.mod_add_div] at h;exact h
abbrev whole:=atDepth 107 729 935 6561
abbrev ray:=atDepth 40125677255 31381059609 120377031761 94143178827
private theorem w10 : ∀ r : Fin 1024,whole 10 r ↔ r.val=35 ∨ r.val=89 :=by decide_cbv
private theorem w9 : ∀ r : Fin 512,¬whole 9 r:=by decide_cbv
private theorem r6 : ∀ r : Fin 64,ray 6 r ↔ r.val=13:=by decide_cbv
private theorem r5 : ∀ r : Fin 32,¬ray 5 r:=by decide_cbv
theorem whole_ten (q : ℕ) : whole 10 q ↔ q%1024=35 ∨ q%1024=89 :=
  (mod_d ..).trans (w10 ⟨q%1024,Nat.mod_lt _ (by decide)⟩)
theorem ray_six (R : ℕ) : ray 6 R ↔ R%64=13 :=
  (mod_d ..).trans (r6 ⟨R%64,Nat.mod_lt _ (by decide)⟩)
theorem whole_nine (q : ℕ) : ¬whole 9 q:=fun hit=>w9 ⟨_,Nat.mod_lt q (by decide)⟩ ((mod_d ..).mp hit)
theorem ray_five (R : ℕ) : ¬ray 5 R:=fun hit=>r5 ⟨_,Nat.mod_lt R (by decide)⟩ ((mod_d ..).mp hit)
theorem obstruct {u a v b d e r m : ℕ} (ao : Odd a) (bo : Odd b) (mo : Odd m) (early : d ≤ e)
    (fail : ¬atDepth u a v b e r) : ¬bounded u a v b d r m :=by
  intro ok;apply fail;apply (WalletMergeClasses.exact ao bo mo).mp
  have hit:=(WalletMergeClasses.exact ao bo mo).mp ok
  exact ⟨0,e,fun n _=>⟨e,le_rfl,WalletMergeClasses.extend hit early m n⟩⟩
#print axioms whole_ten
#print axioms ray_six
end CollatzConjecture.WalletMergeTable
