import Collatz.Community.Ledger.Ray29SecondPaths
namespace CollatzConjecture.WalletRay29GuardBits
open Ray29SecondPaths (covered points refs)
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
private theorem avoid (l:List ℕ) (v:l.any (fun r=>decide (points r=13))=false) : 13∉(l.map points).toFinset:=by
  intro h
  obtain ⟨r,hr,eq⟩:=List.mem_map.mp (List.mem_toFinset.mp h)
  have on : l.any (fun z=>decide (points z=13))=true:=List.any_eq_true.mpr ⟨r,hr,by simp [eq]⟩
  rw [v] at on;contradiction
theorem fresh : 13∉covered:=by
  unfold covered
  exact avoid refs (by decide +kernel)
#print axioms fresh
end CollatzConjecture.WalletRay29GuardBits
namespace CollatzConjecture.WalletRay29NewResidue
def Fresh (t:ℕ):Prop:=t%2^206=13
theorem smaller {t n:ℕ} (f:Fresh t) (size:n≤206) (big:13<2^n):t%2^n=13:=by
  have eq:t≡13 [MOD 2^206]:=by
    change t%2^206=13%(2^206);rw [Nat.mod_eq_of_lt (by decide:13<2^206)];exact f
  have sm:=eq.of_dvd (Nat.pow_dvd_pow 2 size)
  simpa only [Nat.ModEq,Nat.mod_eq_of_lt big] using sm
theorem separate {t:ℕ} (f:Fresh t):
  ¬Row314Ray29Starts.Covered t ∧ ¬Row314Ray29Pivots.Covered t ∧ ¬Ray29SecondTransfer.Hit t:=by
  have two (n:ℕ) (h:n≤206) (p:13<2^n):=smaller f h p
  have a:=two 9 (by decide) (by decide)
  have b:=two 11 (by decide) (by decide)
  have c:=two 24 (by decide) (by decide)
  have d:=two 22 (by decide) (by decide)
  have e:=two 28 (by decide) (by decide)
  have f16:=two 16 (by decide) (by decide)
  have f58:=two 58 (by decide) (by decide)
  norm_num at a b c d e f16
  constructor
  · unfold Row314Ray29Starts.Covered;omega
  constructor
  · unfold Row314Ray29Pivots.Covered;omega
  · rintro (base|short|deep)
    · rw [f16] at base;exact WalletRay29GuardBits.fresh base
    · omega
    · unfold Ray29Deep.Hit at deep;omega
#print axioms separate
end CollatzConjecture.WalletRay29NewResidue
