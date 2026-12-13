import Collatz.Community.Ledger.WalletPairedWords
namespace CollatzConjecture.WalletUnequalClocks
open WalletPairedWords (Arm val)
open private odd_coeff from Collatz.Community.Ledger.WalletWholePairBook
set_option maxHeartbeats 650000
def Contact (p q : Arm) (i j x : ℕ) :=shortcutStep^[i] (val p x)=shortcutStep^[j] (val q x)
instance (p q : Arm) (i j x : ℕ) : Decidable (Contact p q i j x):=by unfold Contact;infer_instance
def speed (p : Arm) (i H r : ℕ) :=(shortcutSlope i (val p r)*p.slope)*2^(H-i)
theorem word (p : Arm) {i H : ℕ} (hi : i ≤ H) (r n : ℕ) :
    shortcutStep^[i] (val p (r+2^H*n))=shortcutStep^[i] (val p r)+speed p i H r*n:=by
  have pow : 2^H=2^i*2^(H-i):=by rw [←pow_add,show i+(H-i)=H by omega]
  have affine : val p (r+2^H*n)=val p r+2^i*(p.slope*2^(H-i)*n):=by dsimp only [val];rw [pow];ring
  rw [affine,shortcutIterate_add_pow];dsimp [speed];ring
theorem different {p q : Arm} {i j H r : ℕ} (ij : i<j) (lim : j ≤ H) : speed p i H r≠speed q j H r:=by
  intro e
  let a:=shortcutSlope i (val p r)*p.slope
  let b:=shortcutSlope j (val q r)*q.slope
  change a*2^(H-i)=b*2^(H-j) at e
  have f : 2^(H-i)=2^(j-i)*2^(H-j):=by rw [←pow_add,show j-i+(H-j)=H-i by omega]
  rw [f,←Nat.mul_assoc] at e
  have cut:=Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos (H-j)) e
  have odd : Odd b:=(odd_coeff ..).mul q.odd
  have even : Even (a*2^(j-i)):=by
    have k : j-i=(j-i-1)+1:=by omega
    rw [k,pow_succ];exact ⟨a*2^(j-i-1),by ring⟩
  exact (Nat.not_even_iff_odd.mpr odd) (cut ▸ even)
private theorem unique {u v a b x y : ℕ} (diff : a≠b) (hx : u+a*x=v+b*x) (hy : u+a*y=v+b*y) : x=y:=by
  have mono {s t : ℕ} (slt : s<t) (atS : u+a*s=v+b*s) (atT : u+a*t=v+b*t) : False:=by
    obtain ⟨z,eq⟩:=Nat.exists_eq_add_of_le slt.le
    rw [eq,Nat.mul_add,Nat.mul_add,←Nat.add_assoc,←Nat.add_assoc,atS] at atT
    have h:=Nat.add_left_cancel atT
    exact diff (Nat.eq_of_mul_eq_mul_right (by omega : 0<z) h)
  exact Nat.le_antisymm (le_of_not_gt fun h=>mono h hy hx) (le_of_not_gt fun h=>mono h hx hy)
theorem inject {p q : Arm} {i j H : ℕ} (ij : i<j) (lim : j ≤ H) :
    Set.InjOn (fun x=>x%2^H) {x|Contact p q i j x} :=by
  intro x hx y hy md
  set r:=x%2^H
  let a:=x/2^H;let b:=y/2^H
  have xs : r+2^H*a=x:=Nat.mod_add_div .. 
  have ys : r+2^H*b=y:=by rw [show r=y%2^H from md];exact Nat.mod_add_div ..
  change Contact p q i j x at hx
  change Contact p q i j y at hy
  unfold Contact at hx hy
  rw [←xs,word p (ij.le.trans lim),word q lim] at hx
  rw [←ys,word p (ij.le.trans lim),word q lim] at hy
  have same:=unique (different ij lim) hx hy
  exact xs.symm.trans ((congrArg (r+2^H*·) same).trans ys)
theorem finite {p q : Arm} {i j : ℕ} (ne : i≠j) : Set.Finite {x|Contact p q i j x}:=by
  have one {a b : Arm} {u v : ℕ} (lt : u<v) : Set.Finite {x|Contact a b u v x}:=
    Set.Finite.of_injOn (fun _ _=>Nat.mod_lt _ (Nat.two_pow_pos v)) (inject lt le_rfl) (Set.finite_Iio _)
  rcases Nat.lt_or_gt_of_ne ne with low|high
  · exact one low
  · have eq : {x|Contact p q i j x}={x|Contact q p j i x}:=by ext x;exact eq_comm
    rw [eq];exact one high
theorem count {p q : Arm} {i j N : ℕ} (ij : i<j) :
    ((Finset.range N).filter fun x=>decide (shortcutStep^[i] (val p x)=shortcutStep^[j] (val q x))).card ≤ 2^j:=by
  rw [←Finset.card_range (2^j)]
  apply Finset.card_le_card_of_injOn (fun x=>x%2^j)
  · intro x _;exact Finset.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _))
  · intro x hx y hy same
    have f {z} (h : z∈((Finset.range N).filter fun z=>decide (shortcutStep^[i] (val p z)=shortcutStep^[j] (val q z)))) : Contact p q i j z:=of_decide_eq_true (Finset.mem_filter.mp h).2
    exact inject ij le_rfl (f hx) (f hy) same
#print axioms finite
#print axioms count
end CollatzConjecture.WalletUnequalClocks
