import Collatz.Community.Ledger.WalletMergeClasses
namespace CollatzConjecture.WalletPairedWords
set_option maxHeartbeats 450000
structure Arm where
  base : ℕ
  slope : ℕ
  odd : Odd slope
def val (p : Arm) (n : ℕ) :=p.base+p.slope*n
def factor (x : ℕ) :=if Even x then 1 else 3
theorem odd_factor (x : ℕ) : Odd (factor x):=by unfold factor;split <;> decide
def next (p : Arm) (e : ℕ) : Arm:=⟨shortcutStep (val p e),factor (val p e)*p.slope,(odd_factor _).mul p.odd⟩
theorem change (p : Arm) (e t : ℕ) : val (next p e) t=shortcutStep (val p (e+2*t)) :=by
  have f : shortcutSlope 1 (val p e)=factor (val p e):=by simp [shortcutSlope,factor]
  have dyn:=shortcutIterate_add_pow 1 (val p e) (p.slope*t)
  change shortcutStep (val p e+2^1*(p.slope*t))=_ at dyn
  rw [f] at dyn
  have line : val p (e+2*t)=val p e+2^1*(p.slope*t):=by dsimp [val];ring
  rw [line,dyn];dsimp [val,next];ring
theorem choose (p : Arm) (z : ℕ) (small : z<2) : ∃ e<2,val p e%2=z:=by
  obtain ⟨w,eq⟩:=p.odd
  by_cases h : p.base%2=z
  · exact ⟨0,by decide,by simpa [val] using h⟩
  · refine ⟨1,by decide,?_⟩;simp only [val,Nat.mul_one];omega
def Joined (p q : Arm) := ∃ d r : ℕ,r<2^d ∧ ∀ n,shortcutStep^[d] (val p (r+2^d*n))=shortcutStep^[d] (val q (r+2^d*n))
theorem back {p q : Arm} {e : ℕ} (short : e<2) (child : Joined (next p e) (next q e)) : Joined p q:=by
  obtain ⟨d,r,rb,win⟩:=child
  refine ⟨d+1,e+2*r,by rw [pow_succ]; omega,?_⟩;intro n
  have shape : e+2*r+2^(d+1)*n=e+2*(r+2^d*n):=by rw [pow_succ];ring
  rw [shape,Function.iterate_succ_apply,Function.iterate_succ_apply,←change,←change];exact win n
theorem flip {p q : Arm} (h : Joined q p) : Joined p q:=by
  obtain ⟨d,r,b,win⟩:=h;exact ⟨d,r,b,fun n=>(win n).symm⟩
def Rel (k : ℕ) (c : ℤ) (p q : Arm) :=∀ n,(val q n : ℤ)=3^k*(val p n : ℤ)+c
def Solved (k : ℕ) (c : ℤ) :=∀ p q,Rel k c p q → Joined p q
theorem id : Solved 0 0:=by
  intro p q h;refine ⟨0,0,by decide,?_⟩;intro n
  simpa using ((Int.ofNat_inj.mp (by simpa using h n))).symm
theorem turn {c : ℤ} (h : Solved 0 (-c)) : Solved 0 c:=by
  intro p q rel;apply flip;apply h;intro n
  have w:=rel n;simp at w ⊢;omega
theorem parity (p : Arm) {e z : ℕ} (n : ℕ) (pick : val p e%2=z) :
    val p (e+2*n)%2=z :=by
  have line : val p (e+2*n)=val p e+2*(p.slope*n):=by dsimp [val];ring
  rw [line];omega
theorem even_step {x : ℕ} (h : x%2=0) : 2*(shortcutStep x : ℤ)=x:=by
  rw [shortcutStep,if_pos (Nat.even_iff.mpr h)];omega
theorem odd_step {x : ℕ} (h : x%2=1) : 2*(shortcutStep x : ℤ)=3*(x:ℤ)+1:=by
  have no : ¬Even x:=by rw [Nat.even_iff]; omega
  rw [shortcutStep,if_neg no];omega
#print axioms back
end CollatzConjecture.WalletPairedWords
