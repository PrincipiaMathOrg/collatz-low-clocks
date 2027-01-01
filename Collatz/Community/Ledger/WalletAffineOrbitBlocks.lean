import Collatz.Community.Ledger.WalletThickOrbitBasins
import Collatz.Community.Ledger.WalletDistinctPrefix
namespace CollatzConjecture.WalletAffineOrbitBlocks
open WalletWholeWindow (T)
open WalletPairedWords (Arm val)
def root : Arm :=⟨0,1,by decide⟩
def Together (P : List Arm) (d r : ℕ) :=∀ p∈P,∀ u,
    T^[d] (val p (r+2^d*u))=T^[d] (r+2^d*u)

theorem chart (P : List Arm) (d s : ℕ)
    (ok : ∀ p∈P,WalletPairedAll.Compatible root p) :
    ∃ f r,d≤f ∧ r ≡ s [MOD 2^d] ∧ Together P f r :=by
  induction P with
  | nil => exact ⟨d,s,le_rfl,Nat.ModEq.refl _,by simp [Together]⟩
  | cons p ps ih =>
    obtain ⟨f,r,fd,pre,old⟩:=ih (fun q h=>ok q (List.mem_cons_of_mem _ h))
    obtain ⟨k,y,_,pair⟩:=WalletPairedAll.every (ok p (by simp)) f r 1 (by decide)
    let R:=r+2^f*y
    have lift (u : ℕ) : R+2^(k+f)*u = r+2^f*(y+2^k*u) :=by dsimp [R];rw [pow_add];ring
    have addr : R ≡ r [MOD 2^d] :=by
      apply ((Nat.modEq_iff_dvd' (show r≤R by dsimp [R];omega)).mpr _).symm
      simpa [R] using dvd_mul_of_dvd_left (pow_dvd_pow 2 fd) y
    refine ⟨k+f,R,by omega,addr.trans pre,?_⟩
    intro q hq u
    rw [lift]
    rcases List.mem_cons.mp hq with rfl|tail
    · simpa [T,root,val] using (pair u).symm
    · rw [Function.iterate_add_apply,Function.iterate_add_apply,old q tail]

theorem dyadic_pay (f r b H : ℕ) (bu : ¬3∣b) :
    ∃ u e,H≤u ∧ H≤e ∧ T^[f] (r+2^f*u)=2^e*b :=by
  have bp : 0<b :=by by_contra! h;omega
  let A:=T^[f] r
  let k:=shortcutOddCount f r
  have au : k=0 ∨ ¬3∣A :=by
    by_cases h : 3∣A
    · exact Or.inl (WalletWholeWindow.endpoint f r h).2
    · exact Or.inr h
  obtain ⟨e,eb,eq⟩:=WalletTernaryPower.scaled k A b (A+3^k*H+H) au bu
  have big : A+3^k*H≤2^e*b :=by
    have h : e<2^e :=Nat.lt_two_pow_self
    have w:=Nat.le_mul_of_pos_right (2^e) bp
    omega
  obtain ⟨u,cu⟩:=(Nat.modEq_iff_dvd' (show A≤2^e*b by omega)).mp eq.symm
  have eqn : A+3^k*u=2^e*b :=by omega
  refine ⟨u,e,Nat.le_of_mul_le_mul_left (show 3^k*H≤3^k*u by omega) (by positivity : 0<3^k),by omega,?_⟩
  simpa [T,A,k,shortcutIterate_add_pow,shortcutSlope_eq_three_pow] using eqn

theorem realize (P : List Arm) (ok : ∀ p∈P,WalletPairedAll.Compatible root p)
    (b : ℕ) (bu : ¬3∣b) (d s H : ℕ) :
    ∃ t j,H≤t ∧ H≤j ∧ t ≡ s [MOD 2^d] ∧ ∀ p∈P,T^[j] (val p t)=b :=by
  obtain ⟨f,r,fd,pre,both⟩:=chart P d s ok
  obtain ⟨u,e,ub,eb,atf⟩:=dyadic_pay f r b H bu
  have dom:=Nat.le_mul_of_pos_left u (Nat.two_pow_pos f)
  have addr : r+2^f*u ≡ r [MOD 2^d] :=by
    apply ((Nat.modEq_iff_dvd' (Nat.le_add_right r _)).mpr _).symm
    simpa using dvd_mul_of_dvd_left (pow_dvd_pow 2 fd) u
  refine ⟨r+2^f*u,e+f,by omega,by omega,addr.trans pre,?_⟩
  intro p h
  rw [Function.iterate_add_apply,both p h,atf,WalletWholeWindow.halves]
#print axioms chart
#print axioms realize
end CollatzConjecture.WalletAffineOrbitBlocks
