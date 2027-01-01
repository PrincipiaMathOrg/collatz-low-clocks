import Collatz.Community.Ledger.B09RunRank

/-! Cylinder cancellation for affine pairs with slope ratio a power
of three. The arithmetic progression works for every invariant label.
No finite interval or earlier comparison is assumed. -/
namespace CollatzConjecture.B09CancelADense
open AdjacentSmoothTransport B09BottomDescent
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

def Good (n m a b : ℕ) := ∃ k r : ℕ, r<2^k ∧ ∀ (P : ℕ → Prop),
  (∀ i, P i ↔ P (shortcutStep i)) → ∀ t,
    P (n+a*(r+2^k*t)) ↔ P (m+b*(r+2^k*t))

theorem swap {n m a b : ℕ} (h : Good n m a b) : Good m n b a := by
  obtain ⟨k,r,lo,h⟩ := h
  exact ⟨k,r,lo,fun P inv t => (h P inv t).symm⟩

def T (n : ℕ) := if n%2=0 then n/2 else (3*n+1)/2
def A (n a : ℕ) := if n%2=0 then a else 3*a

theorem step (P : ℕ → Prop) (inv : ∀ i, P i ↔ P (shortcutStep i)) (n a u : ℕ) :
    P (n+a*(2*u)) ↔ P (T n+A n a*u) := by
  unfold T A
  rw [show n+a*(2*u)=n+2*(a*u) by ring]
  split_ifs with ev
  · rw [show n+2*(a*u)=2*(n/2+a*u) by omega,double_label inv]
  rw [mul_assoc]
  exact odd_label inv (by omega) (by omega)

theorem lift {n m a b e : ℕ} (bit : e≤1)
    (g : Good (T (n+a*e)) (T (m+b*e)) (A (n+a*e) a) (A (m+b*e) b)) :
    Good n m a b := by
  obtain ⟨k,r,lo,h⟩ := g
  refine ⟨k+1,e+2*r,by rw [pow_succ];omega,fun P inv t => ?_⟩
  rw [show e+2*r+2^(k+1)*t=e+2*(r+2^k*t) by ring,
      mul_add a,←add_assoc,mul_add b,←add_assoc,step P inv,step P inv]
  exact h P inv t

theorem bit {a : ℕ} (odd : a%2=1) (n : ℕ) {b : ℕ} (lo : b≤1) :
    ∃ e : ℕ, e≤1 ∧ (n+a*e)%2=b := by
  by_cases h : n%2=b
  · exact ⟨0,by decide,by simp [h]⟩
  exact ⟨1,by decide,by rw [mul_one];omega⟩

/-- Strip factors of two from a positive gap, then take the odd step on the left. -/
theorem shave (d : ℕ) (pos : 0<d)
    (base : ∀ z a t : ℕ, a%2=1 → 2*t<d → Good z (z+t) a a)
    (n a : ℕ) (odd : a%2=1) : Good n (3*n+d) a (3*a) := by
  induction d using Nat.strong_induction_on generalizing n a with
  | ind d ih =>
    by_cases ev : d%2=0
    · obtain ⟨e,le,h⟩ := bit odd n (b:=0) (by decide)
      apply lift le
      rw [show 3*n+d+3*a*e=3*(n+a*e)+d by ring]
      have b : (3*(n+a*e)+d)%2=0 := by omega
      unfold A T
      simp only [h,b,ite_true]
      rw [show (3*(n+a*e)+d)/2=3*((n+a*e)/2)+d/2 by omega]
      exact ih (d/2) (by omega) (by omega) (fun z a t o lt => base z a t o (by omega)) _ _ odd
    obtain ⟨e,le,h⟩ := bit odd n (b:=1) (by decide)
    apply lift le
    rw [show 3*n+d+3*a*e=3*(n+a*e)+d by ring]
    have b : (3*(n+a*e)+d)%2=0 := by omega
    unfold A T
    simp only [h,b,ite_true,ite_false,one_ne_zero]
    rw [show (3*(n+a*e)+d)/2=(3*(n+a*e)+1)/2+d/2 by omega]
    exact base _ _ _ (by omega) (by omega)

theorem parallel (d n a : ℕ) (odd : a%2=1) : Good n (n+d) a a := by
  induction d using Nat.strong_induction_on generalizing n a with
  | ind d ih =>
    by_cases z : d=0
    · subst d; exact ⟨0,0,by decide, fun _ _ _ => Iff.rfl⟩
    obtain ⟨e,le,h⟩ := bit odd n (b:=0) (by decide)
    apply lift le
    rw [show n+d+a*e=n+a*e+d by omega]
    by_cases ev : d%2=0
    · have b : (n+a*e+d)%2=0 := by omega
      unfold A T
      simp only [h,b,ite_true]
      rw [show (n+a*e+d)/2=(n+a*e)/2+d/2 by omega]
      exact ih (d/2) (by omega) _ _ odd
    have b : (n+a*e+d)%2=1 := by omega
    unfold A T
    simp only [h,b,ite_true,ite_false,one_ne_zero]
    rw [show (3*(n+a*e+d)+1)/2=3*((n+a*e)/2)+(3*d+1)/2 by omega]
    exact shave _ (by omega) (fun z a t o lt => ih t (by omega) _ _ o) _ _ odd

theorem apart {j : ℕ} (ih : ∀ n m a, a%2=1 → Good n m a (3^j*a))
    (d n m a : ℕ) (odd : a%2=1) (ne : 0<d)
    (eq : d=m-3^(j+1)*n+(3^(j+1)*n-m)) :
    Good n m a (3^(j+1)*a) := by
  induction d using Nat.strong_induction_on generalizing n m a with
  | ind d prev =>
    have b : 3^(j+1)*a%2=1 :=
      Nat.odd_iff.mp ((show Odd (3:ℕ) by decide).pow.mul (Nat.odd_iff.mpr odd))
    obtain ⟨e,le,h⟩ := bit b m (b:=0) (by decide)
    apply lift le
    let x := n+a*e
    let y := m+3^(j+1)*a*e
    have gap : d=y-3^(j+1)*x+(3^(j+1)*x-y) := by
      unfold y x
      rw [mul_add (3^(j+1)) n,←mul_assoc]
      omega
    change Good (T x) (T y) (A x a) (A y (3^(j+1)*a))
    change y%2=0 at h
    by_cases ev : x%2=0
    · unfold A T
      simp only [ev,h,ite_true]
      have dx : 3^(j+1)*x=2*(3^(j+1)*(x/2)) := by
        rw [mul_left_comm 2,show 2*(x/2)=x by omega]
      exact prev (d/2) (by omega) _ _ _ odd (by omega) (by omega)
    unfold A
    simp only [ev,h,ite_true,ite_false]
    rw [pow_succ 3 j,mul_assoc]
    exact ih _ _ _ (by omega)

theorem powers (j n m a : ℕ) (odd : a%2=1) :
    Good n m a (3^j*a) := by
  induction j generalizing n m a with
  | zero =>
    simp only [pow_zero,one_mul]
    by_cases le : n≤ m
    · simpa only [Nat.add_sub_of_le le] using parallel (m-n) n a odd
    simpa only [Nat.add_sub_of_le (show m≤ n by omega)] using swap (parallel (n-m) m a odd)
  | succ j ih =>
    have reduce (u v w : ℕ) (o : w%2=1) (ne : v≠3^(j+1)*u) :
        Good u v w (3^(j+1)*w) :=
      apart ih (v-3^(j+1)*u+(3^(j+1)*u-v)) u v w o (by omega) rfl
    by_cases eq : m=3^(j+1)*n
    · obtain ⟨e,le,h⟩ := bit odd n (b:=1) (by decide)
      apply lift le
      let x := n+a*e
      rw [eq,show 3^(j+1)*n+3^(j+1)*a*e=3^(j+1)*x by unfold x;ring]
      change x%2=1 at h
      have k : 3^(j+1)*x%2=1 :=
        Nat.odd_iff.mp ((show Odd (3:ℕ) by decide).pow.mul (Nat.odd_iff.mpr h))
      change Good (T x) _ (A x a) _
      unfold A T
      simp only [h,k,ite_false,one_ne_zero]
      rw [mul_left_comm 3 (3^(j+1)) a]
      apply reduce _ _ _ (by omega)
      have high : 3≤3^(j+1) := by
        rw [pow_succ'];simp;exact Nat.one_le_pow _ _ (by decide)
      have f : 2*(3^(j+1)*((3*x+1)/2))=3*(3^(j+1)*x)+3^(j+1) := by
        rw [mul_left_comm 2,show 2*((3*x+1)/2)=3*x+1 by omega]
        ring
      omega
    exact reduce n m a odd eq

theorem oddRatio (i j n m a : ℕ) (odd : a%2=1) :
    Good n m (3^i*a) (3^j*a) := by
  by_cases le : i≤ j
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [add_comm i d,pow_add,mul_assoc]
    exact powers d _ _ _ (Nat.odd_iff.mp ((show Odd (3:ℕ) by decide).pow.mul (Nat.odd_iff.mpr odd)))
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show j≤ i by omega)
  rw [add_comm j d,pow_add,mul_assoc]
  exact swap (powers d _ _ _ (Nat.odd_iff.mp ((show Odd (3:ℕ) by decide).pow.mul (Nat.odd_iff.mpr odd))))

theorem stage (n i k a : ℕ) :
    ∃ j, A n (2^k*(3^i*a))=2^k*(3^j*a) := by
  unfold A
  split_ifs
  · exact ⟨i,rfl⟩
  exact ⟨i+1,by ring⟩

theorem dense (k i j n m a : ℕ) (odd : a%2=1) :
    Good n m (2^k*(3^i*a)) (2^k*(3^j*a)) := by
  induction k generalizing i j n m with
  | zero => simpa only [pow_zero,one_mul] using oddRatio i j n m a odd
  | succ k ih =>
    obtain ⟨p,f⟩ := stage n i k a
    obtain ⟨q,g⟩ := stage m j k a
    obtain ⟨l,r,b,h⟩ := ih p q (T n) (T m)
    refine ⟨l,r,b,fun P inv t => ?_⟩
    rw [pow_succ' 2 k,show 2*2^k*(3^i*a)*(r+2^l*t)=2^k*(3^i*a)*(2*(r+2^l*t)) by ring,
        show 2*2^k*(3^j*a)*(r+2^l*t)=2^k*(3^j*a)*(2*(r+2^l*t)) by ring,
        step P inv, step P inv, f, g]
    exact h P inv t

theorem b09 (k j : ℕ) :
    ∃ l r : ℕ, r<2^l ∧ ∀ (P : ℕ → Prop), (∀ i, P i ↔ P (shortcutStep i)) → ∀ t,
      Q P (b9 (j+2^k*(r+2^l*t))) := by
  obtain ⟨l,r,b,h⟩ := dense k 0 0 (48340+59049*j) (48341+59049*j) 59049 (by decide)
  refine ⟨l,r,b,fun P inv t => ?_⟩
  apply (nine inv _).mpr
  unfold Near
  have f (u v : ℕ) : u+(48339+59049*(j+2^k*v))=(u+48339+59049*j)+2^k*(3^0*59049)*v := by ring
  rw [f,f]
  exact h P inv t

#print axioms powers
#print axioms dense
#print axioms b09
end CollatzConjecture.B09CancelADense
