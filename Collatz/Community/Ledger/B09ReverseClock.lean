import Collatz.Community.Ledger.B09DescentClock

/-! Variable time, variable odd-count predecessor tests for B09. -/
namespace CollatzConjecture.B09ReverseClock
open AdjacentSmoothTransport B09BottomDescent
set_option autoImplicit false

/-- A parity word with length, odd count and additive constant.
The constructors append the last departure. -/
def Word (l r d : ℕ) : Prop :=
  ∀ R : ℕ → ℕ → ℕ → Prop, R 0 0 0 →
    (∀ i j c, R i j c → R (i+1) j c) →
    (∀ i j c, R i j c → R (i+1) (j+1) (3*c+2^i)) → R l r d

theorem Word.nil : Word 0 0 0 := fun _ init _ _ => init

theorem Word.even {l r d : ℕ} (w : Word l r d) : Word (l+1) r d :=
  fun R init ev od => ev _ _ _ (w R init ev od)

theorem Word.odd {l r d : ℕ} (w : Word l r d) : Word (l+1) (r+1) (3*d+2^l) :=
  fun R init ev od => od _ _ _ (w R init ev od)

variable {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
include inv

/-- The single congruence suffices, even for positivity. -/
theorem recover {l r d y : ℕ} (w : Word l r d) (pos : 0<y)
    (fit : 2^l*y ≡ d [MOD 3^r]) :
    ∃ m, 0 < m ∧ 3^r*m+d = 2^l*y ∧ (P m ↔ P y) := by
  revert y
  refine w (fun l r d => ∀ {y : ℕ}, 0<y → 2^l*y ≡ d [MOD 3^r] →
    ∃ m, 0 < m ∧ 3^r*m+d = 2^l*y ∧ (P m ↔ P y)) ?_ ?_ ?_
  · intro y pos _
    exact ⟨y,pos,by simp,Iff.rfl⟩
  · intro l r d ih y pos fit
    rw [pow_succ,mul_assoc] at fit
    obtain ⟨m,p,h,e⟩ := ih (by omega : 0<2*y) fit
    exact ⟨m,p,by rw [pow_succ,mul_assoc];exact h,e.trans (double_label inv y)⟩
  · intro l r d ih y pos fit
    rw [pow_succ 2,mul_assoc (2^l),pow_succ' 3,add_comm (3*d)] at fit
    have low := fit.of_mul_right (3^r)
    have base : 2^l*1 ≡ 2^l+3*d [MOD 3] := by
      simp [Nat.ModEq,Nat.add_mod]
    have bit : 2*y ≡ 1 [MOD 3] := Nat.ModEq.cancel_left_of_coprime
      (((by decide : Nat.Coprime 3 2).pow_right l).gcd_eq_one) (low.trans base.symm)
    unfold Nat.ModEq at bit
    let z := (2*y-1)/3
    have eq : 2*y=3*z+1 := by unfold z;omega
    have sz : 0<z := by omega
    have bitz : z%2=1 := by omega
    rw [eq,show 2^l*(3*z+1)=2^l+3*(2^l*z) by ring] at fit
    have rest : 2^l*z ≡ d [MOD 3^r] :=
      Nat.ModEq.mul_left_cancel' (by decide : 3≠0) (fit.add_left_cancel' (2^l))
    obtain ⟨m,p,h,e⟩ := ih sz rest
    refine ⟨m,p,?_,e.trans (odd_label inv bitz eq)⟩
    rw [pow_succ' 3,pow_succ 2,mul_assoc (2^l),eq,show 2^l*(3*z+1)=3*(2^l*z)+2^l by ring,←h]
    ring

theorem two_clocks {j k l r d : ℕ} (paid : Paid P (b9 j))
    (div : 64 ∣ 48341+59049*j) (w : Word l r d)
    (fit : 2^l*(shortcutStep^[k] (48340+59049*j)) ≡ d [MOD 3^r])
    (cost : 2048*(2^l*(shortcutStep^[k] (48340+59049*j))) < 3^r*b9 j) :
    Q P (b9 j) := by
  have rhs := B09ArbitraryClock.six_right inv paid div
  obtain ⟨m,pos,eq,link⟩ := recover inv w (shortcutIterate_pos (by omega) k) fit
  have fee : 2048*m < b9 j := by
    apply Nat.lt_of_mul_lt_mul_left (a:=3^r)
    rw [show 3^r*(2048*m)=2048*(3^r*m) by ring]
    omega
  have lhs := (invariantLabel_iterate inv k (48340+59049*j)).trans
    (link.symm.trans (B09BottomDescent.interval inv paid pos fee))
  rw [nine inv j]
  unfold Near
  rw [show 1+(48339+59049*j)=48340+59049*j by omega,
      show 2+(48339+59049*j)=48341+59049*j by omega]
  exact lhs.trans rhs.symm


private theorem bridge {B : ℕ} (paid : Paid P B) (u : ℕ) (fee : 244+288*u<B) :
    P (1853+2187*u) ↔ P (23+27*u) := by
  have no (c : Form) (_ : 0<value c u) (_ : value c u%9=1) (_ : false=true) :
      P (value c u) ↔ P (9*value c u-1) := by contradiction
  have lo := walk_label inv (afford:=fun _ => false) (k:=u) no
    [1,1,2,1,1] (244,288) (23,27) (by decide)
  have hi := walk_label inv (afford:=fun _ => false) (k:=u) no
    [2,2,1,1,2] (2195,2592) (1853,2187) (by decide)
  simp only [value] at lo hi
  have h := paid (244+288*u) (by omega) (by unfold Bottom;omega) fee
  rw [show 9*(244+288*u)-1=2195+2592*u by omega] at h
  exact hi.symm.trans (h.symm.trans lo)

private theorem repeat_step {B : ℕ} (paid : Paid P B) (u : ℕ) (fee : 244+288*u<B) :
    P (1853+2187*u) ↔ P (16*(23+27*u)) :=
  (bridge inv paid u fee).trans (shortcutLabel_two_pow_mul inv 4 (23+27*u)).symm

/-- Three repetitions of the same return, then one discounted purchase.
This costs the first comparison only, regardless of the high ternary digits. -/
theorem cylinder {B z : ℕ} (paid : Paid P B)
    (trit : z ≡ 983452013 [MOD 3^19]) (fee : 32*z < 243*B+4) :
    P z ↔ P 1 := by
  unfold Nat.ModEq at trit
  obtain ⟨t,e⟩ : ∃ t,z=983452013+1162261467*t := ⟨z/1162261467,by omega⟩
  have h₁ := repeat_step inv paid (449680+531441*t) (by omega)
  have h₂ := repeat_step inv paid (88825+104976*t) (by omega)
  have h₃ := repeat_step inv paid (17545+20736*t) (by omega)
  have h₄ := bridge inv paid (3465+4096*t) (by omega)
  have h₅ := odd_label inv (x:=62385+73728*t) (y:=93578+110592*t) (by omega) (by omega)
  have h₆ := B09BottomDescent.interval inv paid (n:=62385+73728*t) (by omega) (by omega)
  rw [e]
  ring_nf at h₁ h₂ h₃ h₄ h₅ h₆ ⊢
  exact h₁.trans (h₂.trans (h₃.trans (h₄.trans (h₅.symm.trans h₆))))

/-- Apply the cylinder after any inverse history. Both the integrality test and
the cylinder test are contained in one congruence on the forward orbit value. -/
theorem reverse_return {B y l r d : ℕ} (paid : Paid P B)
    (pos : 0<y) (w : Word l r d)
    (fit : 2^l*y ≡ d+3^r*983452013 [MOD 3^r*3^19])
    (cost : 32*(2^l*y) < 3^r*(243*B+4)+32*d) : P y ↔ P 1 := by
  have base : d+3^r*983452013 ≡ d [MOD 3^r] := by simp [Nat.ModEq,Nat.add_mod]
  obtain ⟨m,_,eq,link⟩ := recover inv w pos ((fit.of_mul_right (3^19)).trans base)
  rw [←eq,add_comm _ d] at fit
  have trit : m ≡ 983452013 [MOD 3^19] :=
    Nat.ModEq.mul_left_cancel' (by positivity : 3^r≠0) (fit.add_left_cancel' d)
  apply link.symm.trans (cylinder inv paid trit ?_)
  apply Nat.lt_of_mul_lt_mul_left (a:=3^r)
  rw [show 3^r*(32*m)=32*(3^r*m) by ring]
  omega

theorem b09_return {j k l r d : ℕ} (paid : Paid P (b9 j))
    (div : 64 ∣ 48341+59049*j) (w : Word l r d)
    (fit : 2^l*(shortcutStep^[k] (48340+59049*j)) ≡ d+3^r*983452013 [MOD 3^r*3^19])
    (cost : 32*(2^l*(shortcutStep^[k] (48340+59049*j))) < 3^r*(243*b9 j+4)+32*d) :
    Q P (b9 j) := by
  have rhs := B09ArbitraryClock.six_right inv paid div
  have lhs := (invariantLabel_iterate inv k (48340+59049*j)).trans
    (reverse_return inv paid (shortcutIterate_pos (by omega) k) w fit cost)
  rw [nine inv j]
  unfold Near
  rw [show 1+(48339+59049*j)=48340+59049*j by omega,
      show 2+(48339+59049*j)=48341+59049*j by omega]
  exact lhs.trans rhs.symm

#print axioms two_clocks
#print axioms b09_return
end CollatzConjecture.B09ReverseClock
