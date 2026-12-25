import Collatz.Community.Ledger.B09RankPeel

/-! Deal with the one-halving branch simultaneously for every direct
test. At any representative, reverse odd steps after a power of two.
When two or more doublings are used, the fork saves one further bit.
The estimates are strict at the actual direct rank, with no appeal to
Earlier or to tests at a higher limit. -/
namespace CollatzConjecture.B09RankReverse
open AdjacentSmoothTransport B09BottomDescent B09DirectRank B09RankPeel
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 6000

/-- Bounds for a failing representative, including the two
residue classes with a cheap direct test. -/
def Cost (r z : ℕ) :=
  r ≤ 37*z+333 ∧ (z%3=1 → 3*r ≤ 98*(z+11)) ∧ (z%9=1 → 9*r ≤ 168*(z+8))

def NoReturn (r z : ℕ) :=
  Cost r z ∧
  (∀ a d q : ℕ, 2^a*z+1=3^d*q → Cost r (2^d*q-1)) ∧
  (∀ a d q : ℕ, 2^(a+2)*z+1=3^(d+1)*q → Cost r (2^d*q-1))

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

theorem reverse {z a d q : ℕ} (h : 2^a*z+1=3^d*q) :
    P z ↔ P (2^d*q-1) := by
  rw [shortcutLabel_two_pow_mul_sub_one inv,←h,Nat.add_sub_cancel,shortcutLabel_two_pow_mul inv]

theorem save {z a d q : ℕ} (h : 2^(a+2)*z+1=3^(d+1)*q) :
    P z ↔ P (2^d*q-1) := by
  have one : (3^(d+1)*q)%4=1 := by
    rw [←h,pow_add,Nat.mul_comm (2^a),Nat.mul_assoc]
    omega
  have pos : 0<q := by
    by_contra! e
    rw [show q=0 by omega,mul_zero] at h;omega
  have p : 0<2^(d+1)*q := by positivity
  have l := halve inv (n:=2^(d+1)*q-1) (Nat.sub_add_cancel p) one
  rw [show (2^(d+1)*q-1-1)/2=2^d*q-1 by rw [pow_succ',Nat.mul_assoc];omega] at l
  exact (reverse inv h).trans l

variable {H : ℕ} (paid : Paid P H) (base : 2048*1100<H)
include paid base

theorem cost {z r : ℕ} (prev : Tests P (r-1)) (pos : 0<z) (bad : ¬(P z ↔ P 1)) :
    Cost r z := by
  refine ⟨?_,?_,?_⟩
  · by_contra! e
    exact bad (cover inv paid base prev pos (by omega))
  · intro unit
    by_contra! e
    have div : 3 ∣ 98*(z+11) := by omega
    exact bad (oneTrit inv paid base prev pos unit (by omega))
  · intro unit
    by_contra! e
    apply bad
    rw [show z=9*((z+8)/9)-8 by omega]
    exact one inv paid base prev (by omega) (by omega)

theorem exclude {r z : ℕ} (prev : Tests P (r-1)) (pos : 0<z) (bad : ¬(P z ↔ P 1)) :
    NoReturn r z := by
  refine ⟨cost inv paid base prev pos bad,?_,?_⟩
  · intro a d q h
    have pq : 0<q := by
      by_contra! e
      rw [show q=0 by omega,mul_zero] at h;omega
    have hi : 1<2^d*q := by
      cases d with
      | zero =>
        have p : 0<2^a*z := by positivity
        simp only [pow_zero,one_mul] at h ⊢;omega
      | succ d =>
        have p : 0<2^d*q := by positivity
        rw [pow_succ',Nat.mul_assoc];omega
    exact cost inv paid base prev (by clear * - hi;omega : 0<2^d*q-1)
      (fun e => bad ((reverse inv h).trans e))
  · intro a d q h
    have pq : 0<q := by
      by_contra! e
      rw [show q=0 by omega,mul_zero] at h;omega
    have hi : 1<2^d*q := by
      cases d with
      | zero =>
        have p : 0<2^a*z := by positivity
        rw [pow_add,Nat.mul_comm (2^a),Nat.mul_assoc] at h
        norm_num at h ⊢
        omega
      | succ d =>
        have p : 0<2^d*q := by positivity
        rw [pow_succ',Nat.mul_assoc];omega
    exact cost inv paid base prev (by clear * - hi;omega : 0<2^d*q-1)
      (fun e => bad ((save inv h).trans e))

/-- This holds at every clock, even after an arbitrarily long
expansion, and also from the companion 2n+1. -/
theorem necessary {L : ℕ} (fail : ¬ Tests P L) :
    ∃ y n r d q : ℕ, Start y n r ∧ r≤L ∧ Tests P (r-1) ∧
      n+1=2^(d+2)*q ∧ q%2=1 ∧ (3^(d+2)*q)%4=3 ∧
      (P n ↔ P (2*n+1)) ∧ ¬(P n ↔ P 1) ∧
      ∀ k : ℕ, NoReturn r (shortcutStep^[k] n) ∧ NoReturn r (shortcutStep^[k] (2*n+1)) := by
  obtain ⟨y,n,r,d,q,s,l,prev,h,o,res,eq,bad⟩ := B09RankPeel.first inv paid base fail
  have p := (prices s).1
  refine ⟨y,n,r,d,q,s,l,prev,h,o,res,eq,bad,fun k => ⟨?_,?_⟩⟩
  · exact exclude inv paid base prev (shortcutIterate_pos (by omega) k)
      (fun e => bad ((invariantLabel_iterate inv k n).trans e))
  · exact exclude inv paid base prev (shortcutIterate_pos (by omega) k)
      (fun e => bad (eq.trans ((invariantLabel_iterate inv k (2*n+1)).trans e)))

omit inv paid base in
theorem cuts {y n r : ℕ} (s : Start y n r) (z : NoReturn r n) (w : NoReturn r (2*n+1)) :
    (n%3=0 → ¬81 ∣ 4*n+3) ∧
    (n%9=7 → ¬6561 ∣ 32*n+1) ∧
    (n%9=4 → ¬177147 ∣ 128*n+1) ∧
    (n%9=1 → ¬729 ∣ 8*n+1) := by
  have atA : n%3=0 → r=37*n+333 := by clear * - s;cases s <;> omega
  have atU : (n%9=7 ∨ n%9=4) → 3*r=98*(n+11) := by clear * - s;cases s <;> omega
  have atB : n%9=1 → 9*r=168*(n+8) := by clear * - s;cases s <;> omega
  have big := (prices s).1
  refine ⟨?_,?_,?_,?_⟩
  · rintro m ⟨q,h⟩
    have b := (w.2.1 1 4 q (by norm_num;omega)).1
    norm_num at b
    have fit := atA m
    clear * - b fit h big
    have pos : 0<q := by by_contra! f;rw [show q=0 by omega,mul_zero] at h;omega
    omega
  · rintro m ⟨q,h⟩
    have b := (z.2.2 3 7 q h).1
    norm_num at b
    have fit := atU (Or.inl m)
    clear * - b fit h big
    have pos : 0<q := by by_contra! f;rw [show q=0 by omega,mul_zero] at h;omega
    omega
  · rintro m ⟨q,h⟩
    have b := (z.2.2 5 10 q h).1
    norm_num at b
    have fit := atU (Or.inr m)
    clear * - b fit h big
    have pos : 0<q := by by_contra! f;rw [show q=0 by omega,mul_zero] at h;omega
    omega
  · rintro m ⟨q,h⟩
    have b := (z.2.2 1 5 q h).1
    norm_num at b
    have fit := atB m
    clear * - b fit h big
    have pos : 0<q := by by_contra! f;rw [show q=0 by omega,mul_zero] at h;omega
    omega

#print axioms reverse
#print axioms save
#print axioms cost
#print axioms exclude
#print axioms necessary
#print axioms cuts
end CollatzConjecture.B09RankReverse
