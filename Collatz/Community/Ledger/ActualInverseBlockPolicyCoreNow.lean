import Collatz.Community.Ledger.ShortcutBasics
import Collatz.Ledger.SignedShortcutClock

namespace CollatzConjecture.ActualInverseBlockPolicyCoreNow
open Function
set_option maxHeartbeats 4000000

/-- The code contains only the p already chosen inverse block lengths,
as base-six digits j-1, least significant first. There is no search. -/
def decode : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0,r,_ => (0,r)
  | p+1,r,code =>
      let j := code%6+1
      let s := decode p ((2^j*r-1)/3) (code/6)
      (j+s.1,s.2)

def clock (p r code : ℕ) := (decode p r code).1
def donor (p r code : ℕ) := (decode p r code).2

/-- Check a pinned abstract unit certificate, not the optimality or
construction of the finite policy. The stronger carry bound composes. -/
def Valid (p cap r code : ℕ) : Prop :=
  r%3=0 ∨
    p ≤ clock p r code ∧ clock p r code ≤ cap ∧
    0 < donor p r code ∧ donor p r code%3≠0 ∧
    shortcutStep^[clock p r code] (donor p r code)=r ∧
    shortcutOddCount (clock p r code) (donor p r code)=p ∧
    3^p*donor p r code ≤2^clock p r code*r ∧
    (2^clock p r code*r-3^p*donor p r code)+3^p ≤2^clock p r code*3^p

instance (p cap r code : ℕ) : Decidable (Valid p cap r code) := by
  unfold Valid
  infer_instance

def Packet (p cap y : ℕ) : Prop :=
  ∃ K S x : ℕ, p ≤ K ∧ K ≤ cap ∧ 0 < x ∧ x%3≠0 ∧
    shortcutStep^[K] x=y ∧ shortcutOddCount K x=p ∧
    3^p*x+S=2^K*y ∧ S+3^p ≤2^K*3^p

/-- Lift a certificate on a ternary unit representative to all actual
inputs in that residue, preserving both count and carry. -/
theorem lift_packet (p cap y : ℕ) (hy : 0 < y) (hu : y%3≠0)
    (table : ∀ r < 3^(p+1), ∃ code, Valid p cap r code) :
    Packet p cap y := by
  let r := y%3^(p+1)
  let v := y/3^(p+1)
  have ry : r+3^(p+1)*v=y := Nat.mod_add_div _ _
  have hpow : (3:ℕ)^(p+1)=3^p*3 := pow_succ _ _
  have ru : r%3≠0 := by
    rw [hpow,show 3^p*3*v=3*(3^p*v) by ring] at ry
    omega
  obtain ⟨code,cert⟩ := table r (Nat.mod_lt _ (by positivity))
  obtain ⟨hk,hcap,hx,hxu,hit,cnt,lt,carry⟩ := cert.resolve_left ru
  let K := clock p r code
  let x0 := donor p r code
  let S := 2^K*r-3^p*x0
  let x := x0+2^K*(3*v)
  have aff : 3^p*x0+S=2^K*r := by
    change 3^p*x0 ≤2^K*r at lt
    dsimp [S]
    omega
  change 0 < x0 at hx
  change x0%3≠0 at hxu
  have xp : 0 < x := by dsimp [x];omega
  have xu : x%3≠0 := by
    dsimp [x]
    rw [show 2^K*(3*v)=3*(2^K*v) by ring]
    exact fun e => hxu (by omega)
  have full : shortcutStep^[K] x=y := by
    dsimp [x]
    rw [shortcutIterate_add_two_pow_mul,hit,cnt]
    rw [←ry,hpow]
    ring
  have count : shortcutOddCount K x=p := by
    dsimp [x]
    rw [shortcutOddCount_add_pow,cnt]
  have balance : 3^p*x+S=2^K*y := calc
    _ = (3^p*x0+S)+2^K*(3^(p+1)*v) := by dsimp [x];rw [hpow];ring
    _ = _ := by rw [aff,←ry];ring
  exact ⟨K,S,x,hk,hcap,xp,xu,full,count,balance,carry⟩

theorem empty_packet (y : ℕ) (hy : 0 < y) (hu : y%3≠0) :
    Packet 0 0 y := by
  exact ⟨0,0,y,by decide,by decide,hy,hu,by simp,by simp [shortcutOddCount],
    by simp,by simp⟩

/-- Compose two actual count-certified inverse packets. The stronger
carry allowance S+3^p ≤2^K*3^p survives exactly. -/
theorem compose (p q A D y : ℕ) (first : Packet p A y)
    (second : ∀ x, 0 < x → x%3≠0 → Packet q D x) :
    Packet (p+q) (A+D) y := by
  obtain ⟨K,S,x,hK,hA,xp,xu,hit,cnt,aff,hS⟩ := first
  obtain ⟨J,R,z,hJ,hD,zp,zu,hit2,cnt2,aff2,hR⟩ := second x xp xu
  have eq : 3^(p+q)*z+(3^p*R+2^J*S)=2^(K+J)*y := calc
    _ = 3^p*(3^q*z+R)+2^J*S := by rw [pow_add];ring
    _ = 2^J*(3^p*x+S) := by rw [aff2];ring
    _ = _ := by rw [aff,pow_add];ring
  have hr : 3^p*R+3^(p+q) ≤2^J*3^(p+q) := calc
    _ = 3^p*(R+3^q) := by rw [pow_add];ring
    _ ≤ 3^p*(2^J*3^q) := Nat.mul_le_mul_left _ hR
    _ = _ := by rw [pow_add];ring
  have hSQ : S+3^(p+q) ≤2^K*3^(p+q) := calc
    _ ≤ 3^q*S+3^(p+q) := by
      have a : 1 ≤(3:ℕ)^q := Nat.pow_pos (by decide)
      have b := Nat.mul_le_mul_right S a
      rw [one_mul] at b
      omega
    _ = 3^q*(S+3^p) := by rw [pow_add];ring
    _ ≤ 3^q*(2^K*3^p) := Nat.mul_le_mul_left _ hS
    _ = _ := by rw [pow_add];ring
  have hs : 2^J*S+2^J*3^(p+q) ≤2^(K+J)*3^(p+q) := calc
    _ = 2^J*(S+3^(p+q)) := by ring
    _ ≤ 2^J*(2^K*3^(p+q)) := Nat.mul_le_mul_left _ hSQ
    _ = _ := by rw [pow_add];ring
  have both : 3^p*R+2^J*S+3^(p+q) ≤2^(K+J)*3^(p+q) := by omega
  have actual : shortcutStep^[K+J] z=y := by rw [iterate_add_apply,hit2,hit]
  have count : shortcutOddCount (K+J) z=p+q := by
    rw [Nat.add_comm K J,shortcutOddCount_add,hit2,cnt2,cnt]
    omega
  exact ⟨K+J,3^p*R+2^J*S,z,by omega,by omega,zp,zu,actual,count,eq,both⟩

/-- Recover the whole affine prefix interface used by the grade compiler. -/
theorem whole (p cap y : ℕ) (packet : Packet p cap y) :
    ∃ K S x : ℕ, p ≤ K ∧ K ≤ cap ∧ 0 < x ∧ x%3≠0 ∧
      3^p*x+S=2^K*y ∧ S ≤2^K*3^p ∧
      ∀ v : ℕ,
        shortcutStep^[K] (x+2^K*9*v)=y+3^(p+2)*v ∧
        3^p*(x+2^K*9*v)+S=2^K*(y+3^(p+2)*v) := by
  obtain ⟨K,S,x,hK,hcap,xp,xu,hit,cnt,aff,hS⟩ := packet
  refine ⟨K,S,x,hK,hcap,xp,xu,aff,(Nat.le_add_right S (3^p)).trans hS,?_⟩
  intro v
  constructor
  · rw [show x+2^K*9*v=x+2^K*(9*v) by ring,
        shortcutIterate_add_two_pow_mul,hit,cnt,pow_add (3:ℕ) p 2]
    norm_num <;> ring
  · calc
      _ = (3^p*x+S)+2^K*(3^(p+2)*v) := by rw [pow_add (3:ℕ) p 2];norm_num;ring
      _ = _ := by rw [aff];ring

#print axioms lift_packet
#print axioms empty_packet
#print axioms compose
#print axioms whole
end CollatzConjecture.ActualInverseBlockPolicyCoreNow
