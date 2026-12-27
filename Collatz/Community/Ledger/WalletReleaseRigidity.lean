import Collatz.Community.Ledger.WalletReleaseAnchor
namespace CollatzConjecture.WalletReleaseRigidity
open WalletReleaseAnchor (phases)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

structure State where
  a : ℤ
  b : ℤ
  gap : ℤ
  deriving DecidableEq,Repr
def step (n : ℤ) := if n%2=0 then n/2 else (3*n+3)/2
def next (s : State) : State :=⟨step s.a,step s.b,s.gap+s.b%2-s.a%2⟩
def Hit (s : State) := s.a=s.b ∧ s.gap=0
def Dead (s : State) := s.a= -3 ∧ (0<s.b ∨ s.gap<0 ∨ (s.b= -3 ∧ s.gap≠0))
instance (s : State) : Decidable (Hit s) :=by unfold Hit;infer_instance
instance (s : State) : Decidable (Dead s) :=by unfold Dead;infer_instance
def Safe (s : State) :=∀ j : ℕ,¬Hit (next^[j] s)

private theorem pos {n : ℤ} (h : 0<n) : 0<step n :=by unfold step;split <;> omega
private theorem dead_next {s : State} (h : Dead s) : Dead (next s) :=by
  obtain ⟨a,h⟩:=h
  have root:step s.a= -3:=by rw [a];decide
  refine ⟨root,?_⟩
  rcases h with b|g|⟨b,g⟩
  · exact Or.inl (pos b)
  · right;left;change s.gap+s.b%2-s.a%2<0;rw [a];omega
  · right;right
    constructor
    · change step s.b= -3;rw [b];decide
    · change s.gap+s.b%2-s.a%2≠0;rw [b,a];omega
private theorem dead_now {s : State} (h : Dead s) : ¬Hit s :=by
  rcases h with ⟨a,b|g|⟨b,g⟩⟩ <;> rintro ⟨eq,z⟩ <;> omega
theorem dead_safe {s : State} (h : Dead s) : Safe s :=by
  intro j
  induction j generalizing s with
  | zero =>exact dead_now h
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    exact ih (dead_next h)

def check : ℕ → State → Bool
  | 0,s=>decide (Dead s)
  | h+1,s=>if Dead s then true else decide (¬Hit s) && check h (next s)
theorem sound {d : ℕ} {s : State} (h : check d s=true) : Safe s :=by
  induction d generalizing s with
  | zero =>exact dead_safe (of_decide_eq_true h)
  | succ d ih =>
    simp only [check] at h
    split at h
    · exact dead_safe (by assumption)
    · obtain ⟨now,later⟩:=Bool.and_eq_true_iff.mp h
      intro j
      cases j with
      | zero =>exact of_decide_eq_true now
      | succ j =>rw [Function.iterate_succ_apply];exact ih later j

def alpha (x : ℤ) : ℤ :=if x%2=0 then -1 else -2
def pool : List ℤ := [-1,0,1,2]++phases
def seed (x y : ℤ) (h : ℕ) : State :=
  ⟨3*alpha x,3*y+3^h*(alpha x-x),(h:ℤ)-1⟩
theorem finite : ∀ x∈phases,∀ y∈pool,∀ h∈List.range 5,
    (x=y ∧ h=1) ∨ check 13 (seed x y h)=true :=by decide +kernel

theorem mid {x y : ℤ} {h : ℕ} (hx : x∈phases) (hy : y∈pool) (small : h<5)
    (win : ∃ j : ℕ,Hit (next^[j] (seed x y h))) : x=y ∧ h=1 :=by
  rcases finite x hx y hy h (List.mem_range.mpr small) with id|cert
  · exact id
  · obtain ⟨j,hit⟩:=win
    exact False.elim (sound cert j hit)

theorem large {a x y : ℤ} {h : ℕ} (hx : x∈phases) (hy : y∈pool) (aDef : a=alpha x)
    (hlarge : 5≤h) : 0<3*y+(3:ℤ)^h*(a-x) :=by
  have bounds : ∀ x∈phases,∀ y∈pool,0<alpha x-x ∧ 0<3*y+243*(alpha x-x) :=by decide +kernel
  obtain ⟨p,base⟩:=bounds x hx y hy
  have cmp:(243:ℤ)≤3^h:=by exact pow_le_pow_right₀ (by decide : (1:ℤ)≤3) hlarge
  have step:=Int.mul_le_mul_of_nonneg_right cmp (le_of_lt p)
  rw [aDef];omega

theorem low_grade {d receiverOdds sourceOdds : ℕ} {gap : ℤ}
    (receiver : receiverOdds≤d) (source : d ≤ sourceOdds+1)
    (matched : gap+receiverOdds=sourceOdds) : -1≤gap :=by omega

theorem unique {x y : ℤ} {h : ℕ} (hx : x∈phases) (hy : y∈pool)
    (win : ∃ j : ℕ,Hit (next^[j] (seed x y h))) : x=y ∧ h=1 :=by
  by_cases bounded:h<5
  · exact mid hx hy bounded win
  have positive:=large hx hy (a:=alpha x) rfl (by omega : 5≤h)
  have a : alpha x= -1 ∨ alpha x= -2 :=by unfold alpha;split <;> simp
  obtain ⟨j,hit⟩:=win
  cases j with
  | zero =>
    have eq:=hit.1
    change 3*alpha x=3*y+3^h*(alpha x-x) at eq
    omega
  | succ j =>
    rw [Function.iterate_succ_apply] at hit
    have dead : Dead (next (seed x y h)) :=by
      refine ⟨?_,Or.inl (pos positive)⟩
      change step (3*alpha x)= -3
      rcases a with a|a <;> rw [a] <;> decide
    exact False.elim (dead_safe dead j hit)

#print axioms unique
#print axioms low_grade
#print axioms sound
#print axioms mid
#print axioms large
end CollatzConjecture.WalletReleaseRigidity
