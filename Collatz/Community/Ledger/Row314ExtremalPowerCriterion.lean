import Collatz.Community.Ledger.Row314ExtremalPowerHit

namespace CollatzConjecture.Row314ExtremalPowerCriterion
open Row314ExtremalPowerHit

private def Test (b : ℕ) : Prop :=
  ∃ k : ℕ, 6561*b+33710=2^k ∨ 6561*b+39470=2^k ∨ 6561*b+69166=2^k

private theorem step_bound (x : ℕ) : x≤2*shortcutStep x := by
  unfold shortcutStep
  split_ifs with ev
  · have := Nat.even_iff.mp ev
    omega
  · have hx : x%2≠0 := fun h => ev (Nat.even_iff.mpr h)
    omega

private theorem hit_bound {i x : ℕ} (hit : shortcutStep^[i] x=1) : x≤2^i := by
  induction i generalizing x with
  | zero => change x=1 at hit; omega
  | succ i ih =>
    rw [Function.iterate_succ_apply] at hit
    have h := ih hit
    have h' := step_bound x
    rw [pow_succ]
    omega

private theorem hit_power_or_bound {i x : ℕ} (hit : shortcutStep^[i] x=1) :
    (∃ k : ℕ, x=2^k) ∨ 3*x≤2^i := by
  induction i generalizing x with
  | zero => exact Or.inl ⟨0, by simpa using hit⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply] at hit
    by_cases ev : Even x
    · have hx := Nat.even_iff.mp ev
      rcases ih hit with ⟨k,h⟩|small
      · left
        refine ⟨k+1,?_⟩
        rw [pow_succ]
        simp only [shortcutStep,ev,ite_true] at h
        omega
      · right
        simp only [shortcutStep,ev,ite_true] at small
        rw [pow_succ]
        omega
    · right
      have hx : x%2≠0 := fun h => ev (Nat.even_iff.mpr h)
      have small := hit_bound hit
      simp only [shortcutStep,ev,ite_false] at small
      rw [pow_succ]
      omega

private structure Ray where
  a : ℕ
  s : ℕ

private def value (r : Ray) (v : ℕ) : ℕ := r.a+r.s*v
private def restrict (r : Ray) (bit : ℕ) : Ray := ⟨value r bit,2*r.s⟩

private def after (r : Ray) (bit : ℕ) : Ray :=
  let a := value r bit
  if a%2=0 then ⟨a/2,r.s⟩ else ⟨(3*a+1)/2,3*r.s⟩

private theorem restrict_eq (r : Ray) (bit v : ℕ) :
    value (restrict r bit) v=value r (bit+2*v) := by
  unfold restrict value
  ring

private theorem after_eq (r : Ray) (bit v : ℕ) :
    value (after r bit) v=shortcutStep (value r (bit+2*v)) := by
  let a := value r bit
  have eq : value r (bit+2*v)=a+2*(r.s*v) := by dsimp [a,value]; ring
  rw [eq]
  by_cases even : a%2=0
  · have he : Even (a+2*(r.s*v)) := Nat.even_iff.mpr (by omega)
    have hv : after r bit=⟨a/2,r.s⟩ := ite_eq_left even
    rw [hv]
    change a/2+r.s*v=shortcutStep (a+2*(r.s*v))
    rw [shortcutStep,ite_eq_left he]
    omega
  · have he : ¬Even (a+2*(r.s*v)) := fun h => even (by have := Nat.even_iff.mp h; omega)
    have hv : after r bit=⟨(3*a+1)/2,3*r.s⟩ := ite_eq_right even
    rw [hv]
    change (3*a+1)/2+(3*r.s)*v=shortcutStep (a+2*(r.s*v))
    rw [shortcutStep,ite_eq_right he,Nat.mul_assoc]
    omega

private def expensive (m : ℕ) (b x : Ray) : Bool :=
  decide (8192*b.a< m*x.a ∧ 8192*b.s≤ m*x.s)

private theorem expensive_at {m : ℕ} {b x : Ray} (h : expensive m b x=true) (v : ℕ) :
    8192*value b v< m*value x v := by
  obtain ⟨ha,hs⟩ := of_decide_eq_true h
  have hh := Nat.mul_le_mul_right v hs
  unfold value
  simp only [Nat.mul_add,← Nat.mul_assoc]
  omega

private def sameDegree (m o : ℕ) (b x : Ray) : Bool :=
  decide (m*x.a=6561*b.a+o ∧ m*x.s=6561*b.s)

private theorem sameDegree_at {m o : ℕ} {b x : Ray} (h : sameDegree m o b x=true) (v : ℕ) :
    m*value x v=6561*value b v+o := by
  obtain ⟨ha,hs⟩ := of_decide_eq_true h
  unfold value
  simp only [Nat.mul_add,← Nat.mul_assoc,ha,hs]
  omega

private def exit (m : ℕ) (b x y : Ray) : Bool :=
  expensive m b x || expensive m b y ||
    (expensive (3*m) b x &&
     (sameDegree m 33710 b x || sameDegree m 39470 b x || sameDegree m 69166 b x))

private def HasHit (j b x : ℕ) : Prop :=
  ∃ i : ℕ, 2^j*2^i≤8192*b ∧ shortcutStep^[i] x=1

private theorem no_hit {j : ℕ} {b x : Ray} {v : ℕ} (h : expensive (2^j) b x=true)
    (hit : HasHit j (value b v) (value x v)) : False := by
  obtain ⟨i,cap,run⟩ := hit
  have h₁ := expensive_at h v
  have h₂ := Nat.mul_le_mul_left (2^j) (hit_bound run)
  omega

private theorem exit_ok {j : ℕ} {b x y : Ray} {v : ℕ} (h : exit (2^j) b x y=true)
    (lo : HasHit j (value b v) (value x v)) (hi : HasHit j (value b v) (value y v)) :
    Test (value b v) := by
  simp only [exit,Bool.or_eq_true,Bool.and_eq_true] at h
  rcases h with (le|ue)|⟨big,route⟩
  · exact (no_hit le lo).elim
  · exact (no_hit ue hi).elim
  obtain ⟨i,cap,run⟩ := lo
  have power : ∃ z : ℕ, value x v=2^z := by
    rcases hit_power_or_bound run with pow|small
    · exact pow
    · have h₁ := expensive_at big v
      have h₂ := Nat.mul_le_mul_left (2^j) small
      rw [show 3*2^j*value x v=2^j*(3*value x v) by ring] at h₁
      omega
  obtain ⟨z,pow⟩ := power
  refine ⟨j+z,?_⟩
  rw [pow_add,← pow]
  rcases route with (first|second)|third
  · exact Or.inl (sameDegree_at first v).symm
  · exact Or.inr (Or.inl (sameDegree_at second v).symm)
  · exact Or.inr (Or.inr (sameDegree_at third v).symm)

private def check : ℕ → ℕ → Ray → Ray → Ray → Bool
  | 0,j,b,x,y => exit (2^j) b x y
  | fuel+1,j,b,x,y => exit (2^j) b x y ||
    (decide (1<x.a ∧ 1<y.a) &&
     check fuel (j+1) (restrict b 0) (after x 0) (after y 0) &&
     check fuel (j+1) (restrict b 1) (after x 1) (after y 1))

private theorem step_hit {j b x : ℕ} (large : 1<x) (hit : HasHit j b x) :
    HasHit (j+1) b (shortcutStep x) := by
  obtain ⟨i,cap,run⟩ := hit
  cases i with
  | zero => change x=1 at run; omega
  | succ i =>
    rw [Function.iterate_succ_apply] at run
    exact ⟨i, by simpa only [pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using cap,run⟩

private theorem check_ok {fuel j : ℕ} {b x y : Ray} {v : ℕ} (ok : check fuel j b x y=true)
    (lo : HasHit j (value b v) (value x v)) (hi : HasHit j (value b v) (value y v)) :
    Test (value b v) := by
  induction fuel generalizing j b x y v with
  | zero => exact exit_ok ok lo hi
  | succ f ih =>
    simp only [check,Bool.or_eq_true,Bool.and_eq_true] at ok
    rcases ok with done|⟨⟨pre,zero⟩,one⟩
    · exact exit_ok done lo hi
    obtain ⟨lx,ly⟩ := of_decide_eq_true pre
    have go (bit u : ℕ) (addr : bit+2*u=v)
        (pass : check f (j+1) (restrict b bit) (after x bit) (after y bit)=true) :
        Test (value b v) := by
      have l := step_hit (show 1<value x v by unfold value; omega) lo
      have h := step_hit (show 1<value y v by unfold value; omega) hi
      rw [← addr,← restrict_eq b bit u,← after_eq x bit u] at l
      rw [← addr,← restrict_eq b bit u,← after_eq y bit u] at h
      simpa only [restrict_eq,addr] using ih pass l h
    by_cases ev : v%2=0
    · exact go 0 (v/2) (by omega) zero
    · exact go 1 (v/2) (by omega) one

private theorem physical_check : check 16 6 ⟨82,576⟩ ⟨107,729⟩ ⟨935,6561⟩=true := by
  decide

private theorem initial {b x : ℕ} (bp : b≠0) (large : 64≤x)
    (supplied : ∃ i≤b.log2+13, shortcutStep^[i] x=1) :
    HasHit 6 b (shortcutStep^[6] x) := by
  obtain ⟨i,when_,hit⟩ := supplied
  have ix : 6≤ i := by
    by_contra! small
    have top : (2:ℕ)^i≤2^5 := Nat.pow_le_pow_right (by decide) (by omega)
    have bound := hit_bound hit
    omega
  have eq : i=(i-6)+6 := by omega
  have cap := Nat.pow_le_pow_right (by decide : 0<2) when_
  rw [pow_add] at cap
  have small := Nat.log2_self_le bp
  have combine : (2:ℕ)^i=2^(i-6)*64 := by conv_lhs => rw [eq,pow_add,show (2:ℕ)^6=64 by decide]
  refine ⟨i-6,?_,?_⟩
  · rw [combine,show (2:ℕ)^13=8192 by decide] at cap
    rw [show (2:ℕ)^6=64 by decide]
    omega
  · conv at hit => lhs; rw [eq,Function.iterate_add_apply]
    exact hit

/-- Separate forward clocks within the physical buyer's bit length plus twelve force one
of the three literal affine powers. -/
theorem power_of_hits (t : ℕ)
    (lo : ∃ i≤(buyer t).log2+13, shortcutStep^[i] (buyer t)=1)
    (hi : ∃ i≤(buyer t).log2+13, shortcutStep^[i] (9*buyer t-1)=1) :
    ∃ k : ℕ, 6561*buyer t+33710=2^k ∨ 6561*buyer t+39470=2^k ∨ 6561*buyer t+69166=2^k := by
  have bp : buyer t≠0 := by unfold buyer; omega
  have low := initial bp (show 64≤buyer t by unfold buyer; omega) lo
  have high := initial bp (show 64≤9*buyer t-1 by unfold buyer; omega) hi
  have L : shortcutStep^[6] (buyer t)=107+729*t := by
    rw [show buyer t=82+2^6*(9*t) by unfold buyer; omega,shortcutIterate_add_pow]
    rw [show shortcutStep^[6] 82=107 by decide,show shortcutSlope 6 82=81 by decide]
    omega
  have U : shortcutStep^[6] (9*buyer t-1)=935+6561*t := by
    rw [show 9*buyer t-1=737+2^6*(81*t) by unfold buyer; omega,shortcutIterate_add_pow]
    rw [show shortcutStep^[6] 737=935 by decide,show shortcutSlope 6 737=81 by decide]
    omega
  rw [L] at low
  rw [U] at high
  exact check_ok (v:=t) physical_check low high

theorem hits_iff_power (t : ℕ) :
    ((∃ i≤(buyer t).log2+13, shortcutStep^[i] (buyer t)=1) ∧
     (∃ i≤(buyer t).log2+13, shortcutStep^[i] (9*buyer t-1)=1)) ↔
    ∃ k : ℕ, 6561*buyer t+33710=2^k ∨ 6561*buyer t+39470=2^k ∨ 6561*buyer t+69166=2^k := by
  constructor
  · rintro ⟨lo,hi⟩
    exact power_of_hits t lo hi
  · rintro ⟨k,h⟩
    obtain ⟨lo,hi,clock⟩ := power_hit h
    exact ⟨⟨k,clock.le,lo⟩,⟨k,clock.le,hi⟩⟩

#print axioms power_of_hits
#print axioms hits_iff_power
end CollatzConjecture.Row314ExtremalPowerCriterion
