import Mathlib

namespace CollatzConjecture.SmallDepthLowerArmBarrier

set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 4096

/-- The affine form has constant `a` and slope `2^p * 3^q`. -/
structure Chart where
  a : ℕ
  p : ℕ
  q : ℕ
  deriving DecidableEq

def Chart.slope (s : Chart) : ℕ := 2^s.p * 3^s.q
def Chart.evenPre (s : Chart) : Chart := ⟨2*s.a,s.p+1,s.q⟩
def Chart.oddPre (s : Chart) : Chart := ⟨(2*s.a-1)/3,s.p+1,s.q-1⟩
def Chart.oddAllowed (s : Chart) : Prop := 0<s.q ∧ s.a%3=2
instance (s : Chart) : Decidable s.oddAllowed := by delta Chart.oddAllowed; infer_instance

def Edge (s t : Chart) : Prop := t=s.evenPre ∨ (s.oddAllowed ∧ t=s.oddPre)

def Walk : ℕ → Chart → Chart → Prop
  | 0, s, t => s=t
  | k+1, s, t => ∃ u, Edge s u ∧ Walk k u t

theorem edge_power {s t : Chart} (h : Edge s t) : t.p=s.p+1 ∧ s.p+s.q≤t.p+t.q := by
  rcases h with rfl|⟨⟨positive,_⟩,rfl⟩ <;> simp only [Chart.evenPre,Chart.oddPre,true_and] <;> omega

theorem walk_power {k : ℕ} {s t : Chart} (h : Walk k s t) :
    t.p=s.p+k ∧ s.p+s.q≤t.p+t.q := by
  induction k generalizing s with
  | zero => change s=t at h; subst s; omega
  | succ k ih =>
    obtain ⟨u,one,following⟩:=h
    obtain ⟨step,mono⟩:=edge_power one
    obtain ⟨last,more⟩:=ih following
    omega

/-- At the original tariff these bounds hold at the constant member of a candidate chart. -/
def rate (a : ℕ) : ℕ :=
  if a%288=244 then 60831 else if a%144=91 then 81000 else if a%288=82 then 243000 else 2097152000

def admissible (b d : ℕ × ℕ) : Prop :=
  0<d.1 ∧ d.1%9=1 ∧ d.2%9=0 ∧ rate d.1*d.1<81000*b.1 ∧ 60831*d.2≤81000*b.2
instance (b d : ℕ × ℕ) : Decidable (admissible b d) := by delta admissible; infer_instance

def localCheck (b : ℕ × ℕ) (s : Chart) : Bool :=
  let lower := (s.a,s.slope)
  let upper := ((s.a+1)/9,s.slope/9)
  decide (admissible b lower → lower=b) &&
    decide ((s.a%9=8 ∧ 2 ≤ s.q ∧ admissible b upper) → upper=b)

def cert (b : ℕ × ℕ) (cap : ℕ) : ℕ → Chart → Bool
  | 0, s => if cap<s.p+s.q then true else localCheck b s
  | k+1, s => if cap<s.p+s.q then true else
      localCheck b s && (cert b cap k s.evenPre && (if s.oddAllowed then cert b cap k s.oddPre else true))

theorem cert_complete {b : ℕ × ℕ} {cap fuel k : ℕ} {s t : Chart}
    (ok : cert b cap fuel s=true) (h : Walk k s t) (budget : k≤fuel) (affordable : t.p+t.q≤cap) :
    localCheck b t=true := by
  have bound : ¬cap<s.p+s.q := by have := (walk_power h).2; omega
  induction fuel generalizing s k with
  | zero =>
    have : k=0 := by omega
    subst k
    change s=t at h
    subst s
    simpa only [cert,ite_eq_right bound] using ok
  | succ fuel ih =>
    simp only [cert,ite_eq_right bound,Bool.and_eq_true] at ok
    cases k with
    | zero => change s=t at h; subst s; exact ok.1
    | succ k =>
      obtain ⟨u,first,rest⟩:=h
      have small : k≤fuel := by omega
      have ub : ¬cap<u.p+u.q := by have := (walk_power rest).2; omega
      rcases first with rfl|⟨odd,rfl⟩
      · exact ih ok.2.1 rest small ub
      · exact ih (by simpa only [ite_eq_left odd] using ok.2.2) rest small ub

def parent (i : Fin 2) : ℕ × ℕ := if i=0 then
  (245341696180337036492788,1089261790808475313373184) else
  (1213574399121203981713396,9803356117276277820358656)

def terminal (i : Fin 2) : Chart := if i=0 then
  ⟨563802405060375506740115961573299,0,70⟩ else
  ⟨2788829520609923596798402171427387,0,72⟩

def cap (i : Fin 2) : ℕ := if i=0 then 83 else 86

private theorem certified_zero : cert (parent 0) (cap 0) (cap 0) (terminal 0)=true := by decide +kernel
private theorem certified_one : cert (parent 1) (cap 1) (cap 1) (terminal 1)=true := by decide +kernel

theorem backward_certificate (i : Fin 2) {k : ℕ} {s : Chart}
    (path : Walk k (terminal i) s) (size : s.p+s.q≤cap i) : localCheck (parent i) s=true := by
  have small : k≤cap i := by have := (walk_power path).1; omega
  apply cert_complete _ path small size
  fin_cases i
  · exact certified_zero
  · exact certified_one

theorem lower_candidate_eq_parent (i : Fin 2) {k : ℕ} {s : Chart}
    (path : Walk k (terminal i) s) (size : s.p+s.q≤cap i)
    (rank : admissible (parent i) (s.a,s.slope)) :
    (s.a,s.slope)=parent i := by
  have ok := backward_certificate i path size
  simp only [localCheck,Bool.and_eq_true] at ok
  exact of_decide_eq_true ok.1 rank

theorem upper_candidate_eq_parent (i : Fin 2) {k : ℕ} {s : Chart}
    (path : Walk k (terminal i) s) (size : s.p+s.q≤cap i)
    (phase : s.a%9=8) (factor : 2 ≤ s.q)
    (rank : admissible (parent i) ((s.a+1)/9,s.slope/9)) :
    ((s.a+1)/9,s.slope/9)=parent i := by
  have ok := backward_certificate i path size
  simp only [localCheck,Bool.and_eq_true] at ok
  exact of_decide_eq_true ok.2 ⟨phase,factor,rank⟩

#print axioms backward_certificate
#print axioms lower_candidate_eq_parent
#print axioms upper_candidate_eq_parent
end CollatzConjecture.SmallDepthLowerArmBarrier
