import Collatz.Community.Ledger.SymbolicAffineMerger

namespace CollatzConjecture.SymbolicAffineFairBits
open Function
open SymbolicAffineMerger (step)
open private step_even step_odd odd_pow bezout from Collatz.Community.Ledger.SymbolicAffineMerger
set_option maxRecDepth 5000
set_option maxHeartbeats 5000000

abbrev State := ℕ × ℤ

def other (s : State) (x : ℤ) : ℤ := 3^s.1*x+s.2

def bit (b : Bool) : ℤ := if b then 1 else 0

/-- The relative state after one tick, with the lower ternary
exponent first. At exponent zero the odd/even branch swaps arms. -/
def next (s : State) (b : Bool) : State :=
  if s.2%2=0 then
    (s.1, if b then (3*s.2+1-3^s.1)/2 else s.2/2)
  else if b then
    if s.1=0 then (1,(1-3*s.2)/2) else (s.1-1,(s.2-3^(s.1-1))/2)
  else (s.1+1,(3*s.2+1)/2)

def slope (s : State) (b : Bool) : ℤ :=
  if b then (if s.1=0 ∧ s.2%2=1 then 1 else 3) else 1

def offset (s : State) (b : Bool) : ℤ :=
  if b then (if s.1=0 ∧ s.2%2=1 then (1+s.2)/2 else 2) else 0

def rebase (s : State) (b : Bool) (z : ℤ) : ℤ := slope s b*z+offset s b

theorem slope_cases (s : State) (b : Bool) : slope s b=1 ∨ slope s b=3 := by
  cases b
  · exact Or.inl rfl
  · by_cases h : s.1=0 ∧ s.2%2=1 <;> simp [slope,h]

/-- Both actual signed shortcuts realize the oriented relative
transition. The chosen input bit removes exactly one binary digit;
the output base has an odd positive affine multiplier. -/
theorem branch_pair (s : State) (b : Bool) (z : ℤ) :
    let x := 2*z+bit b
    let v := rebase s b z
    let y := other (next s b) v
    (step x=v ∧ step (other s x)=y) ∨
      (step x=y ∧ step (other s x)=v) := by
  rcases s with ⟨q,e⟩
  have hp := odd_pow q
  let A : ℤ := 3^q
  have hA : A%2=1 := hp
  let w := e/2
  let c := (A-1)/2
  have hc : A=2*c+1 := by dsimp [c];omega
  by_cases he : e%2=0
  · have hw : e=2*w := by dsimp [w];omega
    cases b
    · left
      simp only [bit, Bool.false_eq_true, if_false, add_zero, rebase, slope,
        offset, one_mul, other, next, Prod.fst, Prod.snd, he, if_true]
      constructor
      · exact step_even z
      · rw [show (3:ℤ)^q*(2*z)+e=2*((3:ℤ)^q*z+w) by rw [hw];ring,step_even]
    · left
      have hswap : ¬ (q=0 ∧ e%2=1) := by omega
      simp only [bit, if_true, rebase, slope, offset, Prod.fst, Prod.snd, hswap,
        if_false, other, next, he, zero_ne_one, and_false]
      constructor
      · exact step_odd z
      · have hy : (3:ℤ)^q*(2*z+1)+e=2*((3:ℤ)^q*z+c+w)+1 := by
          change A*(2*z+1)+e=_
          rw [show (3:ℤ)^q=A by rfl,hw]
          linear_combination hc
        rw [hy,step_odd]
        have hcarry : (3*e+1-(3:ℤ)^q)/2=3*w-c := by
          change (3*e+1-A)/2=_
          omega
        rw [hcarry]
        change 3*(A*z+c+w)+2=A*(3*z+2)+(3*w-c)
        linear_combination -2*hc
  · have he' : e%2=1 := by omega
    have hw : e=2*w+1 := by dsimp [w];omega
    cases b
    · left
      simp only [bit, Bool.false_eq_true, if_false, add_zero, rebase, slope,
        offset, one_mul, other, next, Prod.fst, Prod.snd, he]
      constructor
      · exact step_even z
      · rw [show (3:ℤ)^q*(2*z)+e=2*((3:ℤ)^q*z+w)+1 by rw [hw];ring,step_odd,
          pow_succ]
        have hcarry : (3*e+1)/2=3*w+2 := by omega
        rw [hcarry]
        ring
    · by_cases hq : q=0
      · right
        subst q
        simp only [bit, if_true, rebase, slope, offset, Prod.fst, Prod.snd,
          he', and_self, one_mul, other, next, he, if_false, pow_zero, pow_one, one_ne_zero]
        have h1 : (1+e)/2=w+1 := by omega
        have h2 : (1-3*e)/2= -3*w-1 := by omega
        rw [h1,h2]
        constructor
        · rw [step_odd];ring
        · rw [show 2*z+1+e=2*(z+w+1) by rw [hw];ring,step_even]
          ring
      · left
        have hswap : ¬ (q=0 ∧ e%2=1) := fun h => hq h.1
        simp only [bit, if_true, rebase, slope, offset, Prod.fst, Prod.snd, hswap,
          if_false, other, next, he, hq]
        constructor
        · exact step_odd z
        · have hq' : q-1+1=q := by omega
          have hpow : (3:ℤ)^q=3*(3:ℤ)^(q-1) := by
            conv_lhs => rw [←hq',pow_succ]
            ring
          let B : ℤ := 3^(q-1)
          have hB : B%2=1 := odd_pow _
          have hd : (e-B)/2=(e-B)/2 := rfl
          let d := (e-B)/2
          have hd' : e=B+2*d := by dsimp [d];omega
          have hy : (3:ℤ)^q*(2*z+1)+e=2*(B*(3*z+2)+d) := by
            rw [hpow,hd']
            change (3*B)*(2*z+1)+(B+2*d)=_
            ring
          rw [hy,step_even]
          rfl

/-- Exact branch trace, depending only on the relative state and a
finite list of oriented base bits. -/
def trace : State → List Bool → State
  | s, [] => s
  | s, b::w => trace (next s b) w

/-- A signed integer belongs to the bit-word cylinder. -/
def follows : State → ℤ → List Bool → Prop
  | _, _, [] => True
  | s, x, b::w => x%2=bit b ∧ follows (next s b) (rebase s b ((x-bit b)/2)) w

/-- The final oriented base, for an input following the word. -/
def terminal : State → ℤ → List Bool → ℤ
  | _, x, [] => x
  | s, x, b::w => terminal (next s b) (rebase s b ((x-bit b)/2)) w

private theorem preimage (a c r : ℤ) (H : ℕ) (ha : a=1 ∨ a=3) :
    ∃ z₀ : ℤ, ∀ z : ℤ,
      (∃ k : ℤ, a*z+c=r+2^H*k) ↔ (∃ k : ℤ, z=z₀+2^H*k) := by
  obtain ⟨u,v,huv⟩ : ∃ u v : ℤ, a*u+2^H*v=1 := by
    rcases ha with h|h
    · exact ⟨1,0,by simp [h]⟩
    · rw [h]; exact bezout H
  refine ⟨(r-c)*u,?_⟩
  intro z
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨k*u+v*z,?_⟩
    calc
      z = z*(a*u+2^H*v) := by rw [huv,mul_one]
      _ = (a*z+c-c)*u+2^H*(v*z) := by ring
      _ = _ := by rw [hk];ring
  · rintro ⟨k,hk⟩
    refine ⟨a*k-(r-c)*v,?_⟩
    rw [hk]
    calc
      _ = (r-c)*(a*u+2^H*v)+c+2^H*(a*k-(r-c)*v) := by ring
      _ = _ := by rw [huv];ring

/-- Every oriented word is exactly one whole residue modulo its
length's power of two. There is no independence assumption on the
two original arms. In particular all length-H words have equal
dyadic mass 2^(-H). -/
theorem word_cylinder (s : State) (w : List Bool) :
    ∃ r : ℤ, ∀ x : ℤ, follows s x w ↔ ∃ z : ℤ, x=r+2^w.length*z := by
  induction w generalizing s with
  | nil =>
    refine ⟨0,?_⟩
    intro x
    simp only [follows,List.length_nil,pow_zero,one_mul,zero_add,true_iff]
    exact ⟨x,rfl⟩
  | cons b w ih =>
    obtain ⟨r,hr⟩ := ih (next s b)
    obtain ⟨z₀,hz₀⟩ := preimage (slope s b) (offset s b) r w.length (slope_cases s b)
    refine ⟨2*z₀+bit b,?_⟩
    intro x
    simp only [follows,List.length_cons,pow_succ]
    rw [hr]
    change (x%2=bit b ∧ (∃ k : ℤ, slope s b*((x-bit b)/2)+offset s b=r+2^w.length*k)) ↔ _
    rw [hz₀]
    have hb : bit b=0 ∨ bit b=1 := by cases b <;> simp [bit]
    constructor
    · rintro ⟨hp,k,hk⟩
      refine ⟨k,?_⟩
      have hx : x=2*((x-bit b)/2)+bit b := by omega
      linear_combination hx+2*hk
    · rintro ⟨k,hk⟩
      have hx : x=2*(z₀+2^w.length*k)+bit b := by rw [hk];ring
      constructor
      · rcases hb with h|h <;> rw [hx,h] <;> omega
      · refine ⟨k,?_⟩
        rw [hx]
        omega

/-- Both genuine signed iterates are the oriented terminal pair,
possibly in reverse order. -/
theorem terminal_pair (s : State) (x : ℤ) (w : List Bool) (h : follows s x w) :
    let v := terminal s x w
    let y := other (trace s w) v
    (step^[w.length] x=v ∧ step^[w.length] (other s x)=y) ∨
      (step^[w.length] x=y ∧ step^[w.length] (other s x)=v) := by
  induction w generalizing s x with
  | nil => left; simp [terminal,trace]
  | cons b w ih =>
    simp only [follows] at h
    have hx : x=2*((x-bit b)/2)+bit b := by omega
    have hb := branch_pair s b ((x-bit b)/2)
    simp only [←hx] at hb
    have ht := ih (next s b) (rebase s b ((x-bit b)/2)) h.2
    simp only [terminal,trace,List.length_cons,iterate_succ_apply]
    rcases hb with ⟨h1,h2⟩|⟨h1,h2⟩ <;> rw [h1,h2]
    · exact ht
    · rcases ht with ⟨h1,h2⟩|⟨h1,h2⟩
      · exact Or.inr ⟨h2,h1⟩
      · exact Or.inl ⟨h2,h1⟩

/-- Absorption of the relative state proves the genuine equal-clock
merger on the entire respective cylinder. -/
theorem absorbed_cylinder (s : State) (w : List Bool) (h : trace s w=(0,0)) :
    ∃ r : ℤ, ∀ z : ℤ, step^[w.length] (r+2^w.length*z)=
      step^[w.length] (other s (r+2^w.length*z)) := by
  obtain ⟨r,hr⟩ := word_cylinder s w
  refine ⟨r,?_⟩
  intro z
  have hp := terminal_pair s _ w ((hr _).2 ⟨z,rfl⟩)
  rw [h] at hp
  simp only [other,Prod.fst,Prod.snd,pow_zero,one_mul,add_zero] at hp ⊢
  rcases hp with ⟨h1,h2⟩|⟨h1,h2⟩ <;> rw [h1,h2]

/-- Every input follows one word at each specified length. -/
theorem word_exists (s : State) (x : ℤ) (H : ℕ) :
    ∃ w : List Bool, w.length=H ∧ follows s x w := by
  induction H generalizing s x with
  | zero => exact ⟨[],rfl,trivial⟩
  | succ H ih =>
    let b : Bool := decide (x%2=1)
    have hb : x%2=bit b := by
      by_cases h : x%2=1
      · simp [b,bit,h]
      · have h0 : x%2=0 := by omega
        simp [b,bit,h,h0]
    obtain ⟨w,hw,hf⟩ := ih (next s b) (rebase s b ((x-bit b)/2))
    exact ⟨b::w,by simp [hw],hb,hf⟩

/-- Distinct words of the same length occupy disjoint residues. -/
theorem word_unique (s : State) (x : ℤ) (v w : List Bool)
    (hlen : v.length=w.length) (hv : follows s x v) (hw : follows s x w) : v=w := by
  induction v generalizing s x w with
  | nil => cases w <;> simp_all
  | cons b v ih =>
    cases w with
    | nil => simp at hlen
    | cons c w =>
      simp only [follows] at hv hw
      have he : bit b=bit c := hv.1.symm.trans hw.1
      have hbc : b=c := by cases b <;> cases c <;> simp_all [bit]
      subst c
      have hlen' : v.length=w.length := by simpa using hlen
      exact congrArg (List.cons b) (ih _ _ _ hlen' hv.2 hw.2)

/-- Along an entire word cylinder the terminal oriented base
changes by a strictly positive integer multiple of the lift. -/
theorem terminal_shift (s : State) (x : ℤ) (w : List Bool) (h : follows s x w) :
    ∃ A : ℤ, 0<A ∧ ∀ z : ℤ,
      follows s (x+2^w.length*z) w ∧
        terminal s (x+2^w.length*z) w=terminal s x w+A*z := by
  induction w generalizing s x with
  | nil => exact ⟨1,by decide,by simp [terminal,follows]⟩
  | cons b w ih =>
    simp only [follows] at h
    obtain ⟨A,hA,hall⟩ := ih (next s b) (rebase s b ((x-bit b)/2)) h.2
    have ha : 0<slope s b := by rcases slope_cases s b with h|h <;> omega
    refine ⟨A*slope s b,mul_pos hA ha,?_⟩
    intro z
    have eq : x+2^(b::w).length*z=x+2*(2^w.length*z) := by
      simp only [List.length_cons,pow_succ];ring
    have p : (x+2*(2^w.length*z))%2=bit b := by omega
    have quotient : (x+2*(2^w.length*z)-bit b)/2=(x-bit b)/2+2^w.length*z := by omega
    have base_eq : rebase s b ((x-bit b)/2+2^w.length*z)=
      rebase s b ((x-bit b)/2)+2^w.length*(slope s b*z) := by
      simp only [rebase];ring
    rw [eq]
    simp only [follows,terminal,quotient,base_eq]
    refine ⟨⟨p,(hall (slope s b*z)).1⟩,?_⟩
    rw [(hall (slope s b*z)).2]
    ring

private theorem pair_eq (s : State) (x : ℤ) (w : List Bool)
    (hf : follows s x w) (hm : step^[w.length] x=step^[w.length] (other s x)) :
    other (trace s w) (terminal s x w)=terminal s x w := by
  rcases terminal_pair s x w hf with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact h2.symm.trans (hm.symm.trans h1)
  · exact h1.symm.trans (hm.trans h2)

/-- Equality at two consecutive lifts of one word cylinder forces
symbolic absorption, not just accidental equality at one input. -/
theorem trace_absorbs (s : State) (x : ℤ) (w : List Bool) (hf : follows s x w)
    (h0 : step^[w.length] x=step^[w.length] (other s x))
    (h1 : step^[w.length] (x+2^w.length)=step^[w.length] (other s (x+2^w.length))) :
    trace s w=(0,0) := by
  obtain ⟨A,hA,hall⟩ := terminal_shift s x w hf
  have hs := hall 1
  simp only [mul_one] at hs
  have eq0 := pair_eq s x w hf h0
  have eq1 := pair_eq s (x+2^w.length) w hs.1 h1
  rw [hs.2] at eq1
  generalize ht : trace s w = r at eq0 eq1 ⊢
  rcases r with ⟨q,e⟩
  simp only [other,Prod.fst,Prod.snd] at eq0 eq1
  have hprod : ((3:ℤ)^q-1)*A=0 := by linear_combination eq1-eq0
  have hp : (3:ℤ)^q=1 := by
    rcases mul_eq_zero.mp hprod with h|h <;> omega
  have hq : q=0 := by
    by_contra h
    cases q with
    | zero => exact h rfl
    | succ q =>
      rw [pow_succ] at hp
      have hpos : 0<(3:ℤ)^q := by positivity
      omega
  subst q
  simp only [pow_zero,one_mul] at eq0
  have he : e=0 := by omega
  subst e
  rfl

#print axioms branch_pair
#print axioms word_cylinder
#print axioms terminal_pair
#print axioms absorbed_cylinder
#print axioms word_unique
#print axioms trace_absorbs
end CollatzConjecture.SymbolicAffineFairBits
