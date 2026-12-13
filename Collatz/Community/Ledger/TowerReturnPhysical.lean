import Collatz.Community.Ledger.TowerReturnRealization
namespace CollatzConjecture.TowerReturnWords

/-- At each physical parent with the displayed room, every schedule supplies
N distinct cofactors in the full common open price interval. -/
theorem placements (B s N : ℕ) (w : List Bool)
    (room : 8*(2^s*(3*2^(10+clocks w)))*(N+1)  ≤  B) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ i<N,
      Named w (3^(s+2)*f i) ∧ f i%3=1 ∧ B<8*(2^s*f i) ∧ 4*(2^s*f i) ≤ B := by
  let M:=2^(10+clocks w)
  obtain ⟨e,he,good⟩ := named_progression w (s+2) 1 3 (by decide)
  let a:=2^s
  let p:=a*(3*M)
  let j:=B/(8*p)
  let f:=fun i => 1+3*(e+M*(j+1+i))
  have ap : 0<a := Nat.two_pow_pos s
  have mp : 0<M := Nat.two_pow_pos _
  have pp : 0<p := by dsimp [p];positivity
  have mono : StrictMono f := by
    intro i k hk
    have grow:=Nat.mul_lt_mul_of_pos_left (show j+1+i<j+1+k by omega) mp
    dsimp [f];omega
  refine ⟨f,mono,fun i hi => ⟨good _,by dsimp [f];omega,?_⟩⟩
  have rb : (8*p)*j  ≤  B := Nat.mul_div_le B _
  have rt : B < (8*p)*(j+1) := by
    have rem:=Nat.mod_lt B (by positivity : 0<8*p)
    have eq:=Nat.mod_add_div B (8*p)
    dsimp [j];rw [Nat.mul_add,Nat.mul_one];omega
  have small : a*(1+3*e)<p := by
    change a*(1+3*e)<a*(3*M)
    apply Nat.mul_lt_mul_of_pos_left _ ap
    change e<M at he;omega
  have qr : a*f i=a*(1+3*e)+p*j+p*(i+1) := by dsimp [f,p];ring
  have delta := Nat.mul_le_mul_left p (show i+1  ≤  N by omega)
  have shift : p ≤ p*(i+1) := by rw [Nat.mul_add,Nat.mul_one];omega
  have up : 8*(p*j) ≤ B := by convert rb using 1;ring
  have lo : B<8*(p*j)+8*p := by convert rt using 1;ring
  change 8*p*(N+1) ≤ B at room
  have space : 8*(p*N)+8*p ≤ B := by convert room using 1;ring
  change B<8*(a*f i) ∧ 4*(a*f i) ≤ B
  omega

/-- A word persists as a unique certificate after factoring the binary price. -/
theorem odd_coordinates {s t u v : ℕ} (hu : Odd u) (hv : Odd v)
    (eq : 2^s*u = 2^t*v) : s=t ∧ u=v := by
  have notLt {a b x y : ℕ} (odd : Odd x) (h : 2^a*x=2^b*y) (lt : a<b) : False := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show a+1  ≤  b by omega)
    have pp := Nat.two_pow_pos a
    rw [hk,pow_add,pow_succ] at h
    have m : 2^a*x = 2^a*(2*(2^k*y)) := by convert h using 1;ring
    have cancel:=Nat.eq_of_mul_eq_mul_left pp m
    obtain ⟨l,ol⟩:=odd
    omega
  have first : s=t := by
    rcases lt_trichotomy s t with l|eq|l
    · exact False.elim (notLt hu eq l)
    · exact eq
    · exact False.elim (notLt hv eq.symm l)
  subst t
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos s) eq⟩

theorem named_facts {w : List Bool} {c : ℕ} (h : Named w c) :
    c%1024=841 ∧ Odd c ∧ ∃ z, Segment (c-1) (3*c-1) (10+clocks w) z z := by
  obtain ⟨t,z,rfl,ok⟩ := h
  exact ⟨by omega,⟨420+512*t,by omega⟩,z,exact ok⟩


/-- In this crest phase both upper arms agree at time two, before
either can meet the lower arm. -/
theorem gap_two {w : List Bool} {c : ℕ} (h : Named w c) :
    ∃ z, Segment (c-1) (3*c-1) (10+clocks w) z z ∧
      Segment (c-1) (9*c-1) (10+clocks w) z z := by
  obtain ⟨t,z,rfl,ok⟩ := h
  have one:=exact ok
  let c:=841+1024*t
  have top : shortcutStep^[2] (3*c-1)=shortcutStep^[2] (9*c-1) := by
    have aa : 3*c-1=2522+2^2*(768*t) := by dsimp [c];omega
    have bb : 9*c-1=7568+2^2*(2304*t) := by dsimp [c];omega
    rw [aa,bb,shortcutIterate_add_pow,shortcutIterate_add_pow]
    have a : shortcutStep^[2] 2522=1892 := by decide
    have b : shortcutStep^[2] 7568=1892 := by decide
    have e : shortcutSlope 2 2522=3 := by decide
    have f : shortcutSlope 2 7568=1 := by decide
    rw [a,b,e,f];ring
  have after (j : ℕ) (hj : 2 ≤ j) : shortcutStep^[j] (3*c-1)=shortcutStep^[j] (9*c-1) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [add_comm,Function.iterate_add_apply,Function.iterate_add_apply,top]
  refine ⟨z,one,one.left,(after _ (by omega)).symm.trans one.right,?_⟩
  intro i hi
  by_cases large : 2 ≤ i
  · rw [← after i large]
    exact one.distinct i hi
  have a : c-1=2*(420+512*t) := by dsimp [c];omega
  have b : 9*c-1=2*(3784+4608*t) := by dsimp [c];omega
  change shortcutStep^[i] (c-1)  ≠  shortcutStep^[i] (9*c-1)
  interval_cases i
  · rw [a,b];simp;omega
  · rw [a,b];simp only [Function.iterate_one]
    have halve (v : ℕ) : shortcutStep (2*v)=v := by simp [shortcutStep]
    rw [halve,halve];omega
#print axioms gap_two

/-- When the grade is at least twice the clock budget, the entire path
can stay above the original parent even under worst-case halving. -/
theorem floor_room {B s v J : ℕ} (grade : 2*J ≤ s) (band : B<8*(2^s*v)) :
    2^J*B < 3^(s+2)*v-1 := by
  obtain ⟨r,hr⟩:=Nat.exists_eq_add_of_le grade
  have cmp : 2^J*2^s ≤ 3^s := by
    rw [hr,pow_add,pow_add]
    have a : 2^J*2^(2*J) ≤ 3^(2*J) := by
      calc
        _ = 8^J := by rw [pow_mul,← mul_pow];rfl
        _ ≤ 9^J := Nat.pow_le_pow_left (by decide) J
        _ = 3^(2*J) := by rw [pow_mul];rfl
    have b := Nat.pow_le_pow_left (by decide : (2:ℕ)≤3) r
    rw [← Nat.mul_assoc];exact Nat.mul_le_mul a b
  have phys := Nat.mul_le_mul_right v cmp
  have large := Nat.mul_lt_mul_of_pos_left band (Nat.two_pow_pos J)
  have eq : 2^J*(8*(2^s*v))=8*((2^J*2^s)*v) := by ring
  rw [eq] at large
  have endp : 3^(s+2)*v=9*(3^s*v) := by rw [pow_add];ring
  rw [endp]
  omega
#print axioms floor_room

#print axioms placements
#print axioms odd_coordinates
#print axioms named_facts
end CollatzConjecture.TowerReturnWords
