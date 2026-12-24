import Collatz.Community.Ledger.OneFamilySparse15063Direct
namespace CollatzConjecture.OneFamilySparseTritInverse

def Related (x y : ℕ) : Prop :=
  ∀ P : ℕ → Prop, (∀ k,P k ↔ P (shortcutStep k)) → (P x ↔ P y)

private theorem doubleStep (a : ℕ) : shortcutStep (2*a)=a := by
  have even : Even (2*a) := ⟨a,by omega⟩
  simp [shortcutStep,even]

private theorem oddStep {x a : ℕ} (eq : 3*x+1=2*a) : shortcutStep x=a := by
  have odd : ¬Even x := by rintro ⟨r,hr⟩;omega
  simp [shortcutStep,odd]
  omega

private theorem liftStep {x y m : ℕ} (mem : m=2 ∨ m=4 ∨ m=8 ∨ m=16)
    (eq : 3*x+1=m*y) : Related x y := by
  intro P inv
  have even (a : ℕ) : P (2*a) ↔ P a := by simpa [doubleStep] using inv (2*a)
  have odd (a : ℕ) (h : 3*x+1=2*a) : P x ↔ P a := by simpa [oddStep h] using inv x
  rcases mem with rfl|rfl|rfl|rfl
  · exact odd y eq
  · exact (odd (2*y) (by omega)).trans (even y)
  · exact (odd (2*(2*y)) (by omega)).trans ((even (2*y)).trans (even y))
  · exact (odd (2*(2*(2*y))) (by omega)).trans ((even (2*(2*y))).trans ((even (2*y)).trans (even y)))

private theorem descentChoice (a : ℕ) (unit : a%3≠0) :
    ∃ m x : ℕ, (m=2 ∨ m=4 ∨ m=8 ∨ m=16) ∧ x%3≠0 ∧ 3*x+1=m*a := by
  have h : a%9=1 ∨ a%9=2 ∨ a%9=4 ∨ a%9=5 ∨ a%9=7 ∨ a%9=8 := by omega
  rcases h with h|h|h|h|h|h
  · exact ⟨4,(4*a-1)/3,by omega,by omega,by omega⟩
  · exact ⟨2,(2*a-1)/3,by omega,by omega,by omega⟩
  · exact ⟨4,(4*a-1)/3,by omega,by omega,by omega⟩
  · exact ⟨8,(8*a-1)/3,by omega,by omega,by omega⟩
  · exact ⟨16,(16*a-1)/3,by omega,by omega,by omega⟩
  · exact ⟨2,(2*a-1)/3,by omega,by omega,by omega⟩

/-- Consume the prescribed trits by actual even and odd predecessors. -/
theorem prepare (g a d : ℕ) (ha : a%3≠0) (hd : d%3≠0) :
    ∃ x c : ℕ, 0<x ∧ c%3≠0 ∧ ∀ t,
      Related (x+c*t) (a+3^g*d*t) ∧ x+c*t+1 ≤ 6^g*(a+3^g*d*t+1) := by
  induction g generalizing a d with
  | zero => exact ⟨a,d,by omega,hd,fun t => by simp [Related]⟩
  | succ g ih =>
    obtain ⟨m,y,hm,hy,hey⟩:=descentChoice a ha
    have hu : (m*d)%3≠0 := by rcases hm with rfl|rfl|rfl|rfl <;> omega
    obtain ⟨x,c,hx,hc,ok⟩:=ih y (m*d) hy hu
    refine ⟨x,c,hx,hc,?_⟩
    intro t
    obtain ⟨path,small⟩:=ok t
    have step : 3*(y+3^g*(m*d)*t)+1=m*(a+3^(g+1)*d*t) := by
      calc
        _ = (3*y+1)+m*(3^(g+1)*d*t) := by ring
        _ = _ := by rw [hey];ring
    have bound : y+3^g*(m*d)*t+1 ≤ 6*(a+3^(g+1)*d*t+1) := by
      rcases hm with rfl|rfl|rfl|rfl <;> omega
    constructor
    · exact fun P inv => (path P inv).trans (liftStep hm step P inv)
    · calc
        _ ≤ 6^g*(y+3^g*(m*d)*t+1) := small
        _ ≤ 6^g*(6*(a+3^(g+1)*d*t+1)) := Nat.mul_le_mul_left _ bound
        _ = _ := by ring

private theorem digit (a d : ℕ) (hd : d%3≠0) : ∃ r : ℕ,r<3 ∧ (a+d*r)%3=2 := by
  have ha : a%3=0 ∨ a%3=1 ∨ a%3=2 := by omega
  have hx : d%3=1 ∨ d%3=2 := by omega
  rcases ha with ha|ha|ha <;> rcases hx with hx|hx
  · refine ⟨2,by decide,?_⟩
    rw [Nat.add_mod,Nat.mul_mod,ha,hx]
  · refine ⟨1,by decide,?_⟩
    rw [Nat.add_mod,Nat.mul_mod,ha,hx]
  · refine ⟨1,by decide,?_⟩
    rw [Nat.add_mod,Nat.mul_mod,ha,hx]
  · refine ⟨2,by decide,?_⟩
    rw [Nat.add_mod,Nat.mul_mod,ha,hx]
  · refine ⟨0,by decide,?_⟩
    rw [Nat.add_mod,Nat.mul_mod,ha,hx]
  · refine ⟨0,by decide,?_⟩
    rw [Nat.add_mod,Nat.mul_mod,ha,hx]

/-- Freely chosen further trits support a positive path of prescribed odd length. -/
theorem pad (q a d : ℕ) (ha : 0<a) (hd : d%3≠0) :
    ∃ r x c : ℕ, r<3^q ∧ 0<x ∧ 0<c ∧ ∀ t,
      Related (x+c*t) (a+d*(r+3^q*t)) ∧
      3^q*(x+c*t+1)=2^q*(a+d*(r+3^q*t)+1) := by
  induction q generalizing a d with
  | zero => exact ⟨0,a,d,by decide,ha,by omega,fun t => by simp [Related]⟩
  | succ q ih =>
    obtain ⟨i,hi,hm⟩:=digit a d hd
    let y:=(2*(a+d*i)-1)/3
    have he : 3*y+1=2*(a+d*i) := by dsimp [y];omega
    obtain ⟨r,x,c,hr,hx,hc,ok⟩:=ih y (2*d) (by omega) (by omega)
    refine ⟨i+3*r,x,c,?_,hx,hc,?_⟩
    · rw [pow_succ];omega
    intro t
    have ind : i+3*(r+3^q*t)=i+3*r+3^(q+1)*t := by ring
    let z:=y+2*d*(r+3^q*t)
    let A:=a+d*(i+3*r+3^(q+1)*t)
    have step : 3*z+1=2*A := by
      dsimp [z,A];rw [←ind]
      calc
        _ = (3*y+1)+6*d*(r+3^q*t) := by ring
        _ = _ := by rw [he];ring
    obtain ⟨path,eq⟩:=ok t
    constructor
    · exact fun P inv => (path P inv).trans (liftStep (m:=2) (Or.inl rfl) step P inv)
    · change 3^(q+1)*(x+c*t+1)=2^(q+1)*(A+1)
      change 3^q*(x+c*t+1)=2^q*(z+1) at eq
      calc
        _ = 3*(3^q*(x+c*t+1)) := by ring
        _ = 2^q*(3*z+3) := by rw [eq];ring
        _ = 2^q*(2*A+2) := by rw [show 3*z+3=2*A+2 by omega]
        _ = _ := by ring

#print axioms prepare
#print axioms pad
end CollatzConjecture.OneFamilySparseTritInverse
