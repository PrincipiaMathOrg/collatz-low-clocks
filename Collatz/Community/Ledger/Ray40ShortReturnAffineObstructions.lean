import Collatz.Community.Ledger.Ray40IntervalGeometry

namespace CollatzConjecture.Ray40ShortReturnAffineObstructions
open Function

/-- Refining the current dyadic clock cylinder never changes the mod-9 phase of its lower arm. -/
theorem lower_unit_residue (j r z : ℕ) :
    (shortcutStep^[j] (1+243*(r+2^j*z)))%9=(shortcutStep^[j] (1+243*r))%9 := by
  rw [show 1+243*(r+2^j*z)=(1+243*r)+2^j*(243*z) by ring,shortcutIterate_add_pow]
  rw [show shortcutSlope j (1+243*r)*(243*z)=9*(shortcutSlope j (1+243*r)*(27*z)) by ring,
    Nat.add_mul_mod_self_left]

/-- The same unit restriction applies to each fixed cylinder of the upper arm. -/
theorem upper_unit_residue (j r z : ℕ) :
    (shortcutStep^[j] (2+729*(r+2^j*z)))%9=(shortcutStep^[j] (2+729*r))%9 := by
  rw [show 2+729*(r+2^j*z)=(2+729*r)+2^j*(729*z) by ring,shortcutIterate_add_pow]
  rw [show shortcutSlope j (2+729*r)*(729*z)=9*(shortcutSlope j (2+729*r)*(81*z)) by ring,
    Nat.add_mul_mod_self_left]

private theorem slope_unit (i a : ℕ) : Nat.Coprime (shortcutSlope i a) 2 := by
  induction i generalizing a with
  | zero => simp [shortcutSlope]
  | succ i ih =>
    rw [shortcutSlope]
    split_ifs
    · exact (by decide : Nat.Coprime 1 2).mul_left (ih _)
    · exact (by decide : Nat.Coprime 3 2).mul_left (ih _)

/-- Collisions of the two affine tails on a whole cylinder have equal ordinary clocks. -/
theorem whole_collision_clocks {i j m r : ℕ} (hi : i ≤ m) (hj : j ≤ m)
    (hit : ∀ z : ℕ, shortcutStep^[i] (1+243*(r+2^m*z))=shortcutStep^[j] (2+729*(r+2^m*z))) :
    i=j := by
  let a := 1+243*r
  let b := 2+729*r
  let p := 243*shortcutSlope i a
  let q := 729*shortcutSlope j b
  have pi : (2:ℕ)^m=2^i*2^(m-i) := by rw [←pow_add,Nat.add_sub_of_le hi]
  have pj : (2:ℕ)^m=2^j*2^(m-j) := by rw [←pow_add,Nat.add_sub_of_le hj]
  have lo (z : ℕ) : shortcutStep^[i] (1+243*(r+2^m*z))=shortcutStep^[i] a+(p*2^(m-i))*z := by
    rw [show 1+243*(r+2^m*z)=a+2^i*(243*2^(m-i)*z) by dsimp only [a]; rw [pi]; ring,
      shortcutIterate_add_pow]
    dsimp only [p]
    ring
  have up (z : ℕ) : shortcutStep^[j] (2+729*(r+2^m*z))=shortcutStep^[j] b+(q*2^(m-j))*z := by
    rw [show 2+729*(r+2^m*z)=b+2^j*(729*2^(m-j)*z) by dsimp only [b]; rw [pj]; ring,
      shortcutIterate_add_pow]
    dsimp only [q]
    ring
  have at_zero := hit 0
  rw [lo,up] at at_zero
  simp only [Nat.mul_zero,Nat.add_zero] at at_zero
  have at_one := hit 1
  rw [lo,up] at at_one
  simp only [Nat.mul_one,at_zero] at at_one
  have slope_eq : p*2^(m-i)=q*2^(m-j) := Nat.add_left_cancel at_one
  have cop_p : Nat.Coprime p 2 := (by decide : Nat.Coprime 243 2).mul_left (slope_unit i a)
  have cop_q : Nat.Coprime q 2 := (by decide : Nat.Coprime 729 2).mul_left (slope_unit j b)
  have above : (2:ℕ)^(m-i)∣2^(m-j) := by
    apply ((cop_q.pow_right (m-i)).symm).dvd_of_dvd_mul_left
    rw [←slope_eq]
    exact dvd_mul_left _ _
  have below : (2:ℕ)^(m-j)∣2^(m-i) := by
    apply ((cop_p.pow_right (m-j)).symm).dvd_of_dvd_mul_left
    rw [slope_eq]
    exact dvd_mul_left _ _
  have powers := le_antisymm ((Nat.pow_dvd_pow_iff_le_right (by decide : 1<(2:ℕ))).mp above)
    ((Nat.pow_dvd_pow_iff_le_right (by decide : 1<(2:ℕ))).mp below)
  omega

/-- A one-step even reverse helper can belong to the guarded row-224 family only on this forward row. -/
theorem reverse_even_row (b : ℕ) : (2*b)%288=244 ↔ b%144=122 := by omega

/-- The odd inverse is a unit helper only at residue two modulo 27 of its image. -/
theorem reverse_odd_unit (a b : ℕ) (contact : 3*a+1=2*b) : a%9=1 ↔ b%27=2 := by omega

private theorem step_nonzero_mod_three {x : ℕ} (hx : x%3≠0) : shortcutStep x%3≠0 := by
  simp only [shortcutStep,Nat.even_iff]
  split_ifs <;> omega

private theorem tail_nonzero_mod_three (j u : ℕ) : (shortcutStep^[j] (1+243*u))%3≠0 := by
  induction j with
  | zero => rw [iterate_zero_apply]; omega
  | succ j ih => rw [iterate_succ_apply']; exact step_nonzero_mod_three ih

/-- Every one-step row-224 reverse helper is an already visited forward node.
    An alternative odd predecessor of its image would be divisible by three. -/
theorem reverse_row_already_forward {u j d : ℕ} (row : d%288=244)
    (contact : shortcutStep d=shortcutStep^[j] (1+243*u)) :
    ∃ i, j=i+1 ∧ d=shortcutStep^[i] (1+243*u) := by
  have dEven : d%2=0 := by omega
  have half : shortcutStep d=d/2 := by simp only [shortcutStep,Nat.even_iff,ite_eq_left dEven]
  cases j with
  | zero => rw [half,iterate_zero_apply] at contact; omega
  | succ i =>
    let x := shortcutStep^[i] (1+243*u)
    have xUnit : x%3≠0 := tail_nonzero_mod_three i u
    rw [iterate_succ_apply'] at contact
    change shortcutStep d=shortcutStep x at contact
    refine ⟨i,rfl,?_⟩
    by_cases even : x%2=0
    · have fold : shortcutStep x=x/2 := by simp only [shortcutStep,Nat.even_iff,ite_eq_left even]
      rw [half,fold] at contact
      omega
    · have fold : shortcutStep x=(3*x+1)/2 := by simp only [shortcutStep,Nat.even_iff,ite_eq_right even]
      rw [half,fold] at contact
      omega

/-- Two reverse steps from row 224 also give an already visited forward node. -/
theorem two_reverse_rows_already_forward {u j d : ℕ} (row : d%288=244)
    (contact : shortcutStep^[2] d=shortcutStep^[j] (1+243*u)) :
    ∃ i, j=i+2 ∧ d=shortcutStep^[i] (1+243*u) := by
  have dEven : d%2=0 := by omega
  have halfEven : (d/2)%2=0 := by omega
  have half : shortcutStep d=d/2 := by simp only [shortcutStep,Nat.even_iff,ite_eq_left dEven]
  have atTwo : shortcutStep^[2] d=d/4 := by
    change shortcutStep (shortcutStep d)=d/4
    rw [half]
    simp only [shortcutStep,Nat.even_iff,ite_eq_left halfEven]
    omega
  rw [atTwo] at contact
  cases j with
  | zero => rw [iterate_zero_apply] at contact; omega
  | succ j =>
    let x := shortcutStep^[j] (1+243*u)
    rw [iterate_succ_apply'] at contact
    change d/4=shortcutStep x at contact
    have even : x%2=0 := by
      by_contra odd
      have fold : shortcutStep x=(3*x+1)/2 := by simp only [shortcutStep,Nat.even_iff,ite_eq_right odd]
      rw [fold] at contact
      omega
    have fold : shortcutStep x=x/2 := by simp only [shortcutStep,Nat.even_iff,ite_eq_left even]
    rw [fold] at contact
    have prev : shortcutStep d=x := by rw [half]; omega
    obtain ⟨i,ij,eq⟩ := reverse_row_already_forward row prev
    exact ⟨i,by omega,eq⟩

#print axioms lower_unit_residue
#print axioms upper_unit_residue
#print axioms whole_collision_clocks
#print axioms reverse_even_row
#print axioms reverse_odd_unit
#print axioms reverse_row_already_forward
#print axioms two_reverse_rows_already_forward
end CollatzConjecture.Ray40ShortReturnAffineObstructions

namespace CollatzConjecture.Ray40ShortReturnReverseCore
open Function

def parameter (z : ℕ) : ℕ := 3319+9216*z
def donor (z : ℕ) : ℕ := 680500+1889568*z

/-- A three-step predecessor, with an independently checked right-hand contact. -/
theorem contacts (z : ℕ) :
    shortcutStep^[8] (1+243*parameter z)=shortcutStep^[3] (donor z) ∧
    shortcutStep^[9] (2+729*parameter z)=shortcutStep^[4] (9*donor z-1) := by
  unfold parameter donor
  constructor
  · rw [show 1+243*(3319+9216*z)=806518+2^8*(8748*z) by ring,
      show 680500+1889568*z=680500+2^3*(236196*z) by ring,
      shortcutIterate_add_pow,shortcutIterate_add_pow]
    rw [show shortcutStep^[8] 806518=255188 by decide +kernel,
      show shortcutStep^[3] 680500=255188 by decide +kernel,
      show shortcutSlope 8 806518=81 by decide +kernel,
      show shortcutSlope 3 680500=3 by decide +kernel]
    ring
  · rw [show 2+729*(3319+9216*z)=2419553+2^9*(13122*z) by ring,
      show 9*(680500+1889568*z)-1=6124499+2^4*(1062882*z) by omega,
      shortcutIterate_add_pow,shortcutIterate_add_pow]
    rw [show shortcutStep^[9] 2419553=3445031 by decide +kernel,
      show shortcutStep^[4] 6124499=3445031 by decide +kernel,
      show shortcutSlope 9 2419553=729 by decide +kernel,
      show shortcutSlope 4 6124499=9 by decide +kernel]
    ring

theorem row_and_guard (z : ℕ) : donor z%288=244 ∧
    ((¬256 ∣ 56+72*(donor z/288)) ↔ z%32≠23) := by
  unfold donor
  have index : (680500+1889568*z)/288=2362+6561*z := by omega
  refine ⟨by omega,?_⟩
  rw [index]
  constructor
  · intro guard off
    apply guard
    refine ⟨43106+59049*(z/32),?_⟩
    omega
  · intro keep ⟨k,h⟩
    exact keep (by omega)

theorem size (z : ℕ) : 0<donor z ∧ donor z≤2+2048*parameter z := by
  unfold donor parameter
  omega

/-- This chart stops H and is disjoint from both previously specified Candidate-X inputs. -/
theorem phase (z : ℕ) : (243*parameter z)%2048≠1 ∧ parameter z%32=23 := by
  unfold parameter
  omega

#print axioms contacts
#print axioms row_and_guard
#print axioms size
#print axioms phase
end CollatzConjecture.Ray40ShortReturnReverseCore
