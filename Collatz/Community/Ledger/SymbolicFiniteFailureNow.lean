import Collatz.Community.Ledger.SymbolicAffineFairBits
import Collatz.Community.Ledger.PreparedQuotientPhase

namespace CollatzConjecture.SymbolicFiniteFailureNow
open Function SymbolicAffineFairBits
open SymbolicAffineMerger (step)
set_option maxHeartbeats 6000000
set_option maxRecDepth 5000

theorem absorbed_meeting (s : State) (x : ℤ) (w : List Bool)
    (hf : follows s x w) (h : trace s w=(0,0)) :
    step^[w.length] x=step^[w.length] (other s x) := by
  have hp := terminal_pair s x w hf
  rw [h] at hp
  simp only [other,pow_zero,one_mul,add_zero] at hp
  rcases hp with ⟨h1,h2⟩|⟨h1,h2⟩ <;> exact h1.trans h2.symm

private theorem meeting_eq (s : State) (x : ℤ) (w : List Bool)
    (hf : follows s x w)
    (hm : step^[w.length] x=step^[w.length] (other s x)) :
    other (trace s w) (terminal s x w)=terminal s x w := by
  rcases terminal_pair s x w hf with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact h2.symm.trans (hm.symm.trans h1)
  · exact h1.symm.trans (hm.trans h2)

-- An arbitrary pair of distinct inputs in one word, not only consecutive lifts.
theorem two_meetings (s : State) (x y : ℤ) (w : List Bool)
    (hx : follows s x w) (hy : follows s y w) (hne : x≠y)
    (h0 : step^[w.length] x=step^[w.length] (other s x))
    (h1 : step^[w.length] y=step^[w.length] (other s y)) :
    trace s w=(0,0) := by
  obtain ⟨r,hr⟩ := word_cylinder s w
  obtain ⟨u,hu⟩ := (hr x).1 hx
  obtain ⟨v,hv⟩ := (hr y).1 hy
  have hxy : y=x+2^w.length*(v-u) := by rw [hu,hv];ring
  have hvu : v-u≠0 := by
    intro he
    apply hne
    rw [hxy,he]
    simp
  obtain ⟨A,hA,hall⟩ := terminal_shift s x w hx
  have hs := hall (v-u)
  rw [←hxy] at hs
  have eq0 := meeting_eq s x w hx h0
  have eq1 := meeting_eq s y w hy h1
  rw [hs.2] at eq1
  generalize ht : trace s w = r' at eq0 eq1 ⊢
  rcases r' with ⟨q,e⟩
  simp only [other] at eq0 eq1
  have hprod : (((3:ℤ)^q-1)*A)*(v-u)=0 := by linear_combination eq1-eq0
  have hp : (3:ℤ)^q=1 := by
    rcases mul_eq_zero.mp hprod with h|h
    · rcases mul_eq_zero.mp h with h'|h'
      · omega
      · omega
    · exact False.elim (hvu h)
  have hq : q=0 := by
    cases q with
    | zero => rfl
    | succ q =>
      rw [pow_succ] at hp
      have hpos : 0<(3:ℤ)^q := by positivity
      omega
  subst q
  simp only [pow_zero,one_mul] at eq0
  have he : e=0 := by omega
  subst e
  rfl

def Delta (f : ℕ → ℤ) : Prop :=
  ∀ i v : ℕ, ∃ u : ℤ, u%2=1 ∧ f (v+2^i)=f v+2^i*u

theorem delta_stride (f : ℕ → ℤ) (delta : Delta f) (H v n : ℕ) :
    ∃ u : ℤ, u%2=(n:ℤ)%2 ∧ f (v+2^H*n)=f v+2^H*u := by
  induction n with
  | zero => exact ⟨0,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨u,hu,hfu⟩ := ih
    obtain ⟨z,hz,hfz⟩ := delta H (v+2^H*n)
    refine ⟨u+z,?_,?_⟩
    · push_cast
      omega
    · rw [Nat.mul_succ,←Nat.add_assoc,hfz,hfu]
      ring

private theorem delta_small (f : ℕ → ℤ) (delta : Delta f) (H : ℕ) (a b : ℕ)
    (ha : a<2^H) (hb : b<2^H) (h : ∃ z : ℤ, f a=f b+2^H*z) : a=b := by
  induction H generalizing a b with
  | zero => simp at ha hb; omega
  | succ H ih =>
    let M : ℕ := 2^H
    have hM : 0<M := by dsimp [M];positivity
    have ha0 : a%M<M := Nat.mod_lt _ hM
    have hb0 : b%M<M := Nat.mod_lt _ hM
    have ha1 : a%M+M*(a/M)=a := Nat.mod_add_div a M
    have hb1 : b%M+M*(b/M)=b := Nat.mod_add_div b M
    obtain ⟨u,hu,hfu⟩ := delta_stride f delta H (a%M) (a/M)
    obtain ⟨v,hv,hfv⟩ := delta_stride f delta H (b%M) (b/M)
    change f (a%M+M*(a/M))=f (a%M)+2^H*u at hfu
    change f (b%M+M*(b/M))=f (b%M)+2^H*v at hfv
    rw [ha1] at hfu
    rw [hb1] at hfv
    obtain ⟨z,hz⟩ := h
    rw [pow_succ] at hz
    have hab : a%M=b%M := ih _ _ ha0 hb0 ⟨v+2*z-u,by
      linear_combination hz-hfu+hfv⟩
    rw [hab] at hfu
    have he : (2:ℤ)^H*(u-v-2*z)=0 := by linear_combination hz-hfu+hfv
    have hh : u-v-2*z=0 := (mul_eq_zero.mp he).resolve_left (by positivity)
    have hp : ((a/M:ℕ):ℤ)%2=((b/M:ℕ):ℤ)%2 := by omega
    have ha2 : a/M<2 := (Nat.div_lt_iff_lt_mul hM).2 (by simpa [M,pow_succ,Nat.mul_comm] using ha)
    have hb2 : b/M<2 := (Nat.div_lt_iff_lt_mul hM).2 (by simpa [M,pow_succ,Nat.mul_comm] using hb)
    have haI : ((a/M:ℕ):ℤ)<2 := by exact_mod_cast ha2
    have hbI : ((b/M:ℕ):ℤ)<2 := by exact_mod_cast hb2
    have hab2 : a/M=b/M := by
      rw [Int.emod_eq_of_lt (Int.ofNat_nonneg _) haI,Int.emod_eq_of_lt (Int.ofNat_nonneg _) hbI] at hp
      exact_mod_cast hp
    calc
      a = a%M+M*(a/M) := ha1.symm
      _ = b%M+M*(b/M) := by rw [hab,hab2]
      _ = b := hb1

theorem delta_residue_iff (f : ℕ → ℤ) (delta : Delta f) (H a b : ℕ) :
    (∃ z : ℤ, f a=f b+2^H*z) ↔ a%2^H=b%2^H := by
  let M : ℕ := 2^H
  have hM : 0<M := by dsimp [M];positivity
  have ha1 : a%M+M*(a/M)=a := Nat.mod_add_div a M
  have hb1 : b%M+M*(b/M)=b := Nat.mod_add_div b M
  obtain ⟨u,hu,hfu⟩ := delta_stride f delta H (a%M) (a/M)
  obtain ⟨v,hv,hfv⟩ := delta_stride f delta H (b%M) (b/M)
  change f (a%M+M*(a/M))=f (a%M)+2^H*u at hfu
  change f (b%M+M*(b/M))=f (b%M)+2^H*v at hfv
  rw [ha1] at hfu
  rw [hb1] at hfv
  change _ ↔ a%M=b%M
  constructor
  · rintro ⟨z,hz⟩
    exact delta_small f delta H _ _ (Nat.mod_lt _ hM) (Nat.mod_lt _ hM)
      ⟨v+z-u,by linear_combination hz-hfu+hfv⟩
  · intro hr
    refine ⟨u-v,?_⟩
    rw [hr] at hfu
    linear_combination hfu-hfv

theorem odd_stride (f : ℕ → ℤ) (delta : Delta f) (v N : ℕ) (hN : N%2=1) :
    Delta (fun i => f (v+N*i)) := by
  intro H i
  obtain ⟨u,hu,hfu⟩ := delta_stride f delta H (v+N*i) N
  have hN' : (N:ℤ)%2=1 := by exact_mod_cast hN
  refine ⟨u,hu.trans hN',?_⟩
  change f (v+N*(i+2^H))=f (v+N*i)+2^H*u
  rw [show v+N*(i+2^H)=v+N*i+2^H*N by ring]
  exact hfu

#print axioms two_meetings
#print axioms delta_residue_iff
#print axioms odd_stride
end CollatzConjecture.SymbolicFiniteFailureNow
