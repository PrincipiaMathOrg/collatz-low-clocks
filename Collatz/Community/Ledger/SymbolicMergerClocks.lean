import Collatz.Community.Ledger.SymbolicAffineMerger

namespace CollatzConjecture.SymbolicMergerClocks
open Function
open SymbolicAffineMerger (step)
open private step_even step_odd odd_pow bezout from Collatz.Community.Ledger.SymbolicAffineMerger
set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

/-- Exact rather than existential common clock, for the quantitative
valuation strategy in n-8ca2c9556c. -/
def At (q : ℕ) (e : ℤ) (H : ℕ) : Prop :=
  ∃ r : ℤ, ∀ z : ℤ,
    step^[H] (r+2^H*z)=step^[H] (3^q*(r+2^H*z)+e)

private theorem prepend (q q' : ℕ) (e e' p a b : ℤ) (H : ℕ)
    (ha : a=1 ∨ a=3)
    (hs : ∀ z : ℤ, step (2*z+p)=a*z+b ∧
      step (3^q*(2*z+p)+e)=3^q'*(a*z+b)+e') :
    At q' e' H → At q e (H+1) := by
  rintro ⟨r,hit⟩
  obtain ⟨u,v,huv⟩ : ∃ u v : ℤ, a*u+2^H*v=1 := by
    rcases ha with h|h
    · exact ⟨1,0,by simp [h]⟩
    · rw [h];exact bezout H
  let z₀ := (r-b)*u
  refine ⟨2*z₀+p,?_⟩
  intro z
  have hx : 2*z₀+p+2^(H+1)*z=2*(z₀+2^H*z)+p := by rw [pow_succ];ring
  have hy : a*(z₀+2^H*z)+b=r+2^H*(a*z-(r-b)*v) := by
    calc
      _ = (r-b)*(a*u+2^H*v)+b+2^H*(a*z-(r-b)*v) := by dsimp [z₀];ring
      _ = _ := by rw [huv];ring
  rw [hx,iterate_succ_apply,iterate_succ_apply,(hs _).1,(hs _).2,hy]
  exact hit _

theorem zero : At 0 0 0 := ⟨0,by simp⟩

theorem double (q H : ℕ) (e : ℤ) : At q e H → At q (2*e) (H+1) := by
  apply prepend q q (2*e) e 0 1 0 H (Or.inl rfl)
  intro z
  constructor
  · simpa using step_even z
  · rw [show 3^q*(2*z+0)+2*e=2*(3^q*z+e) by ring,step_even]
    ring

theorem many_even (q H k : ℕ) (e : ℤ) :
    At q e H → At q (2^k*e) (H+k) := by
  intro h
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ,show (2:ℤ)^k*2*e=2*(2^k*e) by ring,Nat.add_succ]
    exact double q (H+k) _ ih

theorem lower_q (q H : ℕ) (e : ℤ) :
    At q e H → At (q+1) (3^q+2*e) (H+1) := by
  apply prepend (q+1) q (3^q+2*e) e 1 3 2 H (Or.inr rfl)
  intro z
  constructor
  · exact step_odd z
  · rw [pow_succ,show 3^q*3*(2*z+1)+(3^q+2*e)=2*(3^q*(3*z+2)+e) by ring,step_even]

theorem offset_odd (H : ℕ) (e : ℤ) :
    At 1 (3*e+2) H → At 0 (2*e+1) (H+1) := by
  apply prepend 0 1 (2*e+1) (3*e+2) 0 1 0 H (Or.inl rfl)
  intro z
  constructor
  · simpa using step_even z
  · rw [show (3:ℤ)^0*(2*z+0)+(2*e+1)=2*(z+e)+1 by ring,step_odd]
    norm_num <;> ring

/-- The nonzero-offset simultaneous-odd reset, essential for the
linear bound. The old zero-only reset is a special case. -/
theorem both_odd (q H : ℕ) (e c : ℤ) (hc : 2*c=1-3^q) :
    At q (3*e+c) H → At q (2*e) (H+1) := by
  apply prepend q q (2*e) (3*e+c) 1 3 2 H (Or.inr rfl)
  intro z
  constructor
  · exact step_odd z
  · let w : ℤ := (3^q-1)/2
    have hodd := odd_pow q
    have hw : 2*w=3^q-1 := by dsimp [w];omega
    rw [show 3^q*(2*z+1)+2*e=2*(3^q*z+w+e)+1 by linear_combination -hw,
      step_odd]
    have hh : 3*w+2=2*3^q+c := by omega
    calc
      _ = 3^q*(3*z)+3*e+(3*w+2) := by ring
      _ = _ := by rw [hh];ring

theorem reverse (H : ℕ) (e : ℤ) : At 0 e H → At 0 (-e) H := by
  rintro ⟨r,hit⟩
  refine ⟨r+e,?_⟩
  intro z
  have h := (hit z).symm
  simp only [pow_zero,one_mul] at h ⊢
  convert h using 2 <;> ring

/-- Exact dyadic factorization for a positive integer. -/
private theorem factor_two (n : ℕ) (hn : 0<n) :
    ∃ k u : ℕ, u%2=1 ∧ n=2^k*u := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n%2=0
    · obtain ⟨k,u,hu,hf⟩ := ih (n/2) (by omega) (by omega)
      refine ⟨k+1,u,hu,?_⟩
      calc
        n = 2*(n/2) := by omega
        _ = 2*(2^k*u) := by rw [hf]
        _ = 2^(k+1)*u := by rw [pow_succ];ring
    · exact ⟨0,n,by omega,by simp⟩

/-- The nonterminal odd cleanup block pays for the complete block
in the fifth-power potential. P is the block's exact power of 2. -/
private theorem odd_product (P w n : ℕ) (hp : 4≤P)
    (h : P*w≤3*n) : P*w^5≤n^5 := by
  have hpow : (P*w)^5≤(3*n)^5 := Nat.pow_le_pow_left h 5
  rw [mul_pow,mul_pow] at hpow
  have h243 : 3^5≤P^4 := by
    have h4 : (4:ℕ)^4≤P^4 := Nat.pow_le_pow_left hp 4
    omega
  have h1 : 3^5*n^5≤P^4*n^5 := Nat.mul_le_mul_right _ h243
  have h2 : P^4*(P*w^5)≤P^4*n^5 := by
    calc
      _ = P^5*w^5 := by ring
      _ ≤ 3^5*n^5 := hpow
      _ ≤ _ := h1
  by_contra hh
  have hl := Nat.mul_lt_mul_of_pos_left (show n^5<P*w^5 by omega)
    (show 0<P^4 by positivity)
  omega

/-- Unit slope: for every positive integer offset, construct a
whole dyadic cylinder of merger at H with 2^H ≤ 8*n^5.
This stronger multiplicative statement is what telescopes. -/
theorem cleanup_nat (n : ℕ) (hn : 0<n) :
    ∃ H : ℕ, At 0 (n:ℤ) H ∧ 2^H≤8*n^5 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases he : n%2=0
    · let w := n/2
      have hw : n=2*w := by dsimp [w];omega
      have hwpos : 0<w := by omega
      obtain ⟨H,hH,hcost⟩ := ih w (by omega) hwpos
      refine ⟨H+1,?_,?_⟩
      · have e : (n:ℤ)=2*(w:ℤ) := by exact_mod_cast hw
        rw [e]
        exact double 0 H _ hH
      · rw [pow_succ]
        calc
          2^H*2 ≤ (8*w^5)*2 := Nat.mul_le_mul_right _ hcost
          _ ≤ 8*n^5 := by rw [hw,mul_pow];norm_num <;> omega
    · let e := n/2
      have hn' : n=2*e+1 := by dsimp [e];omega
      obtain ⟨k,u,hu,hf⟩ := factor_two (3*e+2) (by omega)
      let w := u/2
      have uw : u=2*w+1 := by dsimp [w];omega
      let P : ℕ := 2^(k+2)
      have hP : P=4*2^k := by dsimp [P];rw [pow_add];ring
      have hP4 : 4≤P := by
        rw [hP]
        have hh : 0<(2:ℕ)^k := by positivity
        have h : 1≤(2:ℕ)^k := by omega
        omega
      have hbalance : P*w+2*(2^k)=3*n+1 := by
        calc
          P*w+2*(2^k) = 2*(2^k*u) := by rw [hP,uw];ring
          _ = 2*(3*e+2) := by rw [←hf]
          _ = 3*n+1 := by rw [hn'];ring
      have hpos : 0<(2:ℕ)^k := by positivity
      have hsmall : P*w≤3*n := by omega
      have hlt : w<n := by
        by_contra h
        have hm := Nat.mul_le_mul hP4 (show n≤w by omega)
        omega
      have prep (H : ℕ) (h : At 0 (w:ℤ) H) : At 0 (n:ℤ) (H+k+2) := by
        have h1 := lower_q 0 H (w:ℤ) h
        have e1 : (3:ℤ)^0+2*(w:ℤ)=(u:ℤ) := by norm_num;omega
        rw [e1] at h1
        have h2 := many_even 1 (H+1) k (u:ℤ) h1
        have e2 : (2:ℤ)^k*(u:ℤ)=3*(e:ℤ)+2 := by exact_mod_cast hf.symm
        rw [e2] at h2
        have h3 := offset_odd (H+1+k) (e:ℤ) h2
        have e3 : 2*(e:ℤ)+1=(n:ℤ) := by omega
        rw [e3] at h3
        convert h3 using 1 <;> omega
      by_cases hw : w=0
      · refine ⟨0+k+2,prep 0 (by simpa [hw] using zero),?_⟩
        have h1 : P≤8*n := by rw [hw] at hbalance;omega
        have h2 : n≤n^5 := by
          have hp0 : 0<n^4 := by positivity
          have hp : 1≤n^4 := by omega
          calc
            n = n*1 := by simp
            _ ≤ n*n^4 := Nat.mul_le_mul_left _ hp
            _ = n^5 := by ring
        simpa only [Nat.zero_add,P] using h1.trans (Nat.mul_le_mul_left 8 h2)
      · obtain ⟨H,hH,hcost⟩ := ih w hlt (by omega)
        refine ⟨H+k+2,prep H hH,?_⟩
        have hblock := odd_product P w n hP4 hsmall
        calc
          2^(H+k+2) = 2^H*P := by rw [show H+k+2=H+(k+2) by omega,pow_add]
          _ ≤ (8*w^5)*P := Nat.mul_le_mul_right _ hcost
          _ = 8*(P*w^5) := by ring
          _ ≤ 8*n^5 := Nat.mul_le_mul_left _ hblock

/-- The absolute-value bound as a signed interval, including
negative successor integers without any implicit truncation. -/
theorem abs_interval (e : ℤ) (S : ℕ) :
    e.natAbs<S ↔ -(S:ℤ)<e ∧ e<(S:ℤ) := by
  cases e with
  | ofNat n =>
    change n<S ↔ -(S:ℤ)<(n:ℤ) ∧ (n:ℤ)<(S:ℤ)
    omega
  | negSucc n =>
    change n+1<S ↔ -(S:ℤ)<Int.negSucc n ∧ Int.negSucc n<(S:ℤ)
    have h : Int.negSucc n=-((n+1:ℕ):ℤ) := by rfl
    rw [h]
    omega

/-- Signed cleanup inherits the positive bound, with zero taking
no ticks. The clock discount is purely constructive and uniform
on an entire dyadic cylinder. -/
theorem cleanup_signed (e : ℤ) :
    ∃ H : ℕ, At 0 e H ∧ (e=0 → H=0) ∧
      (e≠0 → 2^H≤8*e.natAbs^5) := by
  cases e with
  | ofNat n =>
    by_cases hz : n=0
    · subst n
      exact ⟨0,zero,by simp,by simp⟩
    · obtain ⟨H,hH,hcost⟩ := cleanup_nat n (by omega)
      refine ⟨H,hH,?_,fun _ => hcost⟩
      intro he
      have he' : (n:ℤ)=0 := he
      have hn0 : n=0 := by exact_mod_cast he'
      exact (hz hn0).elim
  | negSucc n =>
    obtain ⟨H,hH,hcost⟩ := cleanup_nat (n+1) (by omega)
    have h : Int.negSucc n=-((n+1:ℕ):ℤ) := by rfl
    refine ⟨H,?_,by omega,fun _ => hcost⟩
    rw [h]
    exact reverse H _ hH

/-- The logarithmic clock bound for the zero relative slope. -/
theorem cleanup_bits (e : ℤ) (K : ℕ) (h : e.natAbs<2^K) :
    ∃ H : ℕ, At 0 e H ∧ H≤5*K+2 := by
  obtain ⟨H,hH,hzero,hcost⟩ := cleanup_signed e
  refine ⟨H,hH,?_⟩
  by_cases hz : e=0
  · rw [hzero hz]
    omega
  · have hp : e.natAbs^5<((2:ℕ)^K)^5 := by
      exact Nat.pow_lt_pow_left h (by decide)
    have hlt : (2:ℕ)^H<2^(5*K+3) := by
      calc
        _ ≤ 8*e.natAbs^5 := hcost hz
        _ < 8*((2:ℕ)^K)^5 := Nat.mul_lt_mul_of_pos_left hp (by decide)
        _ = _ := by
          rw [show 5*K+3=K*5+3 by omega,pow_add,pow_mul]
          norm_num <;> ring
    by_contra hh
    have hle := Nat.pow_le_pow_right (by decide : 1≤(2:ℕ)) (show 5*K+3≤H by omega)
    omega

#print axioms cleanup_nat
#print axioms cleanup_signed
#print axioms cleanup_bits
end CollatzConjecture.SymbolicMergerClocks
