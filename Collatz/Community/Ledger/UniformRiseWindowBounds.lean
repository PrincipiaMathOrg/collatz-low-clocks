import Collatz.Community.Ledger.AlgebraicRiseWindowBounds

/-! Exact all-length affine criterion and sharper uniform prefix families.
Full height-only rise bounds and170 remain OPEN; no whole new input claim.
C4, original Run/affine/physical/clock/finite-convergence authors and Mathlib
retain all credits. GPT-6.1-Sol harness label. -/

-- Combined unchanged own body: UniformRiseHeadroomCore
/-!
Budget-sensitive all-length terminal transport, preserving the final source
EXACTLY instead of replacing2^b*u−1 by2^(b−1)*u. General sufficient families,
not an unconditional uniform height-only bound or new entire table input.
Credits: C4 weighted/cofactor/order; original source277, Run/physical/clock
authors; AlgebraicRiseWindowBounds and Mathlib. GPT-6.1-Sol harness label.
-/
namespace CollatzConjecture.UniformRiseHeadroomCore
open Finset ThreeRiseArithmetic AlgebraicWindowClock AlgebraicWindowCofactor
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

/-- A sharper terminal step for ANY strict positive affine transport.
d is the rise budget left before the final rise. No Run-specific or
numerically evaluated property is assumed by this elementary lemma. -/
theorem terminal_budget {A E b x X F u N K d : ℕ}
    (ht : 2^(A+E)*x<F*X) (hs : X≤2^N) (hy : x+1=2^b*u)
    (hm : A+d≤N+K)
    (hw : 2^d*F+2^(E+K)≤2^(E+K+d+1)*u) : A+b≤N+K := by
  have hc : 2^(A+E+d)*x<(2^d*F)*2^N := by
    calc
      _=2^d*(2^(A+E)*x) := by rw [pow_add];ring
      _<2^d*(F*X) := Nat.mul_lt_mul_of_pos_left ht (Nat.two_pow_pos d)
      _≤2^d*(F*2^N) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left F hs)
      _=_ := by ring
  have hp : 2^(A+E+d)≤2^(N+E+K) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hsum : 2^(A+E+d)*(x+1)<(2^d*F+2^(E+K))*2^N := by
    calc
      _=2^(A+E+d)*x+2^(A+E+d) := by ring
      _<(2^d*F)*2^N+2^(A+E+d) := Nat.add_lt_add_right hc _
      _≤(2^d*F)*2^N+2^(N+E+K) := Nat.add_le_add_left hp _
      _=_ := by rw [show N+E+K=(E+K)+N by omega,pow_add];ring
  have hpow : 2^(A+b+E+d)*u<2^(N+K+E+d+1)*u := by
    calc
      _=2^(A+E+d)*(2^b*u) := by rw [←Nat.mul_assoc,←pow_add];congr 2;omega
      _=2^(A+E+d)*(x+1) := by rw [hy]
      _<(2^d*F+2^(E+K))*2^N := hsum
      _≤(2^(E+K+d+1)*u)*2^N := Nat.mul_le_mul_right _ hw
      _=_ := by rw [Nat.mul_right_comm,←pow_add];congr 2;omega
  by_contra! hb
  have h:=Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 1≤(2:ℕ))
    (by omega : N+K+E+d+1≤A+b+E+d))
  omega

/-- Every compatible window of ANY length admits the sharper cofactor test.
The remaining cofactor comparison is explicit; it is not asserted universal. -/
theorem window_of_headroom {N K n d : ℕ} (a e x : ℕ → ℕ) (u : ℕ)
    (hr : ∀ i<n+1,Run (a i) (e i) (x i) (x (i+1)))
    (hy : x n+1=2^(a n)*u) (hs : x 0+1≤2^N)
    (hm : rises a n+d≤N+K)
    (hw : 2^d*(2^(2*(n-1))*3^(rises a n-(n-1)))+2^(rises e n+K)≤
      2^(rises e n+K+d+1)*u) : rises a (n+1)≤N+K := by
  by_cases hz : n=0
  · subst n
    have h:=run_source_bound (hr 0 (by omega)) hs
    simpa [rises] using h.trans (Nat.le_add_right N K)
  have h:=terminal_budget (prefix_exact a e x n (by omega)
    (fun i hi=>hr i (by omega : i<n+1))) hs hy hm hw
  simpa only [rises,Finset.sum_range_succ] using h

/-- The old dominance test implies the new one whenever a prefix still
fits the target rise budget; so no old covered first-crossing branch is lost. -/
theorem old_credit_implies_new {d F E K u : ℕ} (hu : 0<u)
    (hw : F≤2^(E+K)*u) : 2^d*F+2^(E+K)≤2^(E+K+d+1)*u := by
  have hp : 1≤2^d*u := Nat.mul_pos (Nat.two_pow_pos d) hu
  have hl : 2^(E+K)≤2^d*(2^(E+K)*u) := by
    have h:=Nat.mul_le_mul_left (2^(E+K)) hp
    simpa only [Nat.mul_one,Nat.one_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h
  calc
    _≤2^d*(2^(E+K)*u)+2^d*(2^(E+K)*u) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hw) hl
    _=2^(E+K+d+1)*u := by rw [show E+K+d+1=(E+K)+d+1 by omega,pow_add,pow_add];ring

/-- A uniformly sharper two-rise criterion, with no non-boundary source
assumption. The additive2^e guard is essential even for valid Run paths. -/
theorem two_rise_of_headroom {N K a e b f x y z u : ℕ}
    (r1 : Run a e x y) (r2 : Run b f y z)
    (hy : y+1=2^b*u) (hs : x+1≤2^N)
    (hw : 3^a+2^e≤2^(e+K+1)*u) : a+b≤N+K := by
  have ha:=run_source_bound r1 hs
  apply terminal_budget (shifted_run_exact r1) hs hy (d:=K) (by omega)
  have h:=Nat.mul_le_mul_left (2^K) hw
  simpa only [Nat.mul_add,←pow_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

#print axioms terminal_budget
#print axioms window_of_headroom
#print axioms old_credit_implies_new
#print axioms two_rise_of_headroom
end CollatzConjecture.UniformRiseHeadroomCore

-- Combined unchanged own body: UniformRiseHeadroomFamilies
/-!
All-length rational fall/small-prefix formulas with the recovered terminal
margin. Only fixed small constants are evaluated. This is a sufficient
family, not a whole numerical row or a uniform height-only bound.
Original Run/C4/source277/physical/clock/Mathlib credits retained.
-/
namespace CollatzConjecture.UniformRiseHeadroomFamilies
open Finset ThreeRiseArithmetic AlgebraicWindowClock AlgebraicWindowCofactor
open UniformRiseHeadroomCore
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

/-- Rational comparison of the exact symbolic prefix weight. -/
theorem weight_power {p q A m : ℕ} (hm : m≤A) (hp : p≤2*q)
    (hpq : (3:ℕ)^q≤2^p) :
    (2^(2*m)*3^(A-m))^q≤2^(p*A+(2*q-p)*m) := by
  have h3 : ((3:ℕ)^(A-m))^q≤2^(p*(A-m)) := by
    calc
      _=((3:ℕ)^q)^(A-m) := by simp only [←pow_mul,Nat.mul_comm]
      _≤((2:ℕ)^p)^(A-m) := Nat.pow_le_pow_left hpq _
      _=_ := by rw [←pow_mul]
  have h2 : ((2:ℕ)^(2*m))^q=2^(2*q*m) := by rw [←pow_mul];congr 1;ring
  calc
    _=((2:ℕ)^(2*m))^q*((3:ℕ)^(A-m))^q := mul_pow _ _ _
    _≤2^(2*q*m)*2^(p*(A-m)) := Nat.mul_le_mul (le_of_eq h2) h3
    _=2^(p*A+(2*q-p)*m) := by
      rw [←pow_add]
      congr 1
      have hA:=Nat.sub_add_cancel hm
      have hp':=Nat.sub_add_cancel hp
      nlinarith only [hA,hp']

/-- A fixed fifth-root comparison. No starts, heights or exponents are
enumerated;8^5*16<=15^5 is the only extra numerical certificate. -/
theorem fifth_root_credit {F T : ℕ} (hf : F^5≤2^(5*T+4)) :
    8*F≤15*2^T := by
  have hp : (8*F)^5≤(15*2^T)^5 := by
    calc
      _=(8:ℕ)^5*F^5 := mul_pow _ _ _
      _≤8^5*2^(5*T+4) := Nat.mul_le_mul_left _ hf
      _=(8^5*2^4)*(2^T)^5 := by rw [pow_add,←pow_mul,Nat.mul_comm T 5];ring
      _≤15^5*(2^T)^5 := Nat.mul_le_mul_right _ (by norm_num : (8:ℕ)^5*2^4≤15^5)
      _=_ := (mul_pow _ _ _).symm
  by_contra! hbad
  have h:=Nat.pow_lt_pow_left hbad (by decide : (5:ℕ)≠0)
  omega

/-- The recovered terminal margin gives FOUR extra fifth-bits of fall
credit, uniformly in the window length and every compatible cofactor. -/
theorem window_of_falls {N K n : ℕ} (a e x : ℕ → ℕ)
    (hr : ∀ i<n+1,Run (a i) (e i) (x i) (x (i+1)))
    (hs : x 0+1≤2^N) (hm : rises a n+3≤N+K)
    (hc : 8*rises a n+2*(n-1)≤5*(rises e n+K)+4) :
    rises a (n+1)≤N+K := by
  by_cases hz : n=0
  · subst n
    have h:=run_source_bound (hr 0 (by omega)) hs
    simpa [rises] using h.trans (Nat.le_add_right N K)
  have hA:=rises_ge_length (n:=n) (fun i hi=>hr i (by omega : i<n+1))
  let F:=2^(2*(n-1))*3^(rises a n-(n-1))
  have hF : F^5≤2^(5*(rises e n+K)+4) := by
    have h:=weight_power (by omega : n-1≤rises a n)
      (by decide : (8:ℕ)≤2*5) (by norm_num : (3:ℕ)^5≤2^8)
    exact h.trans (Nat.pow_le_pow_right (by decide) hc)
  have hroot:=fifth_root_credit hF
  obtain ⟨u,hu,_,hy,_⟩:=run_quotient (hr n (by omega))
  apply window_of_headroom a e x u hr hy hs hm
  change 2^3*F+2^(rises e n+K)≤2^(rises e n+K+3+1)*u
  have hmulu : (16:ℕ)*2^(rises e n+K)≤(16*2^(rises e n+K))*u := by
    simpa using Nat.mul_le_mul_left (16*2^(rises e n+K)) (show 1≤u by omega)
  calc
    _≤15*2^(rises e n+K)+2^(rises e n+K) := by norm_num;omega
    _=16*2^(rises e n+K) := by ring
    _≤(16*2^(rises e n+K))*u := hmulu
    _=_ := by rw [show rises e n+K+3+1=(rises e n+K)+4 by omega,pow_add];ring

/-- Closed small-prefix formula. Every fall/cofactor choice is certified
simultaneously, for every n>=1, without individual path checking. -/
theorem small_prefix {N K n : ℕ} (hn : 1≤n) (a e x : ℕ → ℕ)
    (hr : ∀ i<n+1,Run (a i) (e i) (x i) (x (i+1)))
    (hs : x 0+1≤2^N) (hm : rises a n+3≤N+K)
    (hA : 8*rises a n≤5*K+3*n+6) : rises a (n+1)≤N+K := by
  have he:=AlgebraicWindowFamilies.falls_ge_length (n:=n)
    (fun i hi=>hr i (by omega : i<n+1))
  apply window_of_falls a e x hr hs hm
  omega

/-- Instantiation by ONE formulaM=floor((5K+3n+6)/8). -/
theorem small_prefix_formula {N K n : ℕ} (hn : 1≤n) (a e x : ℕ → ℕ)
    (hr : ∀ i<n+1,Run (a i) (e i) (x i) (x (i+1)))
    (hs : x 0+1≤2^N)
    (hM : (5*K+3*n+6)/8+3≤N+K)
    (hA : rises a n≤(5*K+3*n+6)/8) : rises a (n+1)≤N+K := by
  apply small_prefix hn a e x hr hs (by omega)
  have h:=Nat.mod_add_div (5*K+3*n+6) 8
  omega

/-- The previous all-fall prefix bound was12. The entire first-three-rise
sum13 region of4/100/118 is now certified, with all cofactors unrestricted.
This is a partial-family statement, NOT a whole row or new census claim. -/
theorem four_100_prefix13 (a e x : ℕ → ℕ)
    (hr : ∀ i<4,Run (a i) (e i) (x i) (x (i+1)))
    (hs : x 0+1≤2^100) (hA : rises a 3≤13) : rises a 4≤118 := by
  exact small_prefix (K:=18) (by decide : 1≤(3:ℕ)) a e x hr hs (by omega) (by omega)

#print axioms weight_power
#print axioms fifth_root_credit
#print axioms window_of_falls
#print axioms small_prefix
#print axioms small_prefix_formula
#print axioms four_100_prefix13
end CollatzConjecture.UniformRiseHeadroomFamilies

-- Combined unchanged own body: UniformRiseHeadroomSharpPair
/-!
Exact two-rise reformulation on a minimal dyadic source band. This is an
equivalence, not an assertion that its arithmetic side always holds.
Credits: C4's exact arbitrary-cofactor relation and minimal-source reduction;
original Run/physical/height authors, prior transport and Mathlib.
-/
namespace CollatzConjecture.UniformRiseHeadroomSharpPair
open ThreeRiseArithmetic AlgebraicWindowCofactor UniformRiseHeadroomCore
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

/-- On a minimal dyadic source band, a true rise budget necessarily satisfies
the recovered-margin criterion. This corrects the previous merely sufficient
weighted test, which can reject valid paths. -/
theorem credit_of_score {N K a e b f x y z u : ℕ}
    (r1 : Run a e x y) (r2 : Run b f y z)
    (hy : y+1=2^b*u) (hs : x+1≤2^N) (hband : 2^N≤2*(x+1))
    (hb : a+b≤N+K) :
    2^(N+K-a)*3^a+2^(e+K)≤2^(e+K+(N+K-a)+1)*u := by
  obtain ⟨t,ht,_,hx,hpeak⟩:=run_quotient r1
  have ha:=run_source_bound r1 hs
  let d:=N+K-a
  let Q:=(2:ℕ)^(K+1)
  let W:=(2:ℕ)^(e+K)
  have had : a+d=N+K := by dsimp only [d];omega
  have hsrc : 2^a*2^d≤2^a*(Q*t) := by
    calc
      _=2^(N+K) := by rw [←pow_add,had]
      _=2^K*2^N := by rw [←pow_add];congr 1;omega
      _≤2^K*(2*(x+1)) := Nat.mul_le_mul_left _ hband
      _=2^a*(Q*t) := by dsimp only [Q];rw [hx,pow_add];norm_num;ring
  have hsmall : 2^d≤Q*t := by
    have hp:=Nat.two_pow_pos a
    nlinarith only [hsrc,hp]
  have hjoin : 3^a*t+2^e=2^(e+b)*u+1 := by
    have h:=congrArg (fun n:ℕ=>2^e*n) hy
    rw [pow_add]
    nlinarith only [hpeak,h]
  have hWQ : Q≤W := by
    dsimp only [Q,W]
    exact Nat.pow_le_pow_right (by decide) (by have:=r1.epos;omega)
  have hguard : W+Q≤Q*2^e := by
    have heq : Q*2^e=2*W := by
      dsimp only [Q,W]
      rw [←pow_add,show K+1+e=(e+K)+1 by omega,pow_add]
      norm_num
      ring
    omega
  have hmul : 2^d*3^a≤Q*(3^a*t) := by
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul_right (3^a) hsmall
  have hbound : 2^d*3^a+W≤Q*(2^(e+b)*u) := by
    have hj:=congrArg (fun n:ℕ=>Q*n) hjoin
    ring_nf at hj hmul hguard ⊢
    omega
  change 2^d*3^a+W≤2^(e+K+d+1)*u
  calc
    _≤Q*(2^(e+b)*u) := hbound
    _≤Q*(2^(e+d)*u) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by dsimp only [d];omega)))
    _=_ := by dsimp only [Q];rw [←Nat.mul_assoc,←pow_add];congr 2;omega

/-- The two-rise target is EXACTLY one recovered-margin inequality on the
minimal dyadic band. Its universal arithmetic proof is still open. -/
theorem score_iff_credit {N K a e b f x y z u : ℕ}
    (r1 : Run a e x y) (r2 : Run b f y z)
    (hy : y+1=2^b*u) (hs : x+1≤2^N) (hband : 2^N≤2*(x+1)) :
    a+b≤N+K ↔
      2^(N+K-a)*3^a+2^(e+K)≤2^(e+K+(N+K-a)+1)*u := by
  constructor
  · exact credit_of_score r1 r2 hy hs hband
  · intro hc
    have ha:=run_source_bound r1 hs
    exact terminal_budget (shifted_run_exact r1) hs hy (by omega) hc

/-- A genuine old-test failure now passes the sharper sufficient criterion. -/
theorem recovered_old_witness :
    Run 2 1 27 31 ∧ Run 5 1 31 121 ∧
    (2:ℕ)^(1+2)*1<3^2 ∧ 3^2+2^1≤2^(1+2+1)*1 := by
  have h:=AlgebraicWindowFamilies.weight_not_necessary
  exact ⟨h.1,h.2.1,by norm_num,by norm_num⟩

/-- Dropping the additive guard gives a FALSE theorem even on a real path:
the path3->1->1 violates the claimed N2/K0 bound but passes the raw factor2
test. The sharp test retains the guard and correctly rejects it. -/
theorem guard_is_essential :
    Run 2 3 3 1 ∧ Run 1 1 1 1 ∧ 3+1≤(2:ℕ)^2 ∧
    2+0<2+1 ∧ 3^2≤(2:ℕ)^(3+0+1)*1 ∧
    (2:ℕ)^(3+0+1)*1<3^2+2^3 := by
  refine ⟨?_,?_,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨by norm_num,by norm_num,⟨0,by norm_num⟩,⟨1,by norm_num,by norm_num⟩⟩
  · exact ⟨by norm_num,by norm_num,⟨0,by norm_num⟩,⟨1,by norm_num,by norm_num⟩⟩

#print axioms credit_of_score
#print axioms score_iff_credit
#print axioms recovered_old_witness
#print axioms guard_is_essential
end CollatzConjecture.UniformRiseHeadroomSharpPair

-- Combined unchanged own body: UniformRiseHeadroomInduction
/-!
Uniform proof interfaces: first-crossing induction for ANY rise length and
minimal-dyadic-band reduction for a monotone two-rise budget. Remaining
arithmetic credits are explicit unproved premises, never row axioms.
C4/minimal-source, Run/physical/clock and Mathlib credits retained.
-/
namespace CollatzConjecture.UniformRiseHeadroomInduction
open Finset ThreeRiseArithmetic AlgebraicWindowClock AlgebraicWindowCofactor
open UniformRiseHeadroomCore UniformRiseHeadroomSharpPair
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

/-- A first-crossing consumer valid at every window length. A numerical or
symbolic provider need only prove the sharpened arithmetic credit while
the preceding prefix still fits. No earlier row theorem is assumed. -/
theorem path_of_credits {N B r : ℕ} (hNB : N≤B) (a e x : ℕ → ℕ)
    (hr : ∀ i<r,Run (a i) (e i) (x i) (x (i+1)))
    (hs : x 0+1≤2^N)
    (hc : ∀ n<r,1≤n → rises a n≤B → ∀ u,
      x n+1=2^(a n)*u →
      2^(B-rises a n)*(2^(2*(n-1))*3^(rises a n-(n-1)))+2^(rises e n+(B-N))≤
        2^(rises e n+(B-N)+(B-rises a n)+1)*u) : rises a r≤B := by
  have hNK : N+(B-N)=B := Nat.add_sub_of_le hNB
  have aux : ∀ t,t≤r → rises a t≤B := by
    intro t
    induction t with
    | zero => simp [rises]
    | succ t ih =>
      intro htr
      by_cases hz : t=0
      · subst t
        have h:=run_source_bound (hr 0 (by omega)) hs
        simpa [rises] using h.trans hNB
      have hold:=ih (by omega)
      obtain ⟨u,_,_,hy,_⟩:=run_quotient (hr t (by omega))
      have hw:=hc t (by omega) (by omega) hold u hy
      have hm : rises a t+(B-rises a t)≤N+(B-N) := by omega
      have h:=window_of_headroom (K:=B-N) a e x u
        (fun i hi=>hr i (by omega : i<r)) hy hs hm hw
      simpa only [hNK] using h
  exact aux r le_rfl

/-- Every genuine violation has a first crossing that reverses the sharper
credit. This is the precise residual arithmetic region, not an exclusion of it. -/
theorem bad_first_crossing {N B r : ℕ} (hNB : N≤B) (a e x : ℕ → ℕ)
    (hr : ∀ i<r,Run (a i) (e i) (x i) (x (i+1)))
    (hs : x 0+1≤2^N) (hb : B<rises a r) :
    ∃ n,n<r ∧ 1≤n ∧ rises a n≤B ∧ ∃ u,x n+1=2^(a n)*u ∧
      2^(rises e n+(B-N)+(B-rises a n)+1)*u<
      2^(B-rises a n)*(2^(2*(n-1))*3^(rises a n-(n-1)))+2^(rises e n+(B-N)) := by
  by_contra! hn
  have hc : ∀ n<r,1≤n → rises a n≤B → ∀ u,
      x n+1=2^(a n)*u →
      2^(B-rises a n)*(2^(2*(n-1))*3^(rises a n-(n-1)))+2^(rises e n+(B-N))≤
        2^(rises e n+(B-N)+(B-rises a n)+1)*u := by
    intro n hnr hp hA u hy
    exact hn n hnr hp hA u hy
  have h:=path_of_credits hNB a e x hr hs hc
  omega

/-- Every positive source in a cutoff has a minimal dyadic-band cutoff
below it. Only elementary powers/leastness are used. -/
theorem exists_dyadic_band {X N : ℕ} (hX : 0<X) (hs : X≤2^N) :
    ∃ M,M≤N ∧ X≤2^M ∧ 2^M≤2*X := by
  have hex : ∃ M,M≤N ∧ X≤2^M := ⟨N,le_rfl,hs⟩
  let M:=Nat.find hex
  have hM : M≤N ∧ X≤2^M := Nat.find_spec hex
  refine ⟨M,hM.1,hM.2,?_⟩
  by_cases hz : M=0
  · simpa only [hz,pow_zero] using (show 1≤2*X by omega)
  have hlt : 2^(M-1)<X := by
    by_contra! hn
    exact Nat.find_min hex (by omega : M-1<M) ⟨by omega,hn⟩
  have hp:=GeneralRisePartition.two_pred (by omega : 1≤M)
  omega

/-- One arithmetic theorem on the minimal source band gives a UNIFORM
two-rise bound for a monotone budget, at every height. The arithmetic
provider is exactly the missing Diophantine estimate, not presumed proved. -/
theorem uniform_pair_of_band_credits (B : ℕ → ℕ) (hmono : Monotone B)
    (hB : ∀ N,N≤B N)
    (hc : ∀ (M a e b f x y z u : ℕ),Run a e x y → Run b f y z →
      y+1=2^b*u → x+1≤2^M → 2^M≤2*(x+1) →
      2^(B M-a)*3^a+2^(e+(B M-M))≤2^(e+(B M-M)+(B M-a)+1)*u)
    {N a e b f x y z : ℕ} (r1 : Run a e x y) (r2 : Run b f y z)
    (hs : x+1≤2^N) : a+b≤B N := by
  obtain ⟨M,hMN,hMs,hMb⟩:=exists_dyadic_band (by omega : 0<x+1) hs
  obtain ⟨u,_,_,hy,_⟩:=run_quotient r2
  have hw:=hc M a e b f x y z u r1 r2 hy hMs hMb
  have hK : M+(B M-M)=B M := Nat.add_sub_of_le (hB M)
  have ha:=run_source_bound r1 hMs
  have hscore : a+b≤B M := by
    have h:=terminal_budget (K:=B M-M) (d:=B M-a) (shifted_run_exact r1)
      hMs hy (by omega) (by simpa only [hK] using hw)
    simpa only [hK] using h
  exact hscore.trans (hmono hMN)

#print axioms path_of_credits
#print axioms bad_first_crossing
#print axioms exists_dyadic_band
#print axioms uniform_pair_of_band_credits
end CollatzConjecture.UniformRiseHeadroomInduction

-- Combined unchanged own body: UniformRiseHeadroomTable
/-! One arithmetic instantiation of the general small-prefix formula for all
122 frozen baseline entries. No trajectories/residues/Run words are checked.
63 cutoffs increase by1 RELATIVE TO the earlier8/5 formula, not a claim of
63 new whole rows or a new disjoint path census. C4/all original credits. -/
namespace CollatzConjecture.UniformRiseHeadroomTable
open Finset ThreeRiseArithmetic AlgebraicWindowClock
open UniformRiseHeadroomFamilies
set_option autoImplicit false
set_option maxHeartbeats 5000000

structure Entry where
  r : ℕ
  N : ℕ
  B : ℕ
  oldM : ℕ
  newM : ℕ
  deriving DecidableEq, Repr

def entries : List Entry := [
  ⟨2,384012,384028,10,11⟩,
  ⟨2,647476,647493,11,11⟩,
  ⟨2,1039710,1039730,13,13⟩,
  ⟨2,1787745,1787762,11,11⟩,
  ⟨2,2834057,2834142,53,54⟩,
  ⟨2,4491844,4491929,53,54⟩,
  ⟨2,7119356,7119442,54,54⟩,
  ⟨2,11283836,11283928,58,58⟩,
  ⟨2,17884335,17884421,54,54⟩,
  ⟨2,28370425,29079687,443289,443289⟩,
  ⟨2,45380950,46515475,709078,709079⟩,
  ⟨2,72590757,74405526,1134231,1134231⟩,
  ⟨2,116115198,119018080,1814301,1814302⟩,
  ⟨2,185774861,191039410,3290343,3290344⟩,
  ⟨2,298576123,312625532,8780881,8780881⟩,
  ⟨2,480399961,503691338,14557111,14557111⟩,
  ⟨2,775040504,821113661,28795723,28795724⟩,
  ⟨2,1255361203,1361056495,66059558,66059558⟩,
  ⟨2,2051528212,2267227934,134812326,134812327⟩,
  ⟨2,3377771532,4099995021,451389681,451389681⟩,
  ⟨2,5776114871,7665761795,1181029328,1181029328⟩,
  ⟨2,10260298059,14980315545,2950010929,2950010929⟩,
  ⟨3,5266,5289,15,15⟩,
  ⟨3,5582,5604,14,15⟩,
  ⟨3,6273,6296,15,15⟩,
  ⟨3,6650,6671,14,14⟩,
  ⟨3,7050,7075,16,17⟩,
  ⟨3,8399,8425,17,17⟩,
  ⟨3,8903,8929,17,17⟩,
  ⟨3,10005,10031,17,17⟩,
  ⟨3,10606,10632,17,17⟩,
  ⟨3,11243,11268,16,17⟩,
  ⟨3,13393,13417,16,16⟩,
  ⟨3,14197,14227,19,20⟩,
  ⟨3,15952,15980,18,19⟩,
  ⟨3,16910,16935,16,17⟩,
  ⟨3,17925,17956,20,20⟩,
  ⟨3,21351,21375,16,16⟩,
  ⟨3,22633,22660,17,18⟩,
  ⟨3,25431,25458,17,18⟩,
  ⟨3,26957,26983,17,17⟩,
  ⟨3,28575,28602,17,18⟩,
  ⟨3,34035,34064,19,19⟩,
  ⟨3,36078,36106,18,19⟩,
  ⟨3,56800,56828,18,19⟩,
  ⟨3,90000,90031,20,20⟩,
  ⟨3,142634,157048,9009,9010⟩,
  ⟨3,234498,258098,14751,14751⟩,
  ⟨3,385473,424171,24187,24187⟩,
  ⟨3,633594,697104,39694,39695⟩,
  ⟨3,1041371,1275940,146606,146607⟩,
  ⟨5,82,97,11,11⟩,
  ⟨3,931,947,11,11⟩,
  ⟨3,1244,1268,16,16⟩,
  ⟨3,1306,1326,13,14⟩,
  ⟨3,1371,1390,12,13⟩,
  ⟨3,1510,1532,14,15⟩,
  ⟨3,1585,1605,13,14⟩,
  ⟨3,2122,2141,12,13⟩,
  ⟨3,2228,2246,12,12⟩,
  ⟨3,2455,2473,12,12⟩,
  ⟨3,2577,2597,13,14⟩,
  ⟨3,2705,2728,15,15⟩,
  ⟨3,3300,3320,13,14⟩,
  ⟨3,3499,3519,13,14⟩,
  ⟨3,3932,3953,14,14⟩,
  ⟨3,4168,4190,14,15⟩,
  ⟨3,4419,4440,14,14⟩,
  ⟨4,100,118,12,13⟩,
  ⟨4,119,136,12,12⟩,
  ⟨4,120,138,12,13⟩,
  ⟨4,125,144,13,13⟩,
  ⟨4,130,147,12,12⟩,
  ⟨4,131,147,11,11⟩,
  ⟨4,170,189,13,13⟩,
  ⟨4,202,222,13,14⟩,
  ⟨4,205,226,14,15⟩,
  ⟨4,208,227,13,13⟩,
  ⟨4,211,229,12,13⟩,
  ⟨4,219,242,15,16⟩,
  ⟨4,268,290,15,15⟩,
  ⟨4,282,303,14,15⟩,
  ⟨4,297,319,15,15⟩,
  ⟨4,305,326,14,15⟩,
  ⟨4,341,363,15,15⟩,
  ⟨4,345,367,15,15⟩,
  ⟨4,363,385,15,15⟩,
  ⟨4,445,469,16,16⟩,
  ⟨4,472,495,15,16⟩,
  ⟨4,492,513,14,15⟩,
  ⟨4,528,551,15,16⟩,
  ⟨4,564,590,17,18⟩,
  ⟨4,598,622,16,16⟩,
  ⟨4,714,738,16,16⟩,
  ⟨4,757,785,18,19⟩,
  ⟨4,803,828,17,17⟩,
  ⟨4,852,879,18,18⟩,
  ⟨4,960,985,17,17⟩,
  ⟨4,1530,1925,248,248⟩,
  ⟨5,72,91,13,14⟩,
  ⟨5,73,91,13,13⟩,
  ⟨5,100,121,14,15⟩,
  ⟨4,2660,4960,1438,1439⟩,
  ⟨5,119,141,15,16⟩,
  ⟨5,120,143,16,16⟩,
  ⟨5,121,143,15,16⟩,
  ⟨5,125,146,14,15⟩,
  ⟨5,128,152,16,17⟩,
  ⟨5,131,153,15,16⟩,
  ⟨5,133,158,17,17⟩,
  ⟨5,193,217,16,17⟩,
  ⟨5,229,251,15,16⟩,
  ⟨6,72,95,16,17⟩,
  ⟨6,74,96,15,16⟩,
  ⟨6,79,104,17,18⟩,
  ⟨5,370,394,16,17⟩,
  ⟨6,80,105,17,18⟩,
  ⟨6,100,125,17,18⟩,
  ⟨7,80,106,18,19⟩,
  ⟨6,136,157,15,15⟩,
  ⟨7,100,156,37,38⟩,
  ⟨7,131,179,32,33⟩]

def valid (R : Entry) : Bool := decide (1≤R.r-1 ∧ R.N≤R.B ∧
  R.oldM=(5*(R.B-R.N)+3*(R.r-1)+2)/8 ∧
  R.newM=(5*(R.B-R.N)+3*(R.r-1)+6)/8 ∧ R.newM+3≤R.B)

theorem arithmetic_batch : entries.all valid=true := by decide

def improved : List Entry := entries.filter (fun R=>R.oldM<R.newM)

theorem inventory : entries.length=122 ∧ improved.length=63 ∧
    (entries.all (fun R=>decide (R.oldM≤R.newM ∧ R.newM≤R.oldM+1)))=true := by decide

/-- Every listed prefix region is certified for ALL compatible Run paths.
The preceding rise sum restriction is explicit, not a whole-input proof. -/
theorem all_prefix_families (R : Entry) (hR : R∈entries) (a e x : ℕ → ℕ)
    (hr : ∀ i<R.r,Run (a i) (e i) (x i) (x (i+1)))
    (hs : x 0+1≤2^R.N) (hA : rises a (R.r-1)≤R.newM) : rises a R.r≤R.B := by
  have hv:=List.all_eq_true.mp arithmetic_batch R hR
  have hdata : 1≤R.r-1 ∧ R.N≤R.B ∧
      R.oldM=(5*(R.B-R.N)+3*(R.r-1)+2)/8 ∧
      R.newM=(5*(R.B-R.N)+3*(R.r-1)+6)/8 ∧ R.newM+3≤R.B := by
    exact of_decide_eq_true hv
  obtain ⟨hn,hNB,_,hnew,hB⟩:=hdata
  have hlen : R.r-1+1=R.r := by omega
  have h:=small_prefix_formula (N:=R.N) (K:=R.B-R.N) hn a e x
    (fun i hi=>hr i (by omega)) hs (by omega) (by omega)
  simpa only [hlen,Nat.add_sub_of_le hNB] using h

#print axioms arithmetic_batch
#print axioms inventory
#print axioms all_prefix_families
end CollatzConjecture.UniformRiseHeadroomTable

-- Combined unchanged own body: UniformRiseHeadroomActual
/-!
Actual-cycle consumers with exact cofactor identities. The sharper clock
requires only structural nontriviality, not F71: existing canonical
VerifiedHeavyMinima.endpoint_not_reachesOne supplies the point exclusion.
Credit that exclusion to its original authors, not to this client module.
-/
namespace CollatzConjecture.UniformRiseHeadroomActual
open Finset HeavyCyclic HercherThreeRise ActualTrueTrough ThreeRiseArithmetic
open AlgebraicWindowClock UniformRiseHeadroomCore
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

/-- Existing structural no-reachesOne theorem supplies the minimum2,
without any finite convergence verification premise. -/
theorem endpoint_floor (w : List ℕ) [NeZero (heavy w).card] (ha : ∀ a∈w,0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    (hne : cycleRoot w≠1) (i : Fin (heavy w).card) : 2≤endpoint w i := by
  have hp : 0<endpoint w i := (Nat.two_pow_pos _).trans_le
    (AlgebraicWindowBudget.last_source_lower (actual_run w ha hd hi i))
  have hn:=endpoint_not_reachesOne w ha hd hi hne i
  by_contra! h
  have he : endpoint w i=1 := by omega
  exact hn ⟨0,by simpa using he⟩

/-- The sharper all-length clock on EVERY nontrivial actual integral cycle.
The previous per-point avoid1 condition is now derived structurally. -/
theorem prefix_falls_nontrivial (w : List ℕ) [NeZero (heavy w).card]
    (ha : ∀ a∈w,0<a) (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    (hne : cycleRoot w≠1) (s : Fin (heavy w).card) (j n N : ℕ)
    (hh : height w s j≤(N:ℝ)) :
    41*(∑ i∈range n,(exponent w (phase w s (j+(i+1)))-1))<
      41*N+24*(∑ i∈range n,rise w s (j+i))+11*n := by
  let a:=fun i=>rise w s (j+i)
  let e:=fun i=>exponent w (phase w s (j+(i+1)))-1
  let x:=fun i=>endpoint w (phase w s (j+i))
  have hr : ∀ i<n,Run (a i) (e i) (x i) (x (i+1)) :=
    AlgebraicWindowActual.actual_runs w ha hd hi s j n
  have hs : x 0+1≤2^N := by simpa only [x,Nat.add_zero] using GeneralRiseActual.source_of_height w s j N hh
  exact AlgebraicWindowNontrivial.prefix_falls_65_41 hr
    (fun i _=>endpoint_floor w ha hd hi hne _)
    ((show (0:ℕ)<2 by decide).trans_le (endpoint_floor w ha hd hi hne (phase w s (j+n))))
    (by omega)

/-- The sharper whole-window criterion on the actual canonical terminal
cofactor; no freely chosen intermediate endpoints or cofactors occur. -/
theorem window_of_headroom (w : List ℕ) [NeZero (heavy w).card]
    (ha : ∀ a∈w,0<a) (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    (s : Fin (heavy w).card) (j n N K d : ℕ) (hh : height w s j≤(N:ℝ))
    (hm : (∑ i∈range n,rise w s (j+i))+d≤N+K)
    (hw : 2^d*(2^(2*(n-1))*3^((∑ i∈range n,rise w s (j+i))-(n-1)))+
      2^((∑ i∈range n,(exponent w (phase w s (j+(i+1)))-1))+K)≤
      2^((∑ i∈range n,(exponent w (phase w s (j+(i+1)))-1))+K+d+1)*
        cofactor w (phase w s (j+n))) :
    (∑ i∈range (n+1),rise w s (j+i))≤N+K := by
  let a:=fun i=>rise w s (j+i)
  let e:=fun i=>exponent w (phase w s (j+(i+1)))-1
  let x:=fun i=>endpoint w (phase w s (j+i))
  have hr : ∀ i<n+1,Run (a i) (e i) (x i) (x (i+1)) :=
    AlgebraicWindowActual.actual_runs w ha hd hi s j (n+1)
  have hs : x 0+1≤2^N := by simpa only [x,Nat.add_zero] using GeneralRiseActual.source_of_height w s j N hh
  have hy : x n+1=2^(a n)*cofactor w (phase w s (j+n)) :=
    (cofactor_spec w ha hd hi (phase w s (j+n))).2
  exact UniformRiseHeadroomCore.window_of_headroom a e x _ hr hy hs hm hw

/-- One actual consumer supplies every listed partial-prefix family. It
retains the prefix restriction and does not certify a whole original row. -/
theorem all_table_prefix_families (R : UniformRiseHeadroomTable.Entry)
    (hR : R∈UniformRiseHeadroomTable.entries)
    (w : List ℕ) [NeZero (heavy w).card] (ha : ∀ a∈w,0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    (s : Fin (heavy w).card) (j : ℕ) (hh : height w s j≤(R.N:ℝ))
    (hA : (∑ i∈range (R.r-1),rise w s (j+i))≤R.newM) :
    (∑ i∈range R.r,rise w s (j+i))≤R.B := by
  exact UniformRiseHeadroomTable.all_prefix_families R hR
    (fun i=>rise w s (j+i))
    (fun i=>exponent w (phase w s (j+(i+1)))-1)
    (fun i=>endpoint w (phase w s (j+i)))
    (AlgebraicWindowActual.actual_runs w ha hd hi s j R.r)
    (by simpa only [Nat.add_zero] using GeneralRiseActual.source_of_height w s j R.N hh) hA

#print axioms endpoint_floor
#print axioms prefix_falls_nontrivial
#print axioms window_of_headroom
#print axioms all_table_prefix_families
end CollatzConjecture.UniformRiseHeadroomActual

-- Combined unchanged own body: UniformRiseHeadroomRational
/-!
Rational, arbitrary-length recovery of the terminal rounding allowance.
Fixed constants may be sharpened without changing the general proof.
Source>=2 remains explicit here and is supplied structurally by the actual
nontrivial-cycle consumer. No universal row/S3/170 claim is made.
-/
namespace CollatzConjecture.UniformRiseHeadroomRational
open Finset ThreeRiseArithmetic AlgebraicWindowClock AlgebraicWindowBudget
open AlgebraicWindowCofactor
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096

/-- Recover almost one bit from ANY rational strict prefix transport. -/
theorem terminal_budget {A E b x X N K q L h : ℕ} (hq : 0<q)
    (ht : 2^(q*E)*x^q<2^L*X^q) (hs : X≤2^N) (hy : 2^b≤x+1)
    (hm : A+h≤N+K) (hc : q*A+L≤q*(E+K)+(q-1))
    (hfixed : 2^((h+1)*q-1)≤(2^(h+1)-1)^q) : A+b≤N+K := by
  by_contra! hb
  have hb' : h+1≤b := by omega
  let H:=(2:ℕ)^(h+1)
  let C:=H-1
  let R:=(h+1)*q-1
  have hH : H=C+1 := by dsimp only [C,H];have:=Nat.two_pow_pos (h+1);omega
  have hHp : H≤2^b := Nat.pow_le_pow_right (by decide) hb'
  have hterm : C*2^b≤H*x := by
    have hm':=Nat.mul_le_mul_left H hy
    nlinarith only [hm',hHp,hH]
  have hlow : 2^(q*b+R)≤2^((h+1)*q)*x^q := by
    calc
      _=2^R*((2:ℕ)^b)^q := by rw [←pow_mul,←pow_add];congr 1;ring
      _≤C^q*((2:ℕ)^b)^q := Nat.mul_le_mul_right _ hfixed
      _≤H^q*x^q := by simpa only [mul_pow] using Nat.pow_le_pow_left hterm q
      _=_ := by dsimp only [H];rw [←pow_mul]
  have hlow' : 2^(q*(A+E+b)+R)≤2^(q*(A+E)+(h+1)*q)*x^q := by
    calc
      _=2^(q*(A+E))*2^(q*b+R) := by rw [←pow_add];congr 1;ring
      _≤2^(q*(A+E))*(2^((h+1)*q)*x^q) := Nat.mul_le_mul_left _ hlow
      _=_ := by rw [←Nat.mul_assoc,←pow_add]
  have hhigh : 2^(q*(A+E)+(h+1)*q)*x^q<2^(q*A+L+q*N+(h+1)*q) := by
    calc
      _=2^(q*A+(h+1)*q)*(2^(q*E)*x^q) := by rw [←Nat.mul_assoc,←pow_add];congr 2;ring
      _<2^(q*A+(h+1)*q)*(2^L*X^q) := Nat.mul_lt_mul_of_pos_left ht (Nat.two_pow_pos _)
      _≤2^(q*A+(h+1)*q)*(2^L*((2:ℕ)^N)^q) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs q))
      _=2^(q*A+L+q*N+(h+1)*q) := by
        rw [←pow_mul,←Nat.mul_assoc,←pow_add,←pow_add]
        congr 1
        ring
  have hprod : 0<(h+1)*q := Nat.mul_pos (by omega) hq
  have hR : R+1=(h+1)*q := Nat.sub_add_cancel (show 1≤(h+1)*q from hprod)
  have hq' : q-1+1=q := Nat.sub_add_cancel hq
  have hscore:=Nat.mul_le_mul_left q (by omega : N+K+1≤A+b)
  have hexp : q*A+L+q*N+(h+1)*q≤q*(A+E+b)+R := by
    nlinarith only [hc,hR,hq',hscore]
  have hp:=Nat.pow_le_pow_right (by decide : 1≤(2:ℕ)) hexp
  omega

/-- Sharper shifted-first transport with an arbitrary certified per-run
overhead. All successive endpoints are the same shared path points. -/
theorem shifted_prefix {p q d : ℕ} (hq : 0<q) (hp : q≤p)
    (hpq : (3:ℕ)^q≤2^p) (hdq : (32:ℕ)^q≤2^d*27^q)
    (a e x : ℕ → ℕ) (n : ℕ) (hn : 1≤n)
    (hr : ∀ i<n,Run (a i) (e i) (x i) (x (i+1)))
    (hmin : ∀ i<n,2≤x i) :
    2^(q*rises e n)*(x n)^q<2^((p-q)*rises a n+d*(n-1))*(x 0+1)^q := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hz : n=0
    · subst n
      simpa [rises] using shifted_run_clock hq hp hpq (hr 0 (by omega))
    have old:=ih (by omega) (fun i hi=>hr i (by omega)) (fun i hi=>hmin i (by omega))
    have step:=AlgebraicWindowNontrivial.run_clock hp hpq hdq (hr n (by omega)) (hmin n (by omega))
    simp only [rises,Finset.sum_range_succ]
    change 2^(q*(rises e n+e n))*(x (n+1))^q<
      2^((p-q)*(rises a n+a n)+d*((n+1)-1))*(x 0+1)^q
    calc
      _=2^(q*rises e n)*(2^(q*e n)*(x (n+1))^q) := by rw [Nat.mul_add,pow_add];ring
      _≤2^(q*rises e n)*(2^((p-q)*a n+d)*(x n)^q) := Nat.mul_le_mul_left _ step
      _=2^((p-q)*a n+d)*(2^(q*rises e n)*(x n)^q) := by ring
      _<2^((p-q)*a n+d)*(2^((p-q)*rises a n+d*(n-1))*(x 0+1)^q) :=
        Nat.mul_lt_mul_of_pos_left old (Nat.two_pow_pos _)
      _=_ := by
        rw [←Nat.mul_assoc,←pow_add]
        congr 2
        have hd : d*(n-1)+d=d*n := by rw [←Nat.mul_succ];congr 1;omega
        have hn' : n+1-1=n := by omega
        rw [hn']
        nlinarith only [hd]

/-- An all-length family with essentially one extra bit of total-fall
credit. All required comparisons are fixed, independent of table height. -/
theorem window_of_rational_falls {p q d h N K n : ℕ} (hq : 0<q) (hp : q≤p)
    (hpq : (3:ℕ)^q≤2^p) (hdq : (32:ℕ)^q≤2^d*27^q)
    (hfixed : 2^((h+1)*q-1)≤(2^(h+1)-1)^q)
    (a e x : ℕ → ℕ)
    (hr : ∀ i<n+1,Run (a i) (e i) (x i) (x (i+1)))
    (hmin : ∀ i<n,2≤x i) (hs : x 0+1≤2^N) (hm : rises a n+h≤N+K)
    (hc : p*rises a n+d*(n-1)≤q*(rises e n+K)+(q-1)) :
    rises a (n+1)≤N+K := by
  by_cases hz : n=0
  · subst n
    have ht:=run_source_bound (hr 0 (by omega)) hs
    simpa [rises] using ht.trans (Nat.le_add_right N K)
  have ht:=shifted_prefix hq hp hpq hdq a e x n (by omega)
    (fun i hi=>hr i (by omega)) hmin
  obtain ⟨u,hu,_,hy,_⟩:=run_quotient (hr n (by omega))
  have hsource : 2^(a n)≤x n+1 := by
    rw [hy]
    simpa using Nat.mul_le_mul_left (2^(a n)) (show 1≤u by omega)
  have hpa : q*rises a n+(p-q)*rises a n=p*rises a n := by rw [←Nat.add_mul];congr 1;omega
  have ht':=terminal_budget hq ht hs hsource hm (by omega) hfixed
  simpa only [rises,Finset.sum_range_succ] using ht'

/-- Fixed65/41 rate,11/41 overhead and6-rise headroom, valid at every length. -/
theorem window_65_41 {N K n : ℕ} (a e x : ℕ → ℕ)
    (hr : ∀ i<n+1,Run (a i) (e i) (x i) (x (i+1)))
    (hmin : ∀ i<n,2≤x i) (hs : x 0+1≤2^N) (hm : rises a n+6≤N+K)
    (hc : 65*rises a n+11*(n-1)≤41*(rises e n+K)+40) :
    rises a (n+1)≤N+K := by
  exact window_of_rational_falls (h:=6) (by decide : 0<(41:ℕ)) (by decide : 41≤(65:ℕ))
    (by norm_num : (3:ℕ)^41≤2^65) (by norm_num : (32:ℕ)^41≤2^11*27^41)
    (by norm_num) a e x hr hmin hs hm hc

/-- The stronger explicit cutoff valid for ALL cofactor/fall choices on
windows whose source points avoid1. Actual nontrivial cycles supply that. -/
theorem small_prefix_65_41 {N K n : ℕ} (hn : 1≤n) (a e x : ℕ → ℕ)
    (hr : ∀ i<n+1,Run (a i) (e i) (x i) (x (i+1)))
    (hmin : ∀ i<n,2≤x i) (hs : x 0+1≤2^N)
    (hM : (41*K+30*n+51)/65+6≤N+K)
    (hA : rises a n≤(41*K+30*n+51)/65) : rises a (n+1)≤N+K := by
  have he:=AlgebraicWindowFamilies.falls_ge_length (n:=n)
    (fun i hi=>hr i (by omega : i<n+1))
  have hmod:=Nat.mod_add_div (41*K+30*n+51) 65
  apply window_65_41 a e x hr hmin hs (by omega)
  omega

#print axioms terminal_budget
#print axioms shifted_prefix
#print axioms window_of_rational_falls
#print axioms window_65_41
#print axioms small_prefix_65_41
end CollatzConjecture.UniformRiseHeadroomRational

-- Combined unchanged own body: UniformRiseHeadroomZero
/-!
Zero per-run overhead at any certified large source floor. The actual
nontrivial-cycle client reuses the EXISTING accepted convergence-through-
one-million theorem; it does not assume F71 or perform a new finite census.
All finite-convergence, no-reachesOne, Run, C4 and prior clock credits kept.
-/
namespace CollatzConjecture.UniformRiseHeadroomZero
open Finset ThreeRiseArithmetic AlgebraicWindowClock AlgebraicWindowCofactor
open UniformRiseHeadroomRational
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096

theorem source_ratio {M p q x : ℕ} (hM : 0<M) (hm : M≤x)
    (hc : 3^q*(M+1)^q≤2^p*M^q) : 3^q*(x+1)^q≤2^p*x^q := by
  have hcross : M*(x+1)≤(M+1)*x := by nlinarith
  have hp : M^q*(3^q*(x+1)^q)≤M^q*(2^p*x^q) := by
    calc
      _=3^q*(M*(x+1))^q := by rw [mul_pow];ring
      _≤3^q*((M+1)*x)^q := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcross q)
      _=(3^q*(M+1)^q)*x^q := by rw [mul_pow];ring
      _≤(2^p*M^q)*x^q := Nat.mul_le_mul_right _ hc
      _=_ := by ring
  have hpos : 0<M^q := by positivity
  nlinarith only [hp,hpos]

/-- The fixed rational comparison absorbs the ENTIRE additive source
correction at each Run. Its proof is algebraic and uniform in a,e,x,y. -/
theorem run_clock {M p q a e x y : ℕ} (hq : 0<q) (hp : q≤p)
    (hpq : (3:ℕ)^q≤2^p) (hM : 0<M)
    (hc : (3:ℕ)^q*(M+1)^q≤2^p*M^q)
    (hr : Run a e x y) (hm : M≤x) :
    2^(q*e)*y^q<2^((p-q)*a)*x^q := by
  have hs:=Nat.pow_lt_pow_left (shifted_run_exact hr) (by omega : q≠0)
  have hratio:=source_ratio hM hm hc
  have hswap : ((3:ℕ)^a)^q=((3:ℕ)^q)^a := by simp only [←pow_mul,Nat.mul_comm]
  have hcoef : ((3:ℕ)^a)^q*(x+1)^q≤((2:ℕ)^p)^a*x^q := by
    calc
      _=(((3:ℕ)^q)^(a-1))*(3^q*(x+1)^q) := by
        rw [hswap,←Nat.mul_assoc,←pow_succ];congr 2;have:=hr.apos;omega
      _≤(((3:ℕ)^q)^(a-1))*(2^p*x^q) := Nat.mul_le_mul_left _ hratio
      _≤(((2:ℕ)^p)^(a-1))*(2^p*x^q) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hpq (a-1))
      _=_ := by rw [←Nat.mul_assoc,←pow_succ];congr 2;have:=hr.apos;omega
  let C:=(2:ℕ)^(q*a)
  have h2 : ((2:ℕ)^(a+e))^q=C*2^(q*e) := by
    dsimp only [C]
    rw [←pow_mul,←pow_add]
    congr 1
    ring
  have hC : ((2:ℕ)^p)^a=C*2^((p-q)*a) := by
    dsimp only [C]
    rw [←pow_mul,←pow_add]
    congr 1
    have he : p=q+(p-q) := by omega
    nlinarith only [he]
  have hh : C*(2^(q*e)*y^q)<C*(2^((p-q)*a)*x^q) := by
    calc
      _<((3:ℕ)^a)^q*(x+1)^q := by simpa only [mul_pow,h2,Nat.mul_assoc] using hs
      _≤((2:ℕ)^p)^a*x^q := hcoef
      _=_ := by rw [hC];ring
  have hpos : 0<C := by dsimp only [C];positivity
  nlinarith only [hh,hpos]

/-- A single multiplicative rate, with NO additive charge for window length. -/
theorem prefix_clock {M p q : ℕ} (hq : 0<q) (hp : q≤p)
    (hpq : (3:ℕ)^q≤2^p) (hM : 0<M)
    (hc : (3:ℕ)^q*(M+1)^q≤2^p*M^q)
    (a e x : ℕ → ℕ) (n : ℕ)
    (hr : ∀ i<n,Run (a i) (e i) (x i) (x (i+1)))
    (hmin : ∀ i<n,M≤x i) :
    2^(q*rises e n)*(x n)^q≤2^((p-q)*rises a n)*(x 0)^q := by
  induction n with
  | zero => simp [rises]
  | succ n ih =>
    have old:=ih (fun i hi=>hr i (by omega)) (fun i hi=>hmin i (by omega))
    have step:=(run_clock hq hp hpq hM hc (hr n (by omega)) (hmin n (by omega))).le
    simp only [rises,Finset.sum_range_succ]
    change 2^(q*(rises e n+e n))*(x (n+1))^q≤2^((p-q)*(rises a n+a n))*(x 0)^q
    calc
      _=2^(q*rises e n)*(2^(q*e n)*(x (n+1))^q) := by rw [Nat.mul_add,pow_add];ring
      _≤2^(q*rises e n)*(2^((p-q)*a n)*(x n)^q) := Nat.mul_le_mul_left _ step
      _=2^((p-q)*a n)*(2^(q*rises e n)*(x n)^q) := by ring
      _≤2^((p-q)*a n)*(2^((p-q)*rises a n)*(x 0)^q) := Nat.mul_le_mul_left _ old
      _=_ := by rw [←Nat.mul_assoc,←pow_add];congr 2;ring

/-- Generic zero-overhead family: pA<=q(E+K)+(q−1), at ANY length. -/
theorem window_of_falls {M p q h N K n : ℕ} (hq : 0<q) (hp : q≤p)
    (hpq : (3:ℕ)^q≤2^p) (hM : 0<M)
    (hc : (3:ℕ)^q*(M+1)^q≤2^p*M^q)
    (hfixed : 2^((h+1)*q-1)≤(2^(h+1)-1)^q)
    (a e x : ℕ → ℕ)
    (hr : ∀ i<n+1,Run (a i) (e i) (x i) (x (i+1)))
    (hmin : ∀ i<n,M≤x i) (hs : x 0+1≤2^N) (hm : rises a n+h≤N+K)
    (hcredit : p*rises a n≤q*(rises e n+K)+(q-1)) :
    rises a (n+1)≤N+K := by
  have ht:=prefix_clock hq hp hpq hM hc a e x n (fun i hi=>hr i (by omega)) hmin
  have ht' : 2^(q*rises e n)*(x n)^q<2^((p-q)*rises a n)*(x 0+1)^q :=
    ht.trans_lt (Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_left (Nat.lt_succ_self (x 0)) (by omega : q≠0)) (Nat.two_pow_pos _))
  obtain ⟨u,hu,_,hy,_⟩:=run_quotient (hr n (by omega))
  have hsource : 2^(a n)≤x n+1 := by
    rw [hy]
    simpa using Nat.mul_le_mul_left (2^(a n)) (show 1≤u by omega)
  have hpa : q*rises a n+(p-q)*rises a n=p*rises a n := by rw [←Nat.add_mul];congr 1;omega
  have h:=UniformRiseHeadroomRational.terminal_budget hq ht' hs hsource hm (by omega) hfixed
  simpa only [rises,Finset.sum_range_succ] using h

/-- Fixed485/306 rate, no per-run overhead, and8-rise headroom. The three
fixed comparisons are at most about6600bits, independent of all tableN. -/
theorem window_485_306 {N K n : ℕ} (a e x : ℕ → ℕ)
    (hr : ∀ i<n+1,Run (a i) (e i) (x i) (x (i+1)))
    (hmin : ∀ i<n,1000000≤x i) (hs : x 0+1≤2^N)
    (hm : rises a n+8≤N+K) (hc : 485*rises a n≤306*(rises e n+K)+305) :
    rises a (n+1)≤N+K := by
  exact window_of_falls (M:=1000000) (h:=8) (by decide : 0<(306:ℕ))
    (by decide : 306≤(485:ℕ)) (by norm_num : (3:ℕ)^306≤2^485)
    (by decide) (by norm_num) (by norm_num) a e x hr hmin hs hm hc

theorem small_prefix_formula {N K n : ℕ} (a e x : ℕ → ℕ)
    (hr : ∀ i<n+1,Run (a i) (e i) (x i) (x (i+1)))
    (hmin : ∀ i<n,1000000≤x i) (hs : x 0+1≤2^N)
    (hM : (306*(K+n)+305)/485+8≤N+K)
    (hA : rises a n≤(306*(K+n)+305)/485) : rises a (n+1)≤N+K := by
  have he:=AlgebraicWindowFamilies.falls_ge_length (n:=n)
    (fun i hi=>hr i (by omega : i<n+1))
  have hmod:=Nat.mod_add_div (306*(K+n)+305) 485
  apply window_485_306 a e x hr hmin hs (by omega)
  omega

/-- Reuse of an existing accepted finite-convergence theorem, not a new
finite check or F71 premise. Nontrivial actual endpoints exceed one million. -/
theorem endpoint_million_floor (w : List ℕ) [NeZero (HeavyCyclic.heavy w).card]
    (ha : ∀ a∈w,0<a) (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    (hne : cycleRoot w≠1) (i : Fin (HeavyCyclic.heavy w).card) :
    1000000≤HeavyCyclic.endpoint w i := by
  have hp:=UniformRiseHeadroomActual.endpoint_floor w ha hd hi hne i
  have hn:=HeavyCyclic.endpoint_not_reachesOne w ha hd hi hne i
  by_contra! h
  exact hn (FiniteConvergenceMillion.reachesOne_le_million _ (by omega) (by omega))

#print axioms source_ratio
#print axioms run_clock
#print axioms prefix_clock
#print axioms window_of_falls
#print axioms window_485_306
#print axioms small_prefix_formula
#print axioms endpoint_million_floor
end CollatzConjecture.UniformRiseHeadroomZero

-- Combined unchanged own body: UniformRiseHeadroomFinal
/-!
All-length actual-cycle clients and one tiny parameter batch for the frozen
122-input baseline. Cutoff improvements are PARTIAL PREFIX FAMILIES, not
whole inputs, a fresh disjoint census or an unconditional170 proof.
The existing accepted million-convergence/no-reachesOne authors retain
their finite-result credit; no new trajectory enumeration occurs here.
-/
namespace CollatzConjecture.UniformRiseHeadroomFinal
open Finset HeavyCyclic HercherThreeRise ActualTrueTrough ThreeRiseArithmetic
open AlgebraicWindowClock UniformRiseHeadroomTable
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096

def sharpCutoff (R : Entry) : ℕ := (41*(R.B-R.N)+30*(R.r-1)+51)/65
def millionCutoff (R : Entry) : ℕ := (306*((R.B-R.N)+(R.r-1))+305)/485

def valid (R : Entry) : Bool := decide (sharpCutoff R+6≤R.B ∧
    millionCutoff R+8≤R.B ∧ R.newM≤ sharpCutoff R ∧ sharpCutoff R≤ millionCutoff R)

/-- Only short integer arithmetic over122 parameter records, no Run paths. -/
theorem arithmetic_batch : entries.all valid=true := by decide

/-- Counts are relative to the PREVIOUS8/5 symbolic formula, not claims of
new whole inputs or otherwise unaccounted trajectory branches. -/
theorem cutoff_inventory :
    (entries.filter (fun R=>R.oldM< sharpCutoff R)).length=107 ∧
    (entries.filter (fun R=>R.oldM< millionCutoff R)).length=118 ∧
    (entries.filter (fun R=>R.newM< millionCutoff R)).length=87 ∧
    (entries.filter (fun R=>sharpCutoff R< millionCutoff R)).length=54 := by decide

/-- Removing the per-run overhead gives a strict fall envelope uniform in
the window length, for every nontrivial actual positive integral cycle. -/
theorem prefix_falls (w : List ℕ) [NeZero (heavy w).card]
    (ha : ∀ a∈w,0<a) (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    (hne : cycleRoot w≠1) (s : Fin (heavy w).card) (j n N : ℕ)
    (hh : height w s j≤(N:ℝ)) :
    306*(∑ i∈range n,(exponent w (phase w s (j+(i+1)))-1))<
      306*N+179*(∑ i∈range n,rise w s (j+i)) := by
  let a:=fun i=>rise w s (j+i)
  let e:=fun i=>exponent w (phase w s (j+(i+1)))-1
  let x:=fun i=>endpoint w (phase w s (j+i))
  have hr : ∀ i<n,Run (a i) (e i) (x i) (x (i+1)) :=
    AlgebraicWindowActual.actual_runs w ha hd hi s j n
  have hmin : ∀ i<n,1000000≤x i := fun i _=>UniformRiseHeadroomZero.endpoint_million_floor w ha hd hi hne _
  have ht:=UniformRiseHeadroomZero.prefix_clock (M:=1000000)
    (by decide : 0<(306:ℕ)) (by decide : 306≤(485:ℕ))
    (by norm_num : (3:ℕ)^306≤2^485) (by decide) (by norm_num) a e x n hr hmin
  have hs : x 0+1≤2^N := by simpa only [x,Nat.add_zero] using GeneralRiseActual.source_of_height w s j N hh
  have hp : 0<x n := (show (0:ℕ)<1000000 by decide).trans_le
    (UniformRiseHeadroomZero.endpoint_million_floor w ha hd hi hne (phase w s (j+n)))
  have hl : 2^(306*rises e n)≤2^(306*rises e n)*(x n)^306 := by
    have hxpos : 0<(x n)^306 := by positivity
    have hx : 1≤(x n)^306 := hxpos
    simpa using Nat.mul_le_mul_left (2^(306*rises e n)) hx
  have hpow : (2:ℕ)^(306*rises e n)<2^(306*N+179*rises a n) := by
    calc
      _≤2^(179*rises a n)*(x 0)^306 := hl.trans ht
      _<2^(179*rises a n)*((2:ℕ)^N)^306 :=
        Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by omega : x 0<2^N) (by decide)) (Nat.two_pow_pos _)
      _=_ := by rw [←pow_mul,←pow_add];congr 1;ring
  change 306*rises e n<306*N+179*rises a n
  by_contra! hbad
  have h:=Nat.pow_le_pow_right (by decide : 1≤(2:ℕ)) hbad
  omega

/-- Actual-cycle all-length fall-credit formula, with no accumulated charge
for the number of Runs and no F71 premise. -/
theorem window_of_falls (w : List ℕ) [NeZero (heavy w).card]
    (ha : ∀ a∈w,0<a) (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    (hne : cycleRoot w≠1) (s : Fin (heavy w).card) (j n N K : ℕ)
    (hh : height w s j≤(N:ℝ))
    (hm : (∑ i∈range n,rise w s (j+i))+8≤N+K)
    (hc : 485*(∑ i∈range n,rise w s (j+i))≤
      306*((∑ i∈range n,(exponent w (phase w s (j+(i+1)))-1))+K)+305) :
    (∑ i∈range (n+1),rise w s (j+i))≤N+K := by
  exact UniformRiseHeadroomZero.window_485_306
    (fun i=>rise w s (j+i)) (fun i=>exponent w (phase w s (j+(i+1)))-1)
    (fun i=>endpoint w (phase w s (j+i)))
    (AlgebraicWindowActual.actual_runs w ha hd hi s j (n+1))
    (fun i _=>UniformRiseHeadroomZero.endpoint_million_floor w ha hd hi hne _)
    (by simpa only [Nat.add_zero] using GeneralRiseActual.source_of_height w s j N hh) hm hc

/-- One closed formula certifies a partial-prefix region in EVERY original
baseline entry. Nontriviality supplies the already-proved million floor. -/
theorem all_table_prefix_families (R : Entry) (hR : R∈entries)
    (w : List ℕ) [NeZero (heavy w).card] (ha : ∀ a∈w,0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1) (hne : cycleRoot w≠1)
    (s : Fin (heavy w).card) (j : ℕ) (hh : height w s j≤(R.N:ℝ))
    (hA : (∑ i∈range (R.r-1),rise w s (j+i))≤ millionCutoff R) :
    (∑ i∈range R.r,rise w s (j+i))≤R.B := by
  have hd0 : sharpCutoff R+6≤R.B ∧ millionCutoff R+8≤R.B ∧
      R.newM≤ sharpCutoff R ∧ sharpCutoff R≤ millionCutoff R := by
    exact of_decide_eq_true (List.all_eq_true.mp arithmetic_batch R hR)
  have hd1 : 1≤R.r-1 ∧ R.N≤R.B ∧
      R.oldM=(5*(R.B-R.N)+3*(R.r-1)+2)/8 ∧
      R.newM=(5*(R.B-R.N)+3*(R.r-1)+6)/8 ∧ R.newM+3≤R.B := by
    exact of_decide_eq_true (List.all_eq_true.mp UniformRiseHeadroomTable.arithmetic_batch R hR)
  have hlen : R.r-1+1=R.r := by omega
  have h:=UniformRiseHeadroomZero.small_prefix_formula (K:=R.B-R.N)
    (fun i=>rise w s (j+i)) (fun i=>exponent w (phase w s (j+(i+1)))-1)
    (fun i=>endpoint w (phase w s (j+i)))
    (fun i hit=>AlgebraicWindowActual.actual_runs w ha hd hi s j R.r i (by omega))
    (fun i _=>UniformRiseHeadroomZero.endpoint_million_floor w ha hd hi hne _)
    (by simpa only [Nat.add_zero] using GeneralRiseActual.source_of_height w s j R.N hh)
    (by change millionCutoff R+8≤R.N+(R.B-R.N);omega) hA
  simpa only [hlen,Nat.add_sub_of_le hd1.2.1,rises] using h

#print axioms arithmetic_batch
#print axioms cutoff_inventory
#print axioms prefix_falls
#print axioms window_of_falls
#print axioms all_table_prefix_families
end CollatzConjecture.UniformRiseHeadroomFinal

-- Combined unchanged own body: UniformRiseHeadroomAffine
/-!
Exact all-length affine-cofactor formula. On a minimal dyadic source band,
ONE explicit sparse-power inequality is NECESSARY AND SUFFICIENT for the
desired whole-window rise budget. No rounding factor or source-floor
assumption is imposed. Its universal arithmetic proof remains OPEN.
Credits: original affine/Run/cylinder authors; C4's minimal-source reduction,
source277/physical/clock authors and Mathlib. No novelty priority claim.
-/
namespace CollatzConjecture.UniformRiseHeadroomAffine
open Finset ThreeRiseArithmetic AlgebraicWindowClock
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

/-- Shifted-source affine offset, determined by the shared rise/fall word. -/
def offset (a e : ℕ → ℕ) : ℕ → ℕ
  | 0=>0
  | n+1=>3^(a n)*offset a e n+
      2^(rises a n+rises e n+a n)*(2^(e n)-1)

theorem run_identity {a e x y : ℕ} (hr : Run a e x y) :
    2^(a+e)*(y+1)=3^a*(x+1)+2^a*(2^e-1) := by
  obtain ⟨t,_,_,hx,hpeak⟩:=run_quotient hr
  have he : (2:ℕ)^e-1+1=2^e := Nat.sub_add_cancel (Nat.two_pow_pos e)
  have hp:=congrArg (fun n:ℕ=>2^a*n) hpeak
  have hxx:=congrArg (fun n:ℕ=>3^a*n) hx
  have hd:=congrArg (fun n:ℕ=>2^a*n) he
  rw [pow_add]
  ring_nf at hp hxx hd ⊢
  omega

/-- Exact composition for EVERY window length; no estimates are used. -/
theorem prefix_identity (a e x : ℕ → ℕ) (n : ℕ)
    (hr : ∀ i<n,Run (a i) (e i) (x i) (x (i+1))) :
    2^(rises a n+rises e n)*(x n+1)=3^(rises a n)*(x 0+1)+offset a e n := by
  induction n with
  | zero => simp [rises,offset]
  | succ n ih =>
    have old:=ih (fun i hi=>hr i (by omega))
    have step:=run_identity (hr n (by omega))
    simp only [rises,Finset.sum_range_succ]
    change 2^((rises a n+a n)+(rises e n+e n))*(x (n+1)+1)=
      3^(rises a n+a n)*(x 0+1)+offset a e (n+1)
    calc
      _=2^(rises a n+rises e n)*(2^(a n+e n)*(x (n+1)+1)) := by
        rw [←Nat.mul_assoc,←pow_add];congr 2;omega
      _=2^(rises a n+rises e n)*(3^(a n)*(x n+1)+2^(a n)*(2^(e n)-1)) := by rw [step]
      _=3^(a n)*(2^(rises a n+rises e n)*(x n+1))+
          2^(rises a n+rises e n+a n)*(2^(e n)-1) := by rw [pow_add];ring
      _=3^(a n)*(3^(rises a n)*(x 0+1)+offset a e n)+
          2^(rises a n+rises e n+a n)*(2^(e n)-1) := by rw [old]
      _=_ := by simp only [offset,pow_add];ring

theorem offset_pos {a e x : ℕ → ℕ} {n : ℕ} (hn : 1≤n)
    (hr : ∀ i<n,Run (a i) (e i) (x i) (x (i+1))) : 0<offset a e n := by
  cases n with
  | zero => omega
  | succ n =>
    have he:= (hr n (by omega)).epos
    have hpow : (2:ℕ)≤2^(e n) := by
      have h:=Nat.pow_le_pow_right (by decide : 1≤(2:ℕ)) he
      simpa using h
    have hp : 0<2^(rises a n+rises e n+a n)*(2^(e n)-1) :=
      Nat.mul_pos (Nat.two_pow_pos _) (by omega)
    dsimp only [offset]
    omega

/-- Positive affine offsets make the lower end of a dyadic source band an
EXACT test for the integral terminal exponent, rather than a loose bound. -/
theorem affine_band_iff {S E X c D u N B : ℕ} (hN : 1≤N)
    (hs : X≤2^N) (hband : 2^N≤2*X) (hD : 0<D)
    (hid : 2^(S+E)*u=c*X+D) :
    S≤B ↔ c*2^(N-1)+D≤2^(B+E)*u := by
  have hp:=GeneralRisePartition.two_pred hN
  have hlow : 2^(N-1)≤X := by omega
  constructor
  · intro hb
    calc
      _≤c*X+D := Nat.add_le_add_right (Nat.mul_le_mul_left c hlow) D
      _=2^(S+E)*u := hid.symm
      _≤2^(B+E)*u := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  · intro hc
    have hpow : 2^(S+E)*u<2^(B+E+1)*u := by
      calc
        _=c*X+D := hid
        _≤c*2^N+D := Nat.add_le_add_right (Nat.mul_le_mul_left c hs) D
        _<c*2^N+2*D := by omega
        _=2*(c*2^(N-1)+D) := by rw [←hp];ring
        _≤2*(2^(B+E)*u) := Nat.mul_le_mul_left 2 hc
        _=2^(B+E+1)*u := by rw [pow_add];ring
    by_contra! hb
    have h:=Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 1≤(2:ℕ))
      (by omega : B+E+1≤S+E))
    omega

/-- Complete exact whole-window criterion for ANY number of rises. The
cofactor belongs to the actual final source and the offset to the same word. -/
theorem window_iff {N B n : ℕ} (hn : 1≤n) (a e x : ℕ → ℕ) (u : ℕ)
    (hr : ∀ i<n+1,Run (a i) (e i) (x i) (x (i+1)))
    (hy : x n+1=2^(a n)*u) (hs : x 0+1≤2^N)
    (hband : 2^N≤2*(x 0+1)) :
    rises a (n+1)≤B ↔
      3^(rises a n)*2^(N-1)+offset a e n≤2^(B+rises e n)*u := by
  have ht:=prefix_identity a e x n (fun i hi=>hr i (by omega : i<n+1))
  have hN : 1≤N := by
    have h:=run_source_bound (hr 0 (by omega)) hs
    have hp:= (hr 0 (by omega)).apos
    omega
  have hid : 2^((rises a n+a n)+rises e n)*u=
      3^(rises a n)*(x 0+1)+offset a e n := by
    calc
      _=2^(rises a n+rises e n)*(2^(a n)*u) := by rw [←Nat.mul_assoc,←pow_add];congr 2;omega
      _=2^(rises a n+rises e n)*(x n+1) := by rw [hy]
      _=_ := ht
  have h:=affine_band_iff hN hs hband
    (offset_pos hn (fun i hi=>hr i (by omega : i<n+1))) hid (B:=B)
  simpa only [rises,Finset.sum_range_succ] using h

/-- An exact universal arithmetic provider on minimal dyadic bands proves
the UNIFORM all-length rise theorem. The provider remains an open premise;
this theorem does not assert its inequality for unchecked table entries. -/
theorem uniform_of_band_inequality (B : ℕ → ℕ) (hmono : Monotone B)
    (n : ℕ) (hn : 1≤n)
    (hc : ∀ (M : ℕ) (a e x : ℕ → ℕ) (u : ℕ),
      (∀ i<n+1,Run (a i) (e i) (x i) (x (i+1))) →
      x n+1=2^(a n)*u → x 0+1≤2^M → 2^M≤2*(x 0+1) →
      3^(rises a n)*2^(M-1)+offset a e n≤2^(B M+rises e n)*u)
    {N : ℕ} (a e x : ℕ → ℕ)
    (hr : ∀ i<n+1,Run (a i) (e i) (x i) (x (i+1)))
    (hs : x 0+1≤2^N) : rises a (n+1)≤B N := by
  obtain ⟨M,hMN,hMs,hMb⟩:=UniformRiseHeadroomInduction.exists_dyadic_band (by omega : 0<x 0+1) hs
  obtain ⟨u,_,_,hy,_⟩:=run_quotient (hr n (by omega))
  have hw:=hc M a e x u hr hy hMs hMb
  have h:=(window_iff hn a e x u hr hy hMs hMb).mpr hw
  exact h.trans (hmono hMN)

#print axioms run_identity
#print axioms prefix_identity
#print axioms offset_pos
#print axioms affine_band_iff
#print axioms window_iff
#print axioms uniform_of_band_inequality
end CollatzConjecture.UniformRiseHeadroomAffine
