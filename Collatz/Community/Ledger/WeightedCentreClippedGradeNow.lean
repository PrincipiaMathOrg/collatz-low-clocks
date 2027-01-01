import Collatz.Community.Ledger.WeightedCentreLiteralPriceNow
import Collatz.Community.Ledger.WeightedCentreExactRawCountNow

namespace CollatzConjecture.WeightedCentreClippedGradeNow
open WeightedCentreFiniteCashDecoderNow
open Classical
set_option maxHeartbeats 5000000

/-- Four fixed schedules per ray pair: the two possible cash minima
on each arm, then the least upper strict order threshold. Pay and
eligible upper bounds can depend on the supplied grade, but the four
candidate indices need not. -/
theorem four_pair_iff
    (LeadL LeadU PayL PayU : ℕ → Prop) (Order : ℕ → ℕ → Prop)
    (mL mU NL NU : ℕ) (o : ℕ → ℕ)
    (hmL : 2 ≤ mL) (hmU : 2 ≤ mU)
    (hl : LeadL mL) (hu : LeadU mU)
    (ml : ∀ n, 2 ≤ n → LeadL n → mL ≤ n)
    (mu : ∀ n, 2 ≤ n → LeadU n → mU ≤ n)
    (sl : ∀ n, 2 ≤ n → n ≤ NL → LeadL n → PayL n)
    (su : ∀ n, 2 ≤ n → n ≤ NU → LeadU n → PayU n)
    (nl : ∀ n, 2 ≤ n → n ≤ NL → PayL n → LeadL (n+1))
    (nu : ∀ n, 2 ≤ n → n ≤ NU → PayU n → LeadU (n+1))
    (payUp : ∀ a b, 2 ≤ a → a ≤ b → b ≤ NU → PayU a → PayU b)
    (orderDown : ∀ a b u, a ≤ b → Order b u → Order a u)
    (orderUp : ∀ n a b, a ≤ b → Order n a → Order n b)
    (oMin : ∀ n u, 2 ≤ u → Order n u → o n ≤ u)
    (oOk : ∀ n, Order n (o n)) :
    (∃ n u, 2 ≤ n ∧ n ≤ NL ∧ 2 ≤ u ∧ u ≤ NU ∧ PayL n ∧ PayU u ∧ Order n u) ↔
    ∃ n p, (n=mL-1 ∨ n=mL) ∧ (p=mU-1 ∨ p=mU) ∧
      2 ≤ n ∧ n ≤ NL ∧ 2 ≤ p ∧ max p (o n) ≤ NU ∧
      PayL n ∧ PayU (max p (o n)) ∧ Order n (max p (o n)) := by
  constructor
  · rintro ⟨n,u,hn,hNL,hu0,hNU,pl,pu,ord⟩
    obtain ⟨a,ha,hAL,pa,amin,achoice⟩ :=
      predecessor_least LeadL PayL mL NL hmL hl ml sl nl ⟨n,hn,hNL,pl⟩
    obtain ⟨p,hp,hPU,pp,pmin,pchoice⟩ :=
      predecessor_least LeadU PayU mU NU hmU hu mu su nu ⟨u,hu0,hNU,pu⟩
    have han := amin n hn hNL pl
    have hpu := pmin u hu0 hNU pu
    have orderAU := orderDown a n u han ord
    have hou := oMin a u hu0 orderAU
    have hm : max p (o a) ≤ NU := (max_le hpu hou).trans hNU
    exact ⟨a,p,achoice,pchoice,ha,hAL,hp,hm,pa,
      payUp p _ hp (le_max_left _ _) hm pp,
      orderUp a _ _ (le_max_right _ _) (oOk a)⟩
  · rintro ⟨n,p,_,_,hn,hNL,hp,hNU,pl,pu,ord⟩
    exact ⟨n,max p (o n),hn,hNL,hp.trans (le_max_left _ _),hNU,pl,pu,ord⟩

/-- The exact affine cash test splits into a permanent leading case
and an initial interval. No late-tail approximation. -/
theorem cash_cut (X beta B D scale lambda0 b0 : ℚ)
    (hB : B=beta*X+b0) :
    scale*(lambda0*X-D)<B ↔ (scale*lambda0-beta)*X<b0+scale*D := by
  rw [hB]
  constructor <;> intro h <;> nlinarith only [h]

theorem permanent_cash (X A Q : ℚ) (hX : 0 ≤ X) (hA : A ≤ 0)
    (hQ : 0<Q) : A*X<Q :=
  (mul_nonpos_of_nonpos_of_nonneg hA hX).trans_lt hQ

theorem initial_cash (X : ℕ → ℚ) (A Q : ℚ) (hA : 0<A)
    (mono : Monotone X) {i j : ℕ} (hij : i ≤ j) (h : A*X j<Q) :
    A*X i<Q :=
  (mul_le_mul_of_nonneg_left (mono hij) hA.le).trans_lt h


private theorem one_add_le_pow (n : ℕ) : n+1 ≤ (2:ℕ)^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    omega

/-- A bounded carry along an unbounded exponential phase forces the
coefficient of the growing power to be zero. Only two exact bounds
are needed; there is no asymptotic sampling assumption. -/
theorem bounded_coefficient (D C : ℤ) (M S : ℕ) (hm : 1 ≤ M)
    (bounds : ∀ v : ℕ, 0 ≤ D*2^(M*v)+C ∧ D*2^(M*v)+C ≤ S) :
    D=0 := by
  let v := S+1
  have hv : v ≤ M*v := by
    simpa only [one_mul] using Nat.mul_le_mul_right v hm
  have hpow : v+1 ≤ (2:ℕ)^(M*v) :=
    (one_add_le_pow v).trans (Nat.pow_le_pow_right (by decide) hv)
  have hvp : S+2 ≤ (2:ℕ)^(M*v) := by simpa only [v,Nat.add_assoc] using hpow
  have hpow' : (S:ℤ)+2 ≤ (2:ℤ)^(M*v) := by exact_mod_cast hvp
  have hz := bounds 0
  simp only [Nat.mul_zero,pow_zero,mul_one] at hz
  have hvb := bounds v
  have H : 0 ≤ (2:ℤ)^(M*v)-1 := by omega
  by_contra ne
  rcases lt_or_gt_of_ne ne with hn|hp
  · have prod := mul_le_mul_of_nonneg_right (show D ≤ -1 by omega) H
    nlinarith only [prod,hpow',hz.2,hvb.1]
  · have prod := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ D by omega) H
    nlinarith only [prod,hpow',hz.1,hvb.2]

/-- The parent contact carry is independent of the index on a frozen
actual pure equal phase, directly from its checked affine identity and
the bounded actual word carry. In particular the cash boundary in the
next theorem is an exact exponential-power comparison. -/
theorem pure_constant_carry {q J : ℕ} {f g : ℕ → ℕ}
    (P : WeightedCentrePhysicalPhaseRebaseNow.Phase q J f g)
    (A0 : ℕ) (ha : 4 ≤ A0)
    (hf : ∀ v, f v=2^(A0+66*3^q*v)-12) :
    P.w=2^(A0+J) ∧ ∀ v : ℕ,
      (2:ℤ)^J*(f v:ℤ)=(3:ℤ)^(q+2)*(P.x v:ℤ)+((P.c:ℤ)-12*2^J) := by
  let M := 66*3^q
  have hM : 1 ≤ M := by
    have hp : 0<M := by dsimp only [M];positivity
    omega
  have exp_eq (v : ℕ) :
      (2:ℤ)^J*(f v:ℤ)=2^(A0+J)*2^(M*v)-12*2^J := by
    have hpow : (12:ℕ) ≤ 2^(A0+M*v) := by
      have h : (2:ℕ)^4 ≤ 2^(A0+M*v) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have h : f v+12=2^(A0+M*v) := by
      rw [hf v]
      change 2^(A0+M*v)-12+12=2^(A0+M*v)
      omega
    have h' : (f v:ℤ)+12=2^(A0+M*v) := by exact_mod_cast h
    rw [pow_add] at h'
    rw [pow_add]
    nlinarith only [congrArg (fun z : ℤ=>2^J*z) h']
  have phase_eq (v : ℕ) :
      (3:ℤ)^(q+2)*(P.x v:ℤ)+(P.c:ℤ)=(P.w:ℤ)*2^(M*v) := by
    exact_mod_cast P.affineX v
  have carry_eq (v : ℕ) :
      (2:ℤ)^J*(f v:ℤ)-(3:ℤ)^(q+2)*(P.x v:ℤ)=
        ((2:ℤ)^(A0+J)-P.w)*2^(M*v)+(P.c:ℤ)-12*2^J := by
    linear_combination exp_eq v-phase_eq v
  have bounds (v : ℕ) : 0 ≤ (2:ℤ)^J*(f v:ℤ)-(3:ℤ)^(q+2)*(P.x v:ℤ) ∧
      (2:ℤ)^J*(f v:ℤ)-(3:ℤ)^(q+2)*(P.x v:ℤ) ≤ (2:ℤ)^J*(3:ℤ)^(q+2) := by
    obtain ⟨len,cnt,contact⟩ := PreparedDebtConstructiveNow.actualWord_identity J (P.x v)
    have cc := WeightedCentreParetoSourceNow.word_carry
      (PreparedDebtConstructiveNow.actualWord J (P.x v))
    rw [len,cnt,P.countX v] at cc
    rw [cnt,P.countX v,P.contactX v] at contact
    let S0 := PreparedDebtConstructiveNow.S (PreparedDebtConstructiveNow.actualWord J (P.x v))
    have hs : S0 ≤ 2^J*3^(q+2) := calc
      _ ≤ S0+2^J := Nat.le_add_right _ _
      _ ≤ _ := cc
    have he : (2:ℤ)^J*(f v:ℤ)=(3:ℤ)^(q+2)*(P.x v:ℤ)+(S0:ℤ) := by
      exact_mod_cast contact.symm
    have hs' : (S0:ℤ) ≤ (2:ℤ)^J*(3:ℤ)^(q+2) := by exact_mod_cast hs
    have hz : (0:ℤ) ≤ (S0:ℤ) := by positivity
    constructor
    · linarith only [he,hz]
    · linarith only [he,hs']
  have hb : ∀ v : ℕ, 0 ≤ ((2:ℤ)^(A0+J)-P.w)*2^(M*v)+((P.c:ℤ)-12*2^J) ∧
      ((2:ℤ)^(A0+J)-P.w)*2^(M*v)+((P.c:ℤ)-12*2^J) ≤ (((2:ℕ)^J*(3:ℕ)^(q+2):ℕ):ℤ) := by
    intro v
    have h := bounds v
    rw [carry_eq] at h
    push_cast
    simpa only [add_sub_assoc] using h
  have he := bounded_coefficient ((2:ℤ)^(A0+J)-P.w) ((P.c:ℤ)-12*2^J)
      M ((2:ℕ)^J*3^(q+2)) hM hb
  have hw : P.w=2^(A0+J) := by
    have hh : (P.w:ℤ)=2^(A0+J) := by omega
    exact_mod_cast hh
  refine ⟨hw,?_⟩
  intro v
  have h := carry_eq v
  rw [he,zero_mul,zero_add] at h
  omega

/-- Exact endpoint expression for a physical exponential affine
seed. It eliminates evaluating actual prices along a succession of
grades. All equalities use the actual Phase affine identity. -/
theorem power_boundary (w T c P C rho X A Q : ℚ)
    (hP : 0<P) (_hrho : 0<rho) (hA : 0<A)
    (eq : P*X+c=P*(C/rho)+w*T) :
    A*X<Q ↔ w*T<c+P*(Q/A-C/rho) := by
  have hx : X=(w*T-c)/P+C/rho := by
    have h : X-C/rho=(w*T-c)/P := by
      apply (eq_div_iff (ne_of_gt hP)).2
      nlinarith only [eq]
    linarith only [h]
  rw [mul_comm A]
  have e : X<Q/A ↔ X*A<Q := lt_div_iff₀ hA
  have e' : (w*T-c)/P<Q/A-C/rho ↔
      w*T-c<(Q/A-C/rho)*P := div_lt_iff₀ hP
  rw [←e,hx]
  constructor
  · intro h
    have h' := e'.1 (by linarith only [h])
    linarith only [h']
  · intro h
    have h' := e'.2 (by linarith only [h])
    linarith only [h']

/-- On any supplied index the two valuation requirements collapse
to their maximum; the grade-lift theorem then gives one cylinder.
The clipping predicate can be a finite or infinite interval. -/
theorem clipped_raw {q J : ℕ} {f g : ℕ → ℕ}
    (P : WeightedCentrePhysicalPhaseRebaseNow.Phase q J f g)
    (a b r s l : ℕ) (upper : ℕ → Prop) (ha : a%3≠0) :
    ∃ j : ℕ, j<3^(max r s) ∧ ∀ v : ℕ,
      (l ≤ v ∧ upper v ∧ 3^r∣a*P.x v+b ∧ 3^s∣a*P.x v+b) ↔
      (l ≤ v ∧ upper v ∧ v%3^(max r s)=j) := by
  obtain ⟨j,hj,hjall⟩ :=
    WeightedCentreExactRawGradeNow.whole_raw_exact P a b (max r s) ha
  refine ⟨j,hj,?_⟩
  intro v
  have hr : (3:ℕ)^r∣3^(max r s) := by
    refine ⟨3^(max r s-r),?_⟩
    rw [←pow_add,show r+(max r s-r)=max r s by omega]
  have hs : (3:ℕ)^s∣3^(max r s) := by
    refine ⟨3^(max r s-s),?_⟩
    rw [←pow_add,show s+(max r s-s)=max r s by omega]
  constructor
  · rintro ⟨hl,hu,hdr,hds⟩
    have hd : 3^(max r s)∣a*P.x v+b := by
      rcases le_total r s with h|h
      · simpa only [max_eq_right h] using hds
      · simpa only [max_eq_left h] using hdr
    exact ⟨hl,hu,(hjall v).1 hd⟩
  · rintro ⟨hl,hu,hjv⟩
    have hd := (hjall v).2 hjv
    exact ⟨hl,hu,dvd_trans hr hd,dvd_trans hs hd⟩


/-- A downward-closed cash predicate with a first failure is exactly an
initial interval; the upper endpoint may be found without checking
each grade. The permanent leading case is handled separately. -/
theorem initial_interval (Pay : ℕ → Prop) (down : ∀ i j, i ≤ j → Pay j → Pay i)
    (fail : ∃ j, ¬Pay j) : ∃ h, ∀ v, Pay v ↔ v<h := by
  classical
  let h := Nat.find fail
  have hh : ¬Pay h := Nat.find_spec fail
  refine ⟨h,?_⟩
  intro v
  constructor
  · intro hp
    by_contra! bad
    exact hh (down h v bad hp)
  · intro hv
    by_contra! bad
    have hm : h ≤ v := Nat.find_min' fail bad
    omega

/-- Within a fixed centre, every active valuation class is nested in
the one having the smallest depth. This is the count reduction on a
piece between two sorted clipping endpoints. -/
theorem raw_union_min (depths : Finset ℕ) (h : depths.Nonempty) (Z : ℕ) :
    (∃ r∈depths, 3^r∣Z) ↔ 3^(depths.min' h)∣Z := by
  constructor
  · rintro ⟨r,hr,raw⟩
    have hm : depths.min' h ≤ r := Finset.min'_le _ _ hr
    have hd : (3:ℕ)^(depths.min' h)∣3^r := by
      refine ⟨3^(r-depths.min' h),?_⟩
      rw [←pow_add,show depths.min' h+(r-depths.min' h)=r by omega]
    exact dvd_trans hd raw
  · intro raw
    exact ⟨depths.min' h,Finset.min'_mem _ _,raw⟩

/-- Actual-grade count on a segment with a fixed nonempty set of active
clips, all at the same centre. The parameter s is a genuine grade
index start, not a residue sample. This is the local estimate that
can be summed over the at most 112 disjoint pieces per frozen seed. -/
theorem raw_union_count {q J : ℕ} {f g : ℕ → ℕ}
    (P : WeightedCentrePhysicalPhaseRebaseNow.Phase q J f g)
    (a b s N : ℕ) (ha : a%3≠0) (depths : Finset ℕ) (h : depths.Nonempty) :
    let R := depths.min' h
    let E := (Finset.range N).filter (fun v=>∃ r∈depths, 3^r∣a*P.x (s+v)+b)
    N/3^R ≤ E.card ∧ E.card ≤ N/3^R+1 := by
  classical
  dsimp only
  have he : (Finset.range N).filter (fun v=>∃ r∈depths, 3^r∣a*P.x (s+v)+b)=
      (Finset.range N).filter (fun v=>3^(depths.min' h)∣a*P.x (s+v)+b) := by
    ext v
    simp only [Finset.mem_filter,raw_union_min depths h]
  rw [he]
  exact WeightedCentreExactRawCountNow.raw_count_bounds P a b (depths.min' h) s N ha

#print axioms four_pair_iff
#print axioms cash_cut
#print axioms pure_constant_carry
#print axioms power_boundary
#print axioms clipped_raw
#print axioms raw_union_count
end CollatzConjecture.WeightedCentreClippedGradeNow
