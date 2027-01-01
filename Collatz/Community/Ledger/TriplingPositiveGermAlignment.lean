import Collatz.Community.Ledger.TriplingPositiveGermTables
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Int.GCD

/-! Common parity prefixes and the aligned price obstruction for a positive upper-arm germ. -/

namespace CollatzConjecture.MixedAlignment
open Function TriplingMixedFork

/-- An integral signed specialization arriving at the singular point must
be negative and reach -1 using the halvings counted by its binary word. -/
theorem signed_hits {q : ℤ} (hq : q % 2 = 1) (j : ℕ) {p : TriplingMixedFork.State}
    {x : ℤ} (enc : p.bin=q*(x+1)) (hit : ((step q)^[j] p).bin=0) :
    x<0 ∧ MixedFreeProfiles.Hits (-x).toNat (halves q j p) := by
  induction j generalizing p x with
  | zero =>
    simp at hit
    have qnz : q≠0 := by omega
    rw [enc] at hit
    have base := (mul_eq_zero.mp hit).resolve_left qnz
    have : x = -1 := by omega
    subst x
    exact ⟨by decide,MixedFreeProfiles.Hits.one _⟩
  | succ j ih =>
    rw [iterate_succ_apply] at hit
    by_cases par : x%2=0
    · have hbin : p.bin%2 ≠ 0 := by rw [enc,Int.mul_emod,hq,Int.add_emod,par]; decide
      have twice : 2*(x/2)=x := by omega
      have next : (step q p).bin = q*(x/2+1) := by
        simp [step,hbin]
        rw [enc]
        have e : q*(x+1)+q=2*(q*(x/2+1)) := by linear_combination -q*twice
        rw [e]; omega
      obtain ⟨neg,h⟩ := ih next hit
      have negx : x<0 := by omega
      refine ⟨negx,?_⟩
      simp only [halves,ite_eq_right hbin,Nat.add_comm 1]
      apply MixedFreeProfiles.Hits.even (by omega)
      have half : (-x).toNat/2=(-(x/2)).toNat := by omega
      rw [half]; exact h
    · have xp : x%2=1 := by omega
      have hbin : p.bin%2=0 := by rw [enc,Int.mul_emod,hq,Int.add_emod,xp]; decide
      have twice : 2*((3*x+1)/2)=3*x+1 := by omega
      have next : (step q p).bin = q*((3*x+1)/2+1) := by
        simp [step,hbin]
        rw [enc]
        have e : 3*(q*(x+1))=2*(q*((3*x+1)/2+1)) := by linear_combination -q*twice
        rw [e]; omega
      obtain ⟨neg,h⟩ := ih next hit
      have negx : x<0 := by omega
      refine ⟨negx,?_⟩
      simp [halves,hbin]
      apply MixedFreeProfiles.Hits.odd (by omega)
      have nxt : (3*(-x).toNat-1)/2 = (-((3*x+1)/2)).toNat := by omega
      rw [nxt]; exact h

private theorem next_integral (q : ℤ) (p : TriplingMixedFork.State)
    (h : MixedPositiveShadow.ThreeIntegral (p.ter-1)) :
    MixedPositiveShadow.ThreeIntegral ((step q p).ter-1) := by
  obtain ⟨a,b,unit,he⟩ := h
  have two : ¬3 ∣ 2*b := by
    intro hd
    exact ((Nat.Prime.dvd_mul (by decide : Nat.Prime 3)).mp hd).elim (by decide) unit
  by_cases par : p.bin%2=0
  · refine ⟨3*a+(b:ℤ),2*b,two,?_⟩; simp [step,par]; linarith only [he]
  · refine ⟨a,2*b,two,?_⟩; simp [step,par]; linarith only [he]

private theorem iter_integral (q : ℤ) (p : TriplingMixedFork.State) (l : ℕ)
    (h : MixedPositiveShadow.ThreeIntegral (p.ter-1)) :
    MixedPositiveShadow.ThreeIntegral (((step q)^[l] p).ter-1) := by
  induction l with
  | zero => exact h
  | succ l ih => rw [iterate_succ_apply']; exact next_integral q _ ih

private theorem below_one {q : ℤ} (pos : 0<q) (j : ℕ) {p : TriplingMixedFork.State}
    (hit : ((step q)^[j] p).bin=0) : p.bin<q := by
  induction j generalizing p with
  | zero => change p.bin=0 at hit; omega
  | succ j ih =>
    rw [iterate_succ_apply] at hit
    have low := ih hit
    by_contra! h
    unfold step at low
    split at low <;> simp only at low <;> omega

/-- Alignment of a mixed-coordinate meeting with the integer orbit and
negative integral phase used by the finite checker. No search bounds or
assumptions on the lengths of the ordinary words are needed. -/
theorem aligned {q : ℤ} (hq : q%2=1) (qp : 0<q) {s y : TriplingMixedFork.State}
    {N r j k : ℕ} (hN : 0<N) (bin : s.bin=0) (ter : s.ter=(N:ℚ)+1)
    (slope : s.slope=1) (unit : MixedPositiveShadow.ThreeIntegral (y.ter-1))
    (join : (step q)^[j] ((scale 2)^[r] s) = (step q)^[j+k] y) :
    ∃ m e : ℕ, y.ter=(m:ℚ)+1 ∧ 0<m ∧
      let S := MixedFreeProfiles.orbit k ⟨m,1,1⟩
      (N+1)*2^r ≤ S.z+1 ∧ S.z < (N+1)*2^r*3^e ∧
      MixedFreeProfiles.Hits ((N+1)*2^r*3^e - S.z) e ∧
      y.slope*S.b = (S.a:ℚ)*2^r*3^e ∧
      m*S.b < (N+1)*2^r*S.a*3^e := by
  obtain ⟨m,hm,mp,_⟩ := fork_shadow bin ter hN unit join
  have ter0 : y.ter=(m:ℚ)+1 := by linarith only [hm]
  have cuts (l : ℕ) (hl : l≤k) :
      ∃ m : ℕ, ((step q)^[l] y).ter=(m:ℚ)+1 ∧
        2^r*(N+1)-1 ≤ MixedPositiveShadow.T^[k-l] m := by
    have meet : (step q)^[j] ((scale 2)^[r] s) =
        (step q)^[j+(k-l)] ((step q)^[l] y) := by
      rw [←iterate_add_apply,show j+(k-l)+l=j+k by omega]
      exact join
    obtain ⟨v,hv,_,height⟩ := fork_shadow bin ter hN (iter_integral q y l unit) meet
    exact ⟨v,by linarith only [hv],height⟩
  let S := MixedFreeProfiles.orbit k ⟨m,1,1⟩
  let x := (step q)^[k] y
  let e := halves q j x
  have allInts (l : ℕ) (hl : l≤k) := (cuts l hl).imp (fun _ a => a.1)
  obtain ⟨sx,px⟩ := positive_prefix q k y ⟨m,1,1⟩ ter0 (show 0<1 by decide) (show 0<1 by decide) allInts
  change x.ter=(S.z:ℚ)+1 at sx
  change x.slope*S.a*(1:ℕ)=y.slope*S.b*(1:ℕ) at px
  norm_num at px
  have fin : (step q)^[j] ((scale 2)^[r] s) = (step q)^[j] x := by
    simpa [x,iterate_add_apply] using join
  obtain ⟨zero,coh,sc⟩ := seed_scale q (N+1) r j bin (by simpa using ter) slope hq
  rw [fin] at zero coh sc
  have count := end_slope q j x
  change ((step q)^[j] x).slope*2^j*3^e=x.slope*3^j at count
  rw [sc] at count
  have rate : x.slope = (2:ℚ)^r * 3^e := by
    apply mul_right_cancel₀ (by positivity : (3:ℚ)^j ≠ 0)
    linear_combination -count
  have physical := (coherent_iter q (N+1) j x hq).mp coh
  unfold coherent at physical
  rw [sx,rate] at physical
  let t : ℤ := S.z-((N+1)*2^r*3^e : ℕ)
  have coord : x.bin=q*(t+1) := by
    exact_mod_cast (show (x.bin:ℚ)=(q:ℚ)*((t:ℚ)+1) by
      dsimp [t]; push_cast at physical ⊢; linear_combination physical)
  obtain ⟨neg,hits⟩ := signed_hits hq j coord zero
  have lt : S.z < (N+1)*2^r*3^e := by
    change (S.z:ℤ)-(((N+1)*2^r*3^e:ℕ):ℤ)<0 at neg
    omega
  obtain ⟨v,vx,high⟩ := cuts k (le_refl _)
  change x.ter=(v:ℚ)+1 at vx
  have ev : v=S.z := by exact_mod_cast (show (v:ℚ)=(S.z:ℚ) by linarith only [vx,sx])
  rw [ev] at high; simp only [Nat.sub_self,iterate_zero_apply] at high
  have initial : (y.bin:ℚ)=(q:ℚ)*(y.ter-(N+1:ℕ)*y.slope) := by
    have c := (coherent_iter q (N+1) k y hq).mp (show coherent q (N+1) x by
      exact (coherent_iter q (N+1) j x hq).mp coh)
    exact c
  have yz : ((step q)^[j+k] y).bin=0 := by simpa [iterate_add_apply,x] using zero
  have less := below_one qp _ yz
  have raw : (m:ℚ) < ((N+1:ℕ):ℚ)*y.slope := by
    have qpos : (0:ℚ)<q := by exact_mod_cast qp
    apply (mul_lt_mul_iff_right₀ qpos).mp
    rw [ter0] at initial
    have : (y.bin:ℚ)<q := by exact_mod_cast less
    linarith only [this,initial]
  have posB : ∀ k (st : MixedFreeProfiles.State), 0<st.b → 0<(MixedFreeProfiles.orbit k st).b := by
    intro k; induction k with
    | zero => exact fun _ h => h
    | succ k ih => intro st h; apply ih; unfold MixedFreeProfiles.advance; split <;> simp_all
  have sb : (0:ℚ)<S.b := by exact_mod_cast posB k ⟨m,1,1⟩ (show 0<1 by decide)
  have pr : y.slope*S.b = (S.a:ℚ)*2^r*3^e := by rw [←px,rate]; ring
  have size : m*S.b < (N+1)*2^r*S.a*3^e := by
    have v := mul_lt_mul_of_pos_right raw sb
    have e' : (m:ℚ)*S.b < ((N+1:ℕ):ℚ)*2^r*S.a*3^e := by
      calc (m:ℚ)*S.b < (N+1:ℕ)*y.slope*S.b := v
           _ = _ := by rw [mul_assoc,pr]; ring
    exact_mod_cast e'
  refine ⟨m,e,ter0,mp,?_,lt,?_,pr,size⟩
  · change (N+1)*2^r≤S.z+1
    rw [Nat.mul_comm]; omega
  · have ht : -t = (((N+1)*2^r*3^e-S.z:ℕ):ℤ) := by
      rw [Nat.cast_sub (le_of_lt lt)]
      change -((S.z:ℤ)-(((N+1)*2^r*3^e:ℕ):ℤ))=_; omega
    rw [ht,Int.toNat_natCast] at hits; exact hits

/-- The unified relaxed price test for an endpoint with integral ternary
value m. Its cap dominates the forward-gate, reverse-gate and interval tests;
at equal slopes the parent budget is tested at the shadow input. -/
def RawPay (P : MixedFreeProfiles.Profile) (m : ℕ) (slope : ℚ) : Prop :=
  (MixedFreeProfiles.rate P:ℚ)*slope ≤ (P.numerator:ℚ)*(MixedFreeProfiles.cap m:ℚ) ∧
  ((MixedFreeProfiles.rate P:ℚ)*slope < (P.numerator:ℚ)*(MixedFreeProfiles.cap m:ℚ) ∨
    MixedFreeProfiles.constantOK P m=true)

/-- A priced endpoint whose ordinary orbit meets the fork-scaled mixed seed
cannot have a nonnegative difference in clocks. This is a direct consequence
of the four kernel-checked finite tables. -/
theorem no_pay_aligned_of {P : MixedFreeProfiles.Profile} (exclude : ∀ m k r e : ℕ,
    let S := MixedFreeProfiles.orbit k ⟨m,1,1⟩
    m*S.b < P.height*2^r*S.a*3^e → ¬MixedFreeProfiles.Possible P m S (2^r) e (3^e))
    {q : ℤ} (hq : q%2=1) (qp : 0<q) {s y : TriplingMixedFork.State}
    {N r j k m : ℕ} (hN : 0<N) (height : P.height=N+1)
    (bin : s.bin=0) (ter : s.ter=(N:ℚ)+1) (slope : s.slope=1)
    (int : y.ter=(m:ℚ)+1)
    (join : (step q)^[j] ((scale 2)^[r] s) = (step q)^[j+k] y) :
    ¬ RawPay P m y.slope := by
  intro pay
  have unit : MixedPositiveShadow.ThreeIntegral (y.ter-1) :=
    ⟨(m:ℤ),1,by decide,by simp [int]⟩
  obtain ⟨v,e,me,_,high,less,phase,coeff,size⟩ := aligned hq qp hN bin ter slope unit join
  have vm : v=m := by exact_mod_cast (show (v:ℚ)=(m:ℚ) by linarith only [int,me])
  subst v
  let S := MixedFreeProfiles.orbit k ⟨m,1,1⟩
  change y.slope*S.b=(S.a:ℚ)*2^r*3^e at coeff
  rw [←height] at high less phase size
  apply exclude m k r e size
  refine ⟨high,?_,?_,less,phase⟩
  · have ineq := mul_le_mul_of_nonneg_right pay.1 (Nat.cast_nonneg S.b (α:=ℚ))
    have conv : (MixedFreeProfiles.rate P:ℚ)*2^r*S.a*3^e ≤
        (P.numerator:ℚ)*(MixedFreeProfiles.cap m:ℚ)*S.b := by
      calc
        _ = MixedFreeProfiles.rate P*(y.slope*S.b) := by rw [coeff]; ring
        _ ≤ _ := by linarith only [ineq]
    exact_mod_cast conv
  · obtain strict | test := pay.2
    · left
      have positive (n : ℕ) (st : MixedFreeProfiles.State) (b : 0<st.b) :
          0<(MixedFreeProfiles.orbit n st).b := by
        induction n generalizing st with
        | zero => exact b
        | succ n ih => apply ih; unfold MixedFreeProfiles.advance; split <;> simp_all
      have sb : (0:ℚ)<S.b := by exact_mod_cast positive k ⟨m,1,1⟩ (show 0<1 by decide)
      have ineq := mul_lt_mul_of_pos_right strict sb
      have conv : (MixedFreeProfiles.rate P:ℚ)*2^r*S.a*3^e <
          (P.numerator:ℚ)*(MixedFreeProfiles.cap m:ℚ)*S.b := by
        calc
          _ = MixedFreeProfiles.rate P*(y.slope*S.b) := by rw [coeff]; ring
          _ < _ := by linarith only [ineq]
      exact_mod_cast conv
    · exact Or.inr test

/-- Necessary tests for a real affordable endpoint when the ternary
specialization may initially be a nonintegral dyadic rational. -/
def Offered (P : MixedFreeProfiles.Profile) (y : TriplingMixedFork.State) : Prop :=
  MixedPositiveShadow.ThreeIntegral (y.ter-1) ∧
  (P.denominator:ℚ)*y.slope ≤ 9*(P.numerator:ℚ) ∧
  ∀ m : ℕ, y.ter=(m:ℚ)+1 → RawPay P m y.slope

theorem all_odd_bin {q : ℤ} {p : TriplingMixedFork.State} (i : ℕ)
    (none : halves q i p=0) (hit : ((step q)^[i] p).bin=0) : p.bin=0 := by
  induction i generalizing p with
  | zero => exact hit
  | succ i ih =>
    rw [iterate_succ_apply] at hit
    unfold halves at none
    split at none
    · rename_i par
      have n := ih (p:=step q p) (by omega) hit
      simp [step,par] at n
      omega
    · omega

/-- A raw-price test together with the universal 128 charge and ternary
admission required for a reverse gate. The forward/interval alternative
dominates both of those prices. -/
def OfferedRank (P : MixedFreeProfiles.Profile) (y : TriplingMixedFork.State) : Prop :=
  Offered P y ∧
  ((P.denominator:ℚ)*y.slope ≤ P.numerator ∨
    (MixedPositiveShadow.ThreeIntegral ((y.ter-9)/81) ∧
     (y.bin=0 → 152*(P.denominator:ℚ)*y.slope ≤ 9*P.numerator)))

end CollatzConjecture.MixedAlignment

namespace CollatzConjecture.MixedPositiveShadow

/-- A dyadic separation of ternary-integral offsets excludes a nonzero inverse-odd height. -/
theorem ternary_height_zero {y : ℚ} {q b : ℤ} {h l r d H : ℕ}
    (unit : ThreeIntegral (y-1)) (qn : q ≠ 0)
    (diff : (2:ℚ)^l*((q:ℚ)*y-b)=(q:ℚ)*H*2^r*3^l*3^d)
    (anchor : (3:ℤ)^h*b = -q*(2:ℤ)^h) : h=0 := by
  obtain ⟨a,n,hn,hw⟩ := unit
  let A : ℤ := H*(2:ℤ)^r*3^l*3^d
  have move : (2:ℚ)^l*((q:ℚ)*y-b)=(q:ℚ)*A := by
    dsimp [A]; push_cast; linear_combination diff
  have clearD : (q:ℚ)*((2:ℚ)^l*((a:ℚ)+n)-n*A)=(2:ℚ)^l*n*b := by
    linear_combination (n:ℚ)*move - (q:ℚ)*(2:ℚ)^l*hw
  have anchor' : (3:ℚ)^h*b = -(q:ℚ)*(2:ℚ)^h := by exact_mod_cast anchor
  have zn : (q:ℚ) ≠ 0 := by exact_mod_cast qn
  have eq : (3:ℚ)^h*((2:ℚ)^l*((a:ℚ)+n)-n*A) = -((2:ℚ)^l*n*2^h) := by
    apply mul_left_cancel₀ zn
    linear_combination (3:ℚ)^h*clearD + (2:ℚ)^l*(n:ℚ)*anchor'
  have ei : (3:ℤ)^h*(2^l*(a+n)-(n:ℤ)*A) = -(2^l*(n:ℤ)*2^h) := by exact_mod_cast eq
  cases h with
  | zero => rfl
  | succ h =>
    exfalso
    have div : (3:ℤ) ∣ 2^l*(n:ℤ)*2^(h+1) := by
      refine ⟨-(3^h*(2^l*(a+n)-(n:ℤ)*A)),?_⟩
      rw [pow_succ (3:ℤ)] at ei
      linear_combination ei
    have nd : (3:ℕ) ∣ 2^l*n*2^(h+1) := by exact_mod_cast div
    have p : Nat.Prime 3 := by decide
    have free (k : ℕ) : ¬ 3 ∣ 2^k := fun t => (by decide : ¬3 ∣ 2) (p.dvd_of_dvd_pow t)
    have tmp := (p.dvd_mul.mp nd).resolve_right (free (h+1))
    exact hn ((p.dvd_mul.mp tmp).resolve_left (free l))

/-- Ternary admission at a reverse gate gives a residue test after clearing a
power-of-two denominator at the shadow input. -/
theorem reverse_mod_eighty_one {y : ℚ} {A d l : ℕ} (unit : ThreeIntegral ((y-9)/81))
    (eq : (2:ℚ)^l*(y+d)=A) : A%81=((9+d)*2^l)%81 := by
  obtain ⟨a,n,hn,hw⟩ := unit
  have relation : (n:ℚ)*(A-(9+d)*(2:ℚ)^l)=81*(2^l*(a:ℚ)) := by
    linear_combination (81:ℚ)*2^l*hw - (n:ℚ)*eq
  have rel : (n:ℤ)*((A:ℤ)-(9+d)*(2:ℤ)^l)=81*(2^l*a) := by exact_mod_cast relation
  have res : (81:ℤ) ∣ (n:ℤ)*(A-(9+d)*2^l) := ⟨_,rel⟩
  have co : Nat.Coprime 81 n := by
    change Nat.Coprime (3^4) n
    exact ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr hn).pow_left 4
  have gc : Int.gcd 81 (n:ℤ)=1 := by exact co
  have dvd := Int.dvd_of_dvd_mul_right_of_gcd_one res gc
  obtain ⟨j,hj⟩ := dvd
  have cong : (A:ℤ)%81=((9+d)*(2:ℤ)^l)%81 := by omega
  exact_mod_cast cong

end CollatzConjecture.MixedPositiveShadow
