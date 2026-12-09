import Mathlib

/-! Every-prefix marked-departure certificate and an actual-escape consumer.
Certificate and mechanism: kolpakovalexander. Independent input audits:
c-delort and the progress critic. Formalization and rational high-segment
consumer: GPT-6.1-Sol. The complementary high-mark family remains OPEN;
neither global Collatz obligation is claimed. All component proofs below
are rechecked together from source, with Mathlib as the sole import. -/

set_option autoImplicit false


-- BEGIN exact component MarkedDepartureCertificate, SHA256 d9308f9ca55622abced9d2d91ab0dda94eda60a850dd4eb7fb2b196a9dd0ec36

/-! Finite potential certificate for existing part lean-b24fc3b5c4d0.
Potential and mechanism: kolpakovalexander; independent input checks by
c-delort and the progress critic. GPT-6.1-Sol formalization.
The actual original-start prefix theorem is a separate consumer; this
finite table alone is not that theorem or a global Collatz proof. -/
namespace CollatzConjecture.MarkedOddDepartures
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def basePotential (r : Fin 27) : ℕ :=
  match r.val with
  | 2 => 3
  | 8 => 3
  | 11 => 3
  | 13 => 1
  | 17 => 8
  | 20 => 4
  | 22 => 1
  | 26 => 6
  | _ => 0

def potential (r : Fin 27) (j : Fin 3) : ℤ :=
  if j.val=1 then 2 else if j.val=2 then 5 else basePotential r

def Reachable (r : Fin 27) (j : Fin 3) : Prop :=
  (j.val=0 ∧ r.val%3≠0) ∨ (r.val=22 ∧ j.val=1) ∨ (r.val=20 ∧ j.val=2)

instance (r : Fin 27) (j : Fin 3) : Decidable (Reachable r j) := by
  unfold Reachable
  infer_instance

def nextFlag (r : Fin 27) (j : Fin 3) (e : ℕ) : Fin 3 :=
  if r.val=20 ∧ e=2 then 1 else if j.val=1 ∧ e=1 then 2 else 0

def inverseSmall : ℕ → ℕ
  | 1 => 14
  | 2 => 7
  | 3 => 17
  | _ => 0

def nextResidue (r : Fin 27) (e : ℕ) : Fin 27 :=
  ⟨((3*r.val+1)*inverseSmall e)%27,Nat.mod_lt _ (by decide)⟩

def completion (j : Fin 3) (e : ℕ) : ℕ := if j.val=2 ∧ e=2 then 1 else 0
def localB (r : Fin 27) (e : ℕ) : ℕ := if r.val%9=8 ∧ e≤2 then 1 else 0

theorem potential_bounds : ∀ (r : Fin 27) (j : Fin 3),
    0≤potential r j ∧ potential r j≤8 := by decide +kernel

theorem inverse_small_certificate : ∀ f : Fin 3,
    (inverseSmall (f.val+1)*2^(f.val+1))%27=1 := by decide +kernel

/-- Exactly the 20 reachable states times the three small valuations. -/
theorem sixty_case_certificate : ∀ (r : Fin 27) (j : Fin 3), Reachable r j →
    ∀ f : Fin 3,
      Reachable (nextResidue r (f.val+1)) (nextFlag r j (f.val+1)) ∧
      (8:ℤ)-5*(f.val+1 : ℕ) ≤
        potential (nextResidue r (f.val+1)) (nextFlag r j (f.val+1))-
          potential r j+completion j (f.val+1)+5*localB r (f.val+1) := by
  decide +kernel

theorem large_valuation_certificate (r r' : Fin 27) (j : Fin 3) (e : ℕ)
    (hu : r'.val%3≠0) (he : 4≤e) :
    Reachable r' (nextFlag r j e) ∧
      (8:ℤ)-5*e ≤ potential r' (nextFlag r j e)-potential r j+
        completion j e+5*localB r e := by
  have hn1 : e≠1 := by omega
  have hn2 : e≠2 := by omega
  have hf : nextFlag r j e=0 := by simp [nextFlag,hn1,hn2]
  have hA : completion j e=0 := by simp [completion,hn2]
  have hB : localB r e=0 := by simp [localB,show ¬e≤2 by omega]
  rw [hf,hA,hB]
  constructor
  · exact Or.inl ⟨rfl,hu⟩
  · obtain ⟨hlo,_⟩ := potential_bounds r' 0
    obtain ⟨_,hhi⟩ := potential_bounds r j
    omega

theorem step_certificate (r r' : Fin 27) (j : Fin 3) (e : ℕ)
    (hr : Reachable r j) (hu : r'.val%3≠0) (he : 1≤e)
    (hsmall : e≤3 → r'=nextResidue r e) :
    Reachable r' (nextFlag r j e) ∧
      (8:ℤ)-5*e ≤ potential r' (nextFlag r j e)-potential r j+
        completion j e+5*localB r e := by
  by_cases h3 : e≤3
  · let f : Fin 3 := ⟨e-1,by omega⟩
    have hfe : f.val+1=e := by dsimp [f];omega
    have h := sixty_case_certificate r j hr f
    simpa only [hfe,←hsmall h3] using h
  · exact large_valuation_certificate r r' j e hu (by omega)

/-- Exact rational block constant for the separate high-segment consumer. -/
theorem high_segment_block_certificate :
    1000*60001^200 ≤ 999*2^317*20000^200 := by decide +kernel

#print axioms potential_bounds
#print axioms inverse_small_certificate
#print axioms sixty_case_certificate
#print axioms large_valuation_certificate
#print axioms step_certificate
#print axioms high_segment_block_certificate
end CollatzConjecture.MarkedOddDepartures

-- END MarkedDepartureCertificate


-- BEGIN exact component MarkedDepartureActual, SHA256 4d3ba1f4ced4fd36ee36b021bbc24c46b90c1eb0e2aa900439e24fc4fe606651

/-! Actual odd segments and original-start charging for the marked-departure
certificate of kolpakovalexander. No distribution, return-time, or digit
independence hypothesis occurs. Exact odd endpoints retain the actual
Syracuse meaning of the exponents. -/
namespace CollatzConjecture.MarkedOddDepartures
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 100000

def residue (x : ℕ) : Fin 27 := ⟨x%27,Nat.mod_lt _ (by decide)⟩
def markA (x : ℕ) : Prop := x%1728=1721
def markB (x : ℕ) : Prop := x%72=17 ∨ x%72=35 ∨ x%72=71
instance (x : ℕ) : Decidable (markA x) := inferInstanceAs (Decidable (x%1728=1721))
instance (x : ℕ) : Decidable (markB x) := by unfold markB; infer_instance

structure ActualSegment (x e : ℕ → ℕ) (N : ℕ) : Prop where
  odd : ∀ i≤N, Odd (x i)
  unit_start : x 0%3≠0
  positive_exponent : ∀ i<N, 1≤e i
  step : ∀ i<N, 2^(e i)*x (i+1)=3*x i+1

def flag (x e : ℕ → ℕ) : ℕ → Fin 3
  | 0 => 0
  | i+1 => nextFlag (residue (x i)) (flag x e i) (e i)

def countA (x : ℕ → ℕ) (N : ℕ) : ℕ := ∑ i∈range N, if markA (x i) then 1 else 0
def countB (x : ℕ → ℕ) (N : ℕ) : ℕ := ∑ i∈range N, if markB (x i) then 1 else 0
def countC (x e : ℕ → ℕ) (N : ℕ) : ℕ := ∑ i∈range N, completion (flag x e i) (e i)
def totalExponent (e : ℕ → ℕ) (N : ℕ) : ℕ := ∑ i∈range N, e i

theorem step_unit (x y e : ℕ) (hs : 2^e*y=3*x+1) : y%3≠0 := by
  intro h
  have hd : 3∣y := Nat.dvd_of_mod_eq_zero h
  have hm : 3∣2^e*y := dvd_mul_of_dvd_right hd _
  rw [hs] at hm
  have : (3*x+1)%3=0 := Nat.mod_eq_zero_of_dvd hm
  omega

theorem small_step_residue (x y e : ℕ) (he : 1≤e) (h3 : e≤3)
    (hs : 2^e*y=3*x+1) : residue y=nextResidue (residue x) e := by
  apply Fin.ext
  change y%27=((3*(x%27)+1)*inverseSmall e)%27
  interval_cases e <;> norm_num [inverseSmall] at * <;> omega

theorem actual_localB (x y e : ℕ) (hy : Odd y) (he : 1≤e)
    (hs : 2^e*y=3*x+1) : localB (residue x) e = if markB x then 1 else 0 := by
  classical
  have hy2 : y%2=1 := Nat.odd_iff.mp hy
  have hequiv : ((x%27)%9=8 ∧ e≤2) ↔ markB x := by
    have hmod : (x%27)%9=x%9 := Nat.mod_mod_of_dvd x (by decide : 9∣27)
    rw [hmod]
    constructor
    · rintro ⟨hr,he2⟩
      interval_cases e <;> norm_num at hs <;> unfold markB <;> omega
    · intro hb
      have hr : x%9=8 := by unfold markB at hb; omega
      refine ⟨hr,?_⟩
      by_contra h
      have hd : 8∣2^e := by
        have hle : 3≤e := by omega
        exact (by norm_num : 8=2^3) ▸ Nat.pow_dvd_pow 2 hle
      have hmul : 8∣3*x+1 := hs ▸ dvd_mul_of_dvd_left hd y
      have hz := Nat.mod_eq_zero_of_dvd hmul
      unfold markB at hb
      omega
  simp only [localB,residue,hequiv]

theorem nextFlag_one (r : Fin 27) (j : Fin 3) (e : ℕ)
    (h : (nextFlag r j e).val=1) : r.val=20 ∧ e=2 := by
  unfold nextFlag at h
  split_ifs at h <;> simp_all

theorem nextFlag_two (r : Fin 27) (j : Fin 3) (e : ℕ)
    (h : (nextFlag r j e).val=2) : j.val=1 ∧ e=1 := by
  unfold nextFlag at h
  split_ifs at h <;> simp_all

theorem completion_first (x e : ℕ → ℕ) :
    completion (flag x e 0) (e 0)=0 ∧ completion (flag x e 1) (e 1)=0 := by
  constructor
  · simp [flag,completion]
  · have hn : (flag x e 1).val≠2 := by
      intro h
      have hh := nextFlag_two (residue (x 0)) (flag x e 0) (e 0) h
      simpa [flag] using hh.1
    simp [completion,hn]

private theorem markA_of_add_dvd (x : ℕ) (hd : 1728∣x+7) : markA x := by
  have hm := Nat.mod_eq_zero_of_dvd hd
  unfold markA
  omega

private theorem combine_three (a b c d : ℕ) (h1 : 4*b=3*a+1)
    (h2 : 2*c=3*b+1) (h3 : 4*d=3*c+1) : 32*d=27*a+29 := by omega

theorem completion_original_start (x e : ℕ → ℕ) (N i : ℕ)
    (H : ActualSegment x e N) (hi : i+2<N)
    (hc : completion (flag x e (i+2)) (e (i+2))=1) : markA (x i) := by
  have hc' : (flag x e (i+2)).val=2 ∧ e (i+2)=2 := by
    simpa [completion] using hc
  have h2 := nextFlag_two (residue (x (i+1))) (flag x e (i+1)) (e (i+1)) hc'.1
  have h1 := nextFlag_one (residue (x i)) (flag x e i) (e i) h2.1
  have hs0 := H.step i (by omega)
  have hs1 := H.step (i+1) (by omega)
  have hs2 := H.step (i+2) hi
  rw [h1.2] at hs0
  rw [h2.2] at hs1
  rw [hc'.2] at hs2
  have hres : x i%27=20 := h1.1
  norm_num at hs0 hs1 hs2
  have hindex : i+1+1=i+2 := by omega
  rw [hindex] at hs1
  have hcombined := combine_three _ _ _ _ hs0 hs1 hs2
  have h27 : 27∣x i+7 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod,hres]
  have h64top : 64∣32*(x (i+2+1)+5) := by
    obtain ⟨k,hk⟩ := H.odd (i+2+1) (by omega)
    refine ⟨k+3,?_⟩
    rw [hk]
    ring
  have heq : 32*(x (i+2+1)+5)=27*(x i+7) := by nlinarith only [hcombined]
  rw [heq] at h64top
  have h64 : 64∣x i+7 := (by decide : Nat.Coprime 64 27).dvd_of_dvd_mul_left h64top
  have hd := (by decide : Nat.Coprime 27 64).mul_dvd_of_dvd_of_dvd h27 h64
  exact markA_of_add_dvd _ hd

theorem actual_reachable (x e : ℕ → ℕ) (N : ℕ) (H : ActualSegment x e N) :
    ∀ i≤N, Reachable (residue (x i)) (flag x e i) := by
  intro i hi
  induction i with
  | zero =>
      apply Or.inl
      refine ⟨rfl,?_⟩
      change (x 0%27)%3≠0
      simpa [Nat.mod_mod_of_dvd _ (by decide : 3∣27)] using H.unit_start
  | succ i ih =>
      have hs := H.step i (by omega)
      have hu : (residue (x (i+1))).val%3≠0 := by
        simpa [residue,Nat.mod_mod_of_dvd _ (by decide : 3∣27)] using step_unit _ _ _ hs
      exact (step_certificate _ _ _ _ (ih (by omega)) hu (H.positive_exponent i (by omega))
        (fun h3 => small_step_residue _ _ _ (H.positive_exponent i (by omega)) h3 hs)).1

theorem completion_count_le_original (x e : ℕ → ℕ) (N : ℕ) (H : ActualSegment x e N) :
    countC x e N≤countA x N := by
  have hfirst := completion_first x e
  have haux : ∀ k, k+2≤N → countC x e (k+2)≤countA x k := by
    intro k
    induction k with
    | zero =>
        intro _
        simp [countC,countA,sum_range_succ,hfirst.1,hfirst.2]
    | succ k ih =>
        intro hk
        have hp := ih (by omega)
        have ht : completion (flag x e (k+2)) (e (k+2)) ≤ (if markA (x k) then 1 else 0) := by
          by_cases hc : completion (flag x e (k+2)) (e (k+2))=1
          · simp [completion_original_start x e N k H (by omega) hc,hc]
          · have hz : completion (flag x e (k+2)) (e (k+2))=0 := by
              unfold completion at *
              split_ifs at * <;> omega
            simp [hz]
        have hrC : countC x e (k+1+2)=countC x e (k+2)+completion (flag x e (k+2)) (e (k+2)) := by
          simp only [countC,sum_range_succ,show k+1+2=k+2+1 by omega]
        have hrA : countA x (k+1)=countA x k+(if markA (x k) then 1 else 0) := by
          simp only [countA,sum_range_succ]
        omega
  cases N with
  | zero => simp [countC,countA]
  | succ N =>
      cases N with
      | zero => simp [countC,countA,hfirst.1]
      | succ k =>
          have h := haux k (by omega)
          have ha : countA x k≤countA x (k+1+1) := by
            simp only [countA,sum_range_succ]
            omega
          exact h.trans ha

theorem potential_prefix (x e : ℕ → ℕ) (N : ℕ) (H : ActualSegment x e N) :
    ∀ n≤N, (8:ℤ)*n ≤ 5*(totalExponent e n:ℤ)+
      potential (residue (x n)) (flag x e n)-potential (residue (x 0)) 0+
      countC x e n+5*(countB x n:ℤ) := by
  intro n
  induction n with
  | zero => simp [totalExponent,countC,countB,flag]
  | succ n ih =>
      intro hn
      have hp := ih (by omega)
      have hs := H.step n (by omega)
      have he := H.positive_exponent n (by omega)
      have hu : (residue (x (n+1))).val%3≠0 := by
        simpa [residue,Nat.mod_mod_of_dvd _ (by decide : 3∣27)] using step_unit _ _ _ hs
      have ht := (step_certificate _ _ _ _ (actual_reachable x e N H n (by omega)) hu he
        (fun h3 => small_step_residue _ _ _ he h3 hs)).2
      rw [actual_localB _ _ _ (H.odd (n+1) (by omega)) he hs] at ht
      have hE : totalExponent e (n+1)=totalExponent e n+e n := by simp only [totalExponent,sum_range_succ]
      have hC : countC x e (n+1)=countC x e n+completion (flag x e n) (e n) := by simp only [countC,sum_range_succ]
      have hB : countB x (n+1)=countB x n+(if markB (x n) then 1 else 0) := by simp only [countB,sum_range_succ]
      rw [hE,hC,hB,flag]
      push_cast
      split_ifs at ht ⊢ <;> norm_num only [Nat.cast_one,Nat.cast_zero] at ht <;> linarith only [hp,ht]

/-- Pointwise for every exact actual odd prefix. Both residue marks are
counted at their ORIGINAL starts, including only dates strictly before N. -/
theorem actual_prefix_inequality (x e : ℕ → ℕ) (N : ℕ) (H : ActualSegment x e N) :
    8*N≤5*totalExponent e N+countA x N+5*countB x N+8 := by
  have hp := potential_prefix x e N H N le_rfl
  have hc := completion_count_le_original x e N H
  have hlo := (potential_bounds (residue (x 0)) 0).1
  have hhi := (potential_bounds (residue (x N)) (flag x e N)).2
  omega

#print axioms small_step_residue
#print axioms actual_localB
#print axioms completion_original_start
#print axioms actual_reachable
#print axioms completion_count_le_original
#print axioms actual_prefix_inequality
end CollatzConjecture.MarkedOddDepartures

-- END MarkedDepartureActual


-- BEGIN exact component MarkedDepartureHighSegments, SHA256 f6bcc16d60981e7f1e36d966da7bbf2f58204fa981fdb998890965d7f136ba35

/-! An explicit closing consumer: the complementary high-mark family
remains open. This is an exclusion of actual low-mark high segments,
not an assertion that all Collatz trajectories converge. -/
namespace CollatzConjecture.MarkedOddDepartures
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem high_segment_product (x e : ℕ → ℕ) (N : ℕ) (H : ActualSegment x e N)
    (hfloor : ∀ i<N, 20000≤x i) :
    20000^N*2^(totalExponent e N)*x N≤60001^N*x 0 := by
  have aux : ∀ n≤N, 20000^n*2^(totalExponent e n)*x n≤60001^n*x 0 := by
    intro n
    induction n with
    | zero => simp [totalExponent]
    | succ n ih =>
        intro hn
        have hp := ih (by omega)
        have hs := H.step n (by omega)
        have hf := hfloor n (by omega)
        have hlocal : 20000*(3*x n+1)≤60001*x n := by omega
        have hE : totalExponent e (n+1)=totalExponent e n+e n := by
          simp only [totalExponent,sum_range_succ]
        calc
          20000^(n+1)*2^(totalExponent e (n+1))*x (n+1) =
              (20000^n*2^(totalExponent e n))*(20000*(2^(e n)*x (n+1))) := by
                rw [hE,pow_add,pow_succ]; ring
          _ = (20000^n*2^(totalExponent e n))*(20000*(3*x n+1)) := by rw [hs]
          _ ≤ (20000^n*2^(totalExponent e n))*(60001*x n) := Nat.mul_le_mul_left _ hlocal
          _ = 60001*(20000^n*2^(totalExponent e n)*x n) := by ring
          _ ≤ 60001*(60001^n*x 0) := Nat.mul_le_mul_left _ hp
          _ = 60001^(n+1)*x 0 := by rw [pow_succ]; ring
  exact aux N le_rfl

private theorem bernoulli_integer (t : ℕ) : 999^t*(999+t)≤999*1000^t := by
  induction t with
  | zero => norm_num
  | succ t ih =>
      have hpower : 999^t≤1000^t := pow_le_pow_left' (by decide : (999:ℕ)≤1000) t
      rw [pow_succ,pow_succ]
      nlinarith

/-- The low-mark family is impossible once a high segment is long enough.
No cap on exponents or assumed distribution of parity digits occurs. -/
theorem no_low_marked_high_segment (x e : ℕ → ℕ) (t : ℕ)
    (H : ActualSegment x e (200*t))
    (hfloor : ∀ i<200*t, 20000≤x i)
    (hlong : 2000*x 0+1≤t) :
    ¬(countA x (200*t)+countB x (200*t)≤3*t) := by
  intro hmarks
  have hprefix := actual_prefix_inequality x e (200*t) H
  have hE : 317*t≤totalExponent e (200*t)+1 := by omega
  have hpow : 2^(317*t)≤2^(totalExponent e (200*t)+1) :=
    pow_le_pow_right' (by decide : 1≤(2:ℕ)) hE
  have hprod := high_segment_product x e (200*t) H hfloor
  let P := 2^(317*t)*20000^(200*t)
  let U := 60001^(200*t)
  have hP : P*x (200*t)≤2*U*x 0 := by
    calc
      P*x (200*t) ≤ (2^(totalExponent e (200*t)+1)*20000^(200*t))*x (200*t) := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpow)
      _ = 2*(20000^(200*t)*2^(totalExponent e (200*t))*x (200*t)) := by rw [pow_succ]; ring
      _ ≤ 2*(60001^(200*t)*x 0) := Nat.mul_le_mul_left 2 hprod
      _ = 2*U*x 0 := by dsimp [U]; ring
  have hblock : 1000^t*U≤999^t*P := by
    have hh := pow_le_pow_left' high_segment_block_certificate t
    simpa only [mul_pow,←pow_mul,mul_assoc,P,U] using hh
  have hcancel : P*(1000^t*x (200*t))≤P*(2*999^t*x 0) := by
    calc
      P*(1000^t*x (200*t)) = 1000^t*(P*x (200*t)) := by ring
      _ ≤ 1000^t*(2*U*x 0) := Nat.mul_le_mul_left _ hP
      _ = (1000^t*U)*(2*x 0) := by ring
      _ ≤ (999^t*P)*(2*x 0) := Nat.mul_le_mul_right _ hblock
      _ = P*(2*999^t*x 0) := by ring
  have hp : 0<P := by dsimp [P]; positivity
  have hend : 1000^t*x (200*t)≤2*999^t*x 0 := Nat.le_of_mul_le_mul_left hcancel hp
  have hx : 1≤x (200*t) := by
    have hh := Nat.odd_iff.mp (H.odd (200*t) le_rfl)
    omega
  have hsmall : 1000^t≤2*999^t*x 0 := by
    have hunit : 1000^t≤1000^t*x (200*t) := by
      simpa only [mul_one] using Nat.mul_le_mul_left (1000^t) hx
    exact hunit.trans hend
  have hbern := bernoulli_integer t
  have hb : 999^t*(999+t)≤999^t*(1998*x 0) := by
    nlinarith [Nat.mul_le_mul_left 999 hsmall]
  have hpos : 0<(999:ℕ)^t := by positivity
  have hc : 999+t≤1998*x 0 := Nat.le_of_mul_le_mul_left hb hpos
  omega

#print axioms high_segment_product
#print axioms no_low_marked_high_segment
end CollatzConjecture.MarkedOddDepartures

-- END MarkedDepartureHighSegments


-- BEGIN exact component MarkedDepartureOrbit, SHA256 f87dd8cee67aa6c8498f2fe4ea73821f40e97a556ef62d838f5bcb3e7f5186c8

namespace CollatzConjecture.MarkedOddDepartures
set_option maxHeartbeats 200000

/-- The actual accelerated Collatz map, with all powers of two removed. -/
def syracuseOddStep (x : ℕ) : ℕ := (3*x+1).divMaxPow 2
def syracuseGap (x : ℕ) : ℕ := padicValNat 2 (3*x+1)
def oddOrbit (x : ℕ) (i : ℕ) : ℕ := syracuseOddStep^[i] x
def orbitGap (x : ℕ) (i : ℕ) : ℕ := syracuseGap (oddOrbit x i)

theorem syracuseOddStep_odd (x : ℕ) : Odd (syracuseOddStep x) := by
  have hn : 3*x+1≠0 := by omega
  have hd := Nat.not_dvd_divMaxPow (by decide : 1<(2:ℕ)) hn
  apply Nat.odd_iff.mpr
  have hb : syracuseOddStep x%2<2 := Nat.mod_lt _ (by decide)
  have hh : syracuseOddStep x%2≠0 := by
    intro h
    exact hd (Nat.dvd_of_mod_eq_zero h)
  omega

theorem syracuse_exact_step (x : ℕ) :
    2^(syracuseGap x)*syracuseOddStep x=3*x+1 := by
  rw [syracuseGap,Nat.padicValNat_def]
  exact Nat.pow_multiplicity_mul_divMaxPow 2 (3*x+1)

theorem syracuseGap_positive (x : ℕ) (hx : Odd x) : 1 ≤ syracuseGap x := by
  by_contra h
  have hz : syracuseGap x=0 := by omega
  have hs := syracuse_exact_step x
  rw [hz] at hs
  norm_num only [pow_zero,one_mul] at hs
  have ho := Nat.odd_iff.mp (syracuseOddStep_odd x)
  have hx2 := Nat.odd_iff.mp hx
  omega

theorem oddOrbit_odd (x : ℕ) (hx : Odd x) (i : ℕ) : Odd (oddOrbit x i) := by
  cases i with
  | zero => exact hx
  | succ i =>
      simpa only [oddOrbit,Function.iterate_succ_apply'] using syracuseOddStep_odd (oddOrbit x i)

theorem oddOrbit_actual (x : ℕ) (hx : Odd x) (hu : x%3≠0) (N : ℕ) :
    ActualSegment (oddOrbit x) (orbitGap x) N := by
  refine ⟨fun i _ => oddOrbit_odd x hx i,hu,?_,?_⟩
  · intro i _
    exact syracuseGap_positive _ (oddOrbit_odd x hx i)
  · intro i _
    simpa only [orbitGap,oddOrbit,Function.iterate_succ_apply'] using syracuse_exact_step (oddOrbit x i)

/-- The prefix theorem on the actual map, with no supplied trajectory or
potential inequality among its hypotheses. -/
theorem actual_odd_orbit_prefix (x N : ℕ) (hx : Odd x) (hu : x%3≠0) :
    8*N≤5*totalExponent (orbitGap x) N+countA (oddOrbit x) N+5*countB (oddOrbit x) N+8 :=
  actual_prefix_inequality _ _ _ (oddOrbit_actual x hx hu N)

theorem actual_odd_orbit_marks (x t : ℕ) (hx : Odd x) (hu : x%3≠0)
    (hfloor : ∀ i<200*t, 20000≤oddOrbit x i) (hlong : 2000*x+1≤t) :
    3*t<countA (oddOrbit x) (200*t)+countB (oddOrbit x) (200*t) := by
  have h := no_low_marked_high_segment (oddOrbit x) (orbitGap x) t
    (oddOrbit_actual x hx hu (200*t)) hfloor hlong
  omega

/-- Every escaping actual odd orbit has a tail for which ALL sufficiently
long 200t-prefixes contain more than 3t original marked starts. The initial
value need not be coprime to three: the chosen tail begins after one step. -/
theorem escaping_orbit_marked_tails (x : ℕ) (hx : Odd x)
    (hescape : ∀ B : ℕ, ∃ K : ℕ, ∀ i≥K, B≤oddOrbit x i) :
    ∃ K : ℕ, ∀ t : ℕ, 2000*oddOrbit x K+1≤t →
      3*t<countA (oddOrbit (oddOrbit x K)) (200*t)+
        countB (oddOrbit (oddOrbit x K)) (200*t) := by
  obtain ⟨K,hK⟩ := hescape 20000
  refine ⟨K+1,?_⟩
  intro t ht
  have hu : oddOrbit x (K+1)%3≠0 := by
    simpa only [oddOrbit,Function.iterate_succ_apply'] using
      step_unit _ _ _ (syracuse_exact_step (oddOrbit x K))
  apply actual_odd_orbit_marks _ _ (oddOrbit_odd x hx (K+1)) hu _ ht
  intro i _
  change 20000 ≤ syracuseOddStep^[i] (syracuseOddStep^[K+1] x)
  rw [←Function.iterate_add_apply]
  exact hK (i+(K+1)) (by omega)

#print axioms oddOrbit_actual
#print axioms actual_odd_orbit_prefix
#print axioms actual_odd_orbit_marks
#print axioms escaping_orbit_marked_tails
end CollatzConjecture.MarkedOddDepartures

-- END MarkedDepartureOrbit
