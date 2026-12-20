import Collatz.Community.Ledger.PairedGapTransfer

/-!
# Ordinary H and J contacts for binary-sparse starts

The first shortcut stages on two explicit positive seeds have equal
endpoint and equal odd-count power. Translating by the corresponding
binary periods gives whole families of meetings. No rank hypotheses.
-/
namespace CollatzConjecture.PairedPositiveBasins
open PairedOrbitCover
open PairedGapTransfer (threshold wide)
set_option maxHeartbeats 9000000
set_option maxRecDepth 50000

variable {n u t a b : ℕ}

private theorem even (a u : ℕ) : shortcutStep^[a] (2^a*u) = u := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ',Nat.mul_assoc,Function.iterate_succ_apply,shortcutStep,
      ite_eq_left (by rw [Nat.even_iff]; omega),Nat.mul_div_cancel_left _ (by decide),ih]

/-- All integers congruent to one modulo 8192 satisfy the J test with
    the very same index n. The right price is strict. -/
theorem merge_J (u : ℕ) :
    shortcutStep^[80] (C (1+2^13*u)) = shortcutStep^[76] (B (1+2^13*u)) := by
  rw [show C (1+2^13*u)=C 1+2^80*u by unfold C; omega,
      show B (1+2^13*u)=B 1+2^76*u by unfold B; omega,
      shortcutIterate_add_pow,shortcutIterate_add_pow,
      show shortcutStep^[80] (C 1)=shortcutStep^[76] (B 1) by decide +kernel,
      show shortcutSlope 80 (C 1)=shortcutSlope 76 (B 1) by decide +kernel]

theorem J_one (u : ℕ) : Hit (C (1+2^13*u)) (threshold (1+2^13*u)) :=
  .inr ⟨_,by omega,wide (1+2^13*u) (by omega),80,76,merge_J u⟩

/-- Seed 279 permits a 238-bit rather than a 382-bit initial gap.
    Both translated endpoints are 1 + 3^119 * u. -/
theorem merge_H (u : ℕ) :
    shortcutStep^[238] (1+2^238*u)=shortcutStep^[260] (B (279+2^197*u)) := by
  rw [show B (279+2^197*u) = B 279+2^260*u by unfold B; omega,
      shortcutIterate_add_pow,shortcutIterate_add_pow,
      show shortcutStep^[238] 1=shortcutStep^[260] (B 279) by decide +kernel,
      show shortcutSlope 238 1=shortcutSlope 260 (B 279) by decide +kernel]

/-- A large separation between the first two nonzero binary digits pays
    H for any higher binary expansion, including arbitrary dyadic lifts. -/
theorem H_gap (a u : ℕ) :
    Hit (2^a*(1+2^238*u)) (2^a*(1+2^238*u)/2^40+1) := by
  by_cases z : u=0
  · exact .inl ⟨a,0,by rw [even,z]; simp⟩
  have e := Nat.mul_le_mul_right (1+2^238*u) (show 1 ≤ 2^a from Nat.two_pow_pos _)
  refine .inr ⟨279+2^197*u,by omega,by omega,238+a,260,?_⟩
  rw [Function.iterate_add_apply,even,merge_H]

#print axioms merge_J
#print axioms J_one
#print axioms merge_H
#print axioms H_gap
private def stop : ℕ → ℕ → Bool
  | 0, x => x==1
  | k+1, x => if x=1 then true else stop k (shortcutStep x)

private theorem stopped {k x : ℕ} (h : stop k x = true) :
    ∃ i, shortcutStep^[i] x = 1 := by
  induction k generalizing x with
  | zero => exact ⟨0,by simpa [stop] using h⟩
  | succ k ih =>
    by_cases z : x=1
    · exact ⟨0,z⟩
    rw [stop,ite_eq_right z] at h
    obtain ⟨i,p⟩ := ih h
    exact ⟨i+1,by rw [Function.iterate_succ_apply,p]⟩

private def seed (b : ℕ) : Bool := stop 1700 (1+2^b)
private def rightSeed (b : ℕ) : Bool := stop 1700 (C (1+2^b))

private theorem left_0 :
    (List.range 20).all (fun b => seed (0+b)) = true := by decide +kernel

private theorem left_20 :
    (List.range 20).all (fun b => seed (20+b)) = true := by decide +kernel

private theorem left_40 :
    (List.range 20).all (fun b => seed (40+b)) = true := by decide +kernel

private theorem left_60 :
    (List.range 20).all (fun b => seed (60+b)) = true := by decide +kernel

private theorem left_80 :
    (List.range 20).all (fun b => seed (80+b)) = true := by decide +kernel

private theorem left_100 :
    (List.range 20).all (fun b => seed (100+b)) = true := by decide +kernel

private theorem left_120 :
    (List.range 20).all (fun b => seed (120+b)) = true := by decide +kernel

private theorem left_140 :
    (List.range 20).all (fun b => seed (140+b)) = true := by decide +kernel

private theorem left_160 :
    (List.range 20).all (fun b => seed (160+b)) = true := by decide +kernel

private theorem left_180 :
    (List.range 20).all (fun b => seed (180+b)) = true := by decide +kernel

private theorem left_200 :
    (List.range 20).all (fun b => seed (200+b)) = true := by decide +kernel

private theorem left_220 :
    (List.range 18).all (fun b => seed (220+b)) = true := by decide +kernel

private theorem left_strip (b : ℕ) (hb : b < 238) : seed b = true := by
  by_cases next0 : b<20
  · have a := List.all_eq_true.mp left_0 (b-0) (List.mem_range.mpr (by omega))
    rwa [show 0+(b-0)=b by omega] at a
  by_cases next20 : b<40
  · have a := List.all_eq_true.mp left_20 (b-20) (List.mem_range.mpr (by omega))
    rwa [show 20+(b-20)=b by omega] at a
  by_cases next40 : b<60
  · have a := List.all_eq_true.mp left_40 (b-40) (List.mem_range.mpr (by omega))
    rwa [show 40+(b-40)=b by omega] at a
  by_cases next60 : b<80
  · have a := List.all_eq_true.mp left_60 (b-60) (List.mem_range.mpr (by omega))
    rwa [show 60+(b-60)=b by omega] at a
  by_cases next80 : b<100
  · have a := List.all_eq_true.mp left_80 (b-80) (List.mem_range.mpr (by omega))
    rwa [show 80+(b-80)=b by omega] at a
  by_cases next100 : b<120
  · have a := List.all_eq_true.mp left_100 (b-100) (List.mem_range.mpr (by omega))
    rwa [show 100+(b-100)=b by omega] at a
  by_cases next120 : b<140
  · have a := List.all_eq_true.mp left_120 (b-120) (List.mem_range.mpr (by omega))
    rwa [show 120+(b-120)=b by omega] at a
  by_cases next140 : b<160
  · have a := List.all_eq_true.mp left_140 (b-140) (List.mem_range.mpr (by omega))
    rwa [show 140+(b-140)=b by omega] at a
  by_cases next160 : b<180
  · have a := List.all_eq_true.mp left_160 (b-160) (List.mem_range.mpr (by omega))
    rwa [show 160+(b-160)=b by omega] at a
  by_cases next180 : b<200
  · have a := List.all_eq_true.mp left_180 (b-180) (List.mem_range.mpr (by omega))
    rwa [show 180+(b-180)=b by omega] at a
  by_cases next200 : b<220
  · have a := List.all_eq_true.mp left_200 (b-200) (List.mem_range.mpr (by omega))
    rwa [show 200+(b-200)=b by omega] at a
  · have a := List.all_eq_true.mp left_220 (b-220) (List.mem_range.mpr (by omega))
    rwa [show 220+(b-220)=b by omega] at a

private theorem right_strip :
    (List.range 13).all rightSeed = true := by decide +kernel

/-- Every positive integer with at most two nonzero binary digits pays H. -/
theorem H_two (a b : ℕ) : Hit (2^a*(1+2^b)) (2^a*(1+2^b)/2^40+1) := by
  by_cases g:b<238
  · have z : seed b = true := left_strip b g
    obtain ⟨i,p⟩ := stopped (k:=1700) (x:=1+2^b) z
    exact .inl ⟨i+a,0,by rw [Function.iterate_add_apply, even, p]; rfl⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 238≤b by omega)
  rw [pow_add]
  exact H_gap a (2^k)

/-- For odd inputs with two nonzero binary digits the J test holds too. -/
theorem J_two (b : ℕ) : Hit (C (1+2^b)) (threshold (1+2^b)) := by
  by_cases g:b<13
  · have z : rightSeed b = true := List.all_eq_true.mp right_strip b (List.mem_range.mpr g)
    obtain ⟨i,p⟩ := stopped (k:=1700) (x:=C (1+2^b)) z
    exact .inl ⟨i,0,p⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 13≤b by omega)
  rw [pow_add]
  exact J_one (2^k)

#print axioms H_two
#print axioms J_two

/-- Both ordinary tests hold on all two-digit odd inputs. Extra high
    digits are allowed as soon as the first gap reaches 238 bits. -/
theorem both (b u : ℕ) (gap : 238 ≤ b ∨ u=1) :
    Hit (1+2^b*u) ((1+2^b*u)/2^40+1) ∧
    Hit (C (1+2^b*u)) (threshold (1+2^b*u)) := by
  rcases gap with g | rfl
  · constructor
    · obtain ⟨k,h⟩ := Nat.exists_eq_add_of_le g
      rw [h,pow_add,Nat.mul_assoc]
      simpa using H_gap 0 (2^k*u)
    obtain ⟨k,h⟩ := Nat.exists_eq_add_of_le (show 13 ≤ b by omega)
    rw [h,pow_add,Nat.mul_assoc]
    exact J_one (2^k*u)
  simpa using And.intro (H_two 0 b) (J_two b)

#print axioms both
end CollatzConjecture.PairedPositiveBasins
