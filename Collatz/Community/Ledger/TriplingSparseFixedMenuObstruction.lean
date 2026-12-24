import Collatz.Community.Ledger.TriplingMersenneSupport
import Collatz.Community.Ledger.TriplingMixedIntegerCheckpoint
import Collatz.Community.Ledger.TriplingFixedHeightSparse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Order.Archimedean.Basic



/-!
# Rigidity of the first gate after the extra even step

At the fixed-height mixed point the two forward roots are a rational 3-adic
unit and −1 dyadically. Every legal inverse word with an affordable virtual
gate must exactly reverse the entire forward word.
-/

namespace CollatzConjecture.TriplingPostEvenRigidity

open Function TriplingMixedIntegerCheckpoint

def postRoot (N s : ℕ) : ℚ :=
  oddPrefix (N+1+s) ((68+(2/3:ℚ)^N)/3-1)

def postSlope (N s : ℕ) (w : List Letter) : ℚ :=
  slope w*(3/2:ℚ)^(N+1+s)/3

theorem signed_rational_bounds (w : List Letter) (x : ℚ) (hx : 1≤x) :
    1 ≤ -run w (-x) ∧ -run w (-x) ≤ 2^(doubles w)*x := by
  induction w generalizing x with
  | nil => simp [run,doubles,hx]
  | cons c w ih =>
    cases c with
    | D =>
      obtain ⟨lo,hi⟩ := ih (2*x) (by linarith)
      simp only [run, show 2*(-x)=-(2*x) by ring]
      exact ⟨lo,by simpa [doubles,pow_succ,mul_assoc] using hi⟩
    | I =>
      obtain ⟨lo,hi⟩ := ih ((2*x+1)/3) (by linarith)
      simp only [run,doubles,show (2*(-x)-1)/3=-((2*x+1)/3) by ring]
      exact ⟨lo, hi.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))⟩

theorem run_tower (k : ℕ) (x : ℚ) :
    run (List.replicate k .I) x = (2/3:ℚ)^k*(x+1)-1 := by
  induction k generalizing x with
  | zero => simp [run]
  | succ k ih => rw [List.replicate_succ]; simp only [run,ih,pow_succ]; ring

private theorem no_double {w : List Letter} (h : doubles w=0) :
    w=List.replicate w.length .I := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    cases c with
    | D => simp [doubles] at h
    | I => simpa only [List.length_cons,List.replicate_succ,List.cons.injEq,true_and] using ih h

private theorem one_double {w : List Letter} (h : doubles w=1) :
    ∃ p q : ℕ, w=List.replicate p .I ++ .D :: List.replicate q .I := by
  induction w with
  | nil => contradiction
  | cons c w ih =>
    cases c with
    | D =>
      have hz : doubles w=0 := by simpa [doubles] using h
      exact ⟨0,w.length,by simpa using no_double hz⟩
    | I =>
      obtain ⟨p,q,rfl⟩ := ih h
      exact ⟨p+1,q,by simp [List.replicate_succ]⟩

theorem post_checkpoint {N s : ℕ} (w : List Letter) (eqLen : w.length=N+1+s) :
    run w (postRoot N s) =
      3^(doubles w)*((68+(2/3:ℚ)^N)/3)+run w (-1) := by
  unfold postRoot
  rw [← eqLen,checkpoint]
  ring

theorem post_bounded_rigid {N s : ℕ} (pN : 0<N) (w : List Letter)
    (eqLen : w.length=N+1+s) (y : ℕ) (hy : y≤152)
    (endpoint : run w (postRoot N s) = (y:ℚ)) :
    y=67 ∧ w=List.replicate s .I ++ .D :: List.replicate N .I := by
  obtain ⟨bl,br⟩ := signed_rational_bounds w 1 (by norm_num)
  simp only [mul_one] at br
  have cp := post_checkpoint w eqLen
  rw [endpoint] at cp
  have pos : 0<(2/3:ℚ)^N := by positivity
  have small : (2/3:ℚ)^N<1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hd : doubles w=1 := by
    by_cases z : doubles w=0
    · rw [z] at cp br
      norm_num at cp br
      have p : (21:ℚ)<y := by linarith
      have q : (y:ℚ)<22 := by linarith
      have p' : 21<y := by exact_mod_cast p
      have q' : y<22 := by exact_mod_cast q
      omega
    · by_contra odd
      have hh : 2≤doubles w := by omega
      have a : (9:ℚ)≤3^(doubles w) := by
        exact_mod_cast (show 3^2≤3^(doubles w) from Nat.pow_le_pow_right (by decide) hh)
      have b : (2:ℚ)^(doubles w)≤3^(doubles w) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      have c : 0≤(3:ℚ)^(doubles w)*(2/3)^N := by positivity
      have d : (y:ℚ)≤152 := by exact_mod_cast hy
      nlinarith
  rw [hd] at cp br
  norm_num at cp br
  have lo : (66:ℚ)<y := by linarith
  have hi : (y:ℚ)<68 := by linarith
  have ieq : y=67 := by
    have lo' : 66<y := by exact_mod_cast lo
    have hi' : y<68 := by exact_mod_cast hi
    omega
  refine ⟨ieq,?_⟩
  obtain ⟨p,q,eq⟩ := one_double hd
  rw [eq,run_append,run_tower] at cp
  simp only [show (-1:ℚ)+1=0 by norm_num,mul_zero,zero_sub,run,run_tower] at cp
  rw [ieq] at cp
  have same : (2/3:ℚ)^q=(2/3:ℚ)^N := by norm_num at cp; linarith
  have qeq := pow_right_injective₀ (by norm_num : (0:ℚ)<2/3) (by norm_num : (2/3:ℚ)≠1) same
  subst q
  rw [eq,List.length_append] at eqLen
  simp only [List.length_cons,List.length_replicate] at eqLen
  have : p=s := by omega
  simpa [this] using eq

theorem exact_return (N s : ℕ) (u : ℚ) :
    run ((List.replicate s .I ++ .D :: List.replicate N .I) ++ [.D,.I])
      (oddPrefix s (oddPrefix N ((3*u+1)/4)/2)) = u := by
  have cancel (i : ℕ) (x : ℚ) : run (List.replicate i .I) (oddPrefix i x)=x := by
    rw [run_tower,oddPrefix]
    have product : (2/3:ℚ)^i * (3/2)^i=1 := by rw [←mul_pow]; norm_num
    linear_combination (x+1)*product
  rw [run_append,run_append,cancel]
  simp only [run,show 2*(oddPrefix N ((3*u+1)/4)/2)=oddPrefix N ((3*u+1)/4) by ring,cancel]
  ring

private theorem int_of_ternary {x : ℚ} {k : ℕ} {z : ℤ}
    (h : (3:ℚ)^k * x = z) (allowed : Integral3 x) : ∃ v : ℤ, x = v := by
  obtain ⟨a,b,hb,e⟩ := allowed
  have eq : (z:ℚ)*b = 3^k*a := by
    linear_combination (3:ℚ)^k*e - (b:ℚ)*h
  have eqZ : z*(b:ℤ)=(3:ℤ)^k*a := by exact_mod_cast eq
  have hb' : ¬3∣b := by simpa [Nat.dvd_iff_mod_eq_zero] using hb
  have co : Nat.Coprime (3^k) b :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hb').pow_left _
  have dv : (3:ℤ)^k ∣ z := by
    apply Int.dvd_of_dvd_mul_right_of_gcd_one (show (3:ℤ)^k∣(b:ℤ)*z from
      ⟨a,by rw [mul_comm _ z,eqZ]⟩)
    simpa [Int.gcd,Int.natAbs_pow] using co
  obtain ⟨v,hv⟩ := dv
  have eqv : (z:ℚ) = 3^k*(v:ℚ) := by exact_mod_cast hv
  exact ⟨v,mul_left_cancel₀ (by positivity : (3:ℚ)^k ≠ 0) (h.trans eqv)⟩

private theorem integral_run (w : List Letter) {x : ℚ} {k : ℕ} {z : ℤ}
    (h : (3:ℚ)^k * 2^w.length*x = z) (hx : Integral3 x) (ok : Legal w x) :
    ∃ v : ℤ, run w x=v := by
  induction w generalizing x k z with
  | nil => exact int_of_ternary (x:=x) (by simpa using h) hx
  | cons c w ih =>
    cases c with
    | D =>
      apply ih (k:=k) (z:=z) _ ok.1 ok.2
      simpa only [List.length_cons,pow_succ,mul_assoc] using h
    | I =>
      apply ih (k:=k+1) (z:=z-3^k*2^w.length) _ ok.1 ok.2
      simp only [List.length_cons,pow_succ] at h
      push_cast
      rw [pow_succ]
      linear_combination h

theorem post_even_integral (N s : ℕ) (w : List Letter) (hlen : w.length=N+1+s)
    (ok : Legal w (oddPrefix (N+1+s) ((68+(2/3:ℚ)^N)/3-1))) :
    ∃ z : ℤ, run w (oddPrefix (N+1+s) ((68+(2/3:ℚ)^N)/3-1)) = z := by
  let e := N+1+s
  let x := oddPrefix e ((68+(2/3:ℚ)^N)/3-1)
  let z : ℤ := 68*3^(N+s) + 2^N*3^s - 2^e
  have eq : (2:ℚ)^e*x = z := by
    dsimp only [x,oddPrefix,z,e]
    push_cast
    rw [show N+1+s = (N+s)+1 by omega, div_pow, div_pow, pow_succ (3:ℚ),
      pow_add (3:ℚ) N s]
    field_simp
    ring
  have hx : Integral3 x := by
    refine ⟨z,2^e,?_,?_⟩
    · have h : ¬(3:ℕ)∣2^e := fun d => (by decide : ¬(3:ℕ)∣2)
          (Nat.prime_three.dvd_of_dvd_pow d)
      exact fun hz => h (Nat.dvd_of_mod_eq_zero hz)
    · push_cast
      rw [mul_comm]
      exact eq
  apply integral_run w (k:=0) (z:=z) _ hx ok
  simpa only [pow_zero,one_mul,hlen] using eq

theorem oddPrefix_lower (w : List Letter) {β : ℚ} (hβ : 0≤β) :
    β ≤ run w (oddPrefix w.length β) := by
  induction w with
  | nil => simp [run,oddPrefix]
  | cons c w ih =>
    have stepI : (2*oddPrefix (w.length+1) β-1)/3 = oddPrefix w.length β := by
      simp only [oddPrefix,pow_succ]
      ring
    cases c with
    | I => simpa only [run,List.length_cons,stepI] using ih
    | D =>
      have p : (1:ℚ)≤(3/2:ℚ)^w.length := one_le_pow₀ (by norm_num)
      have pos : 0≤oddPrefix w.length β := by
        unfold oddPrefix
        nlinarith only [p,hβ,mul_nonneg (by linarith : 0≤(3/2:ℚ)^w.length) hβ]
      have delta := run_difference w (2*oddPrefix (w.length+1) β) (oddPrefix w.length β)
      apply ih.trans
      change run w (oddPrefix w.length β) ≤ run w (2*oddPrefix (w.length+1) β)
      have inc : 0 ≤ 2*oddPrefix (w.length+1) β-oddPrefix w.length β := by
        linarith only [pos,stepI]
      linarith only [delta,mul_nonneg (slope_pos w).le inc]

theorem post_even_positive_nat (N s : ℕ) (w : List Letter) (hlen : w.length=N+1+s)
    (ok : Legal w (oddPrefix (N+1+s) ((68+(2/3:ℚ)^N)/3-1))) :
    ∃ m : ℕ, 0 < m ∧ run w (oddPrefix (N+1+s) ((68+(2/3:ℚ)^N)/3-1)) = m := by
  obtain ⟨z,hz⟩ := post_even_integral N s w hlen ok
  have pos : 0<(68+(2/3:ℚ)^N)/3-1 := by
    have h : 0≤(2/3:ℚ)^N := by positivity
    linarith
  have bound := oddPrefix_lower w pos.le
  rw [hlen,hz] at bound
  have hzpos : 0<z := by exact_mod_cast pos.trans_le bound
  refine ⟨z.toNat,by omega,hz.trans ?_⟩
  exact_mod_cast (Int.toNat_of_nonneg hzpos.le).symm

private def orbitTail : Finset ℕ :=
  {101, 152, 76, 38, 19, 29, 44, 22, 11, 17, 26, 13, 20, 10, 5, 8, 4, 2, 1}

private theorem tail_iterate {n : ℕ} (hn : n ∈ orbitTail) (t : ℕ) :
    shortcutStep^[t] n ∈ orbitTail := by
  have closed : orbitTail.image shortcutStep ⊆ orbitTail := by decide
  induction t with
  | zero => exact hn
  | succ t ih =>
    rw [iterate_succ_apply']
    exact closed (Finset.mem_image_of_mem _ ih)

private theorem residual_orbit {m : ℕ} (hm : m = 1 ∨ m = 10 ∨ m = 8 ∨ m = 89) (k : ℕ) :
    shortcutStep^[k] m ∈ orbitTail ∨
      (m = 89 ∧ ((k = 0 ∧ shortcutStep^[k] m = 89) ∨
        (k = 1 ∧ shortcutStep^[k] m = 134) ∨ (k = 2 ∧ shortcutStep^[k] m = 67))) := by
  rcases hm with rfl | rfl | rfl | rfl
  · exact Or.inl (tail_iterate (by decide) k)
  · exact Or.inl (tail_iterate (by decide) k)
  · exact Or.inl (tail_iterate (by decide) k)
  · rcases k with _ | k
    · exact Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
    rcases k with _ | k
    · exact Or.inr ⟨rfl, Or.inr (Or.inl ⟨rfl, by decide⟩)⟩
    rcases k with _ | k
    · exact Or.inr ⟨rfl, Or.inr (Or.inr ⟨rfl, by decide⟩)⟩
    left
    change shortcutStep^[k + 3] 89 ∈ orbitTail
    rw [iterate_add_apply]
    exact tail_iterate (by decide) k

theorem residual_back_bound {y m : ℕ} {w : List Letter}
    (hm : m = 1 ∨ m = 10 ∨ m = 8 ∨ m = 89) (p : Back y w m) : y ≤ 152 := by
  have h := residual_orbit hm w.length
  rw [back_orbit p] at h
  rcases h with h | ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
  · have hmax : ∀ n ∈ orbitTail, n ≤ 152 := by decide
    exact hmax _ h
  all_goals decide

theorem residual_back_67 {m : ℕ} {w : List Letter}
    (hm : m = 1 ∨ m = 10 ∨ m = 8 ∨ m = 89) (p : Back 67 w m) :
    m = 89 ∧ w = [.D, .I] := by
  have h := residual_orbit hm w.length
  rw [back_orbit p] at h
  have absent : 67 ∉ orbitTail := by decide
  rcases h with bad | ⟨rfl, ⟨_, h⟩ | ⟨_, h⟩ | ⟨len, _⟩⟩
  · exact (absent bad).elim
  · omega
  · omega
  refine ⟨rfl, ?_⟩
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp len
  have ev := back_eval p
  cases a <;> cases b <;> first | rfl | norm_num [run] at ev

private theorem family_divisibility (k : ℕ) (z : ℤ)
    (h : Integral3 ((z : ℚ) / 3^k)) : (3 : ℤ)^k ∣ z := by
  obtain ⟨a, b, hb, he⟩ := h
  have eqQ : (z : ℚ)*b = 3^k*a := by
    field_simp at he
    linear_combination he
  have eqZ : z*(b : ℤ) = (3 : ℤ)^k*a := by exact_mod_cast eqQ
  have hb' : ¬3 ∣ b := by simpa [Nat.dvd_iff_mod_eq_zero] using hb
  have cop : Nat.Coprime (3^k) b :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hb').pow_left _
  apply Int.dvd_of_dvd_mul_right_of_gcd_one (show (3 : ℤ)^k ∣ (b : ℤ)*z from
    ⟨a, (mul_comm _ _).trans eqZ⟩)
  simpa [Int.gcd, Int.natAbs_pow] using cop

theorem family_endpoint_candidates (m : ℕ) (hm : 0 < m)
    (h : ((m : ℚ) < 69*4/27 ∧ Integral3 (((m : ℚ)-1)/9)) ∨
         ((m : ℚ) < 69*4/3 ∧ Integral3 (((m : ℚ)-8)/81))) :
    m = 1 ∨ m = 10 ∨ m = 8 ∨ m = 89 := by
  rcases h with ⟨cap, h⟩ | ⟨cap, h⟩
  · have boundQ : (m : ℚ) < 11 := by linarith
    have bound : m < 11 := by exact_mod_cast boundQ
    have dv := family_divisibility 2 ((m : ℤ)-1) (by norm_num; exact h)
    norm_num at dv
    omega
  · have boundQ : (m : ℚ) < 92 := by linarith
    have bound : m < 92 := by exact_mod_cast boundQ
    have dv := family_divisibility 4 ((m : ℤ)-8) (by norm_num; exact h)
    norm_num at dv
    omega

def BinaryClass (x : ℚ) (r : ℕ) : Prop :=
  ∃ (a : ℤ) (b : ℕ), b%2=1 ∧ (x-r)*b=16*a

private theorem negative_one_classes :
    ¬(BinaryClass (-1) 10 ∨ BinaryClass (-1) 9) := by
  rintro (⟨a,b,hb,e⟩ | ⟨a,b,hb,e⟩)
  · have eq : (-11:ℤ)*b = 16*a := by
      exact_mod_cast (show (-11:ℚ)*b=16*a by norm_num at e ⊢; exact e)
    omega
  · have eq : (-10:ℤ)*b = 16*a := by
      exact_mod_cast (show (-10:ℚ)*b=16*a by norm_num at e ⊢; exact e)
    omega

theorem post_length_le (w : List Letter) (N s : ℕ)
    (price : postSlope N s w ≤ 4/(3*196609) ∨
      (postSlope N s w ≤ 4/3 ∧
      (BinaryClass (run w (-1)) 10 ∨ BinaryClass (run w (-1)) 9))) :
    N+1+s ≤ w.length := by
  by_contra short
  obtain ⟨g,hg⟩ : ∃ g : ℕ, N+1+s=w.length+(g+1) :=
    ⟨N+1+s-w.length-1,by omega⟩
  have form : postSlope N s w = 3^(doubles w)*(3/2:ℚ)^g/2 := by
    unfold postSlope
    rw [hg,pow_add,pow_succ,← mul_assoc (slope w),prefix_coefficient]
    ring
  have half : (3:ℚ)^(doubles w)/2 ≤ postSlope N s w := by
    rw [form]
    have p : (1:ℚ)≤(3/2:ℚ)^g := one_le_pow₀ (by norm_num)
    have b := mul_le_mul_of_nonneg_left p (by positivity : 0≤(3:ℚ)^doubles w)
    linarith
  rcases price with cheap | ⟨cap,dyadic⟩
  · have one : (1:ℚ)≤(3:ℚ)^doubles w := one_le_pow₀ (by norm_num)
    linarith
  · have zero : doubles w=0 := by
      by_contra h
      have pow : (3:ℚ)≤3^doubles w := by
        exact_mod_cast (show 3^1≤3^doubles w from Nat.pow_le_pow_right (by decide) (by omega))
      linarith
    obtain ⟨lo,hi⟩ := signed_rational_bounds w 1 (by norm_num)
    rw [zero] at hi
    norm_num at lo hi
    have eq : run w (-1)=-1 := by linarith
    rw [eq] at dyadic
    exact negative_one_classes dyadic

inductive GateTest (N s : ℕ) (w : List Letter) : Prop where
  | cheap (cost : postSlope N s w ≤ 4/(3*196609))
  | lower (cost : postSlope N s w ≤ 4/27) (binary : BinaryClass (run w (-1)) 10)
      (ternary : Integral3 ((run w (postRoot N s)-1)/9))
  | upper (cost : postSlope N s w ≤ 4/3) (binary : BinaryClass (run w (-1)) 9)
      (ternary : Integral3 ((run w (postRoot N s)-8)/81))

private theorem back_positive {y m : ℕ} {w : List Letter} (p : Back y w m)
    (pos : 0 < y) : 0 < m := by
  induction p with
  | nil => exact pos
  | double _ ih => exact ih (by omega)
  | inverse pre _ ih => exact ih (by omega)

private theorem post_output_cap (N s : ℕ) (w : List Letter) :
    run w (postRoot N s)<69*postSlope N s w := by
  have eps : (2/3:ℚ)^N≤1 := pow_le_one₀ (by norm_num) (by norm_num)
  have f : 0<(3/2:ℚ)^(N+1+s) := by positivity
  calc
    _ ≤ slope w * postRoot N s := run_le _ _
    _ < slope w * ((3/2:ℚ)^(N+1+s)*(69/3)) := by
      apply mul_lt_mul_of_pos_left _ (slope_pos _)
      unfold postRoot oddPrefix
      nlinarith [mul_nonneg (le_of_lt f) (sub_nonneg.mpr eps)]
    _ = 69*postSlope N s w := by unfold postSlope; ring

def physicalForward (N s : ℕ) (u : ℚ) : ℚ :=
  oddPrefix s (oddPrefix N ((3*u+1)/4)/2)

theorem post_mixed_roots (N s : ℕ) :
    physicalForward N s 89 = postRoot N s ∧
    physicalForward N s ((4*(-1-(2/3:ℚ)^N)-1)/3) = -1 := by
  have canc : (3/2:ℚ)^N*(2/3)^N=1 := by rw [←mul_pow]; norm_num
  unfold physicalForward postRoot oddPrefix
  simp only [pow_add,pow_one]
  constructor
  · linear_combination -((3/2:ℚ)^s/2)*canc
  · linear_combination -((3/2:ℚ)^s/2)*canc

theorem post_affordable_rigidity {N s : ℕ} (pN : 0<N) (w : List Letter)
    (ok : Legal w (postRoot N s)) (gate : GateTest N s w) :
    w = (List.replicate s .I ++ .D :: List.replicate N .I) ++ [.D,.I] ∧
    run w (postRoot N s)=89 ∧ ∀ u : ℚ, run w (physicalForward N s u)=u := by
  have hlen : N+1+s ≤ w.length := by
    apply post_length_le w N s
    cases gate with
    | cheap cost => exact Or.inl cost
    | lower cost bin _ => exact Or.inr ⟨by linarith,Or.inl bin⟩
    | upper cost bin _ => exact Or.inr ⟨cost,Or.inr bin⟩
  let pre := w.take (N+1+s)
  let tail := w.drop (N+1+s)
  have lens : pre.length=N+1+s := by simp [pre,Nat.min_eq_left hlen]
  have split : pre++tail=w := List.take_append_drop _ _
  obtain ⟨lp,lt⟩ := (legal_append pre tail _).mp (split.symm ▸ ok)
  obtain ⟨y,py,yout⟩ := post_even_positive_nat N s pre lens lp
  change run pre (postRoot N s) = (y:ℚ) at yout
  rw [yout] at lt
  obtain ⟨m,walk⟩ := back_of_legal tail py lt
  have actual : run w (postRoot N s)=(m:ℚ) := by
    rw [←split,run_append,yout,back_eval walk]
  have pm := back_positive walk py
  have cap := post_output_cap N s w
  rw [actual] at cap
  have candidates : m=1 ∨ m=10 ∨ m=8 ∨ m=89 := by
    apply family_endpoint_candidates _ pm
    cases gate with
    | cheap cost =>
      have hp : (1:ℚ) ≤ m := by exact_mod_cast pm
      exfalso
      linarith
    | lower cost _ tgt => rw [actual] at tgt; exact Or.inl ⟨by linarith,tgt⟩
    | upper cost _ tgt => rw [actual] at tgt; exact Or.inr ⟨by linarith,tgt⟩
  obtain ⟨rfl,preEQ⟩ := post_bounded_rigid pN pre lens y (residual_back_bound candidates walk) yout
  obtain ⟨rfl,suffix⟩ := residual_back_67 candidates walk
  have rev : w=(List.replicate s .I ++ .D :: List.replicate N .I) ++ [.D,.I] := by
    rw [←split,preEQ,suffix]
  refine ⟨rev,by simpa using actual,?_⟩
  rw [rev]
  exact exact_return N s

private theorem tower_slope (i : ℕ) : slope (List.replicate i .I)=(2/3:ℚ)^i := by
  induction i with
  | zero => simp [TriplingMixedIntegerCheckpoint.slope]
  | succ i ih => simp [List.replicate_succ,TriplingMixedIntegerCheckpoint.slope,ih,pow_succ,mul_comm]

theorem post_original_price_tie {N s : ℕ} (pN : 0<N) (w : List Letter)
    (ok : Legal w (postRoot N s)) (gate : GateTest N s w) : postSlope N s w=4/3 := by
  rw [(post_affordable_rigidity pN w ok gate).1]
  unfold postSlope
  simp only [slope_append,tower_slope,TriplingMixedIntegerCheckpoint.slope,pow_add,pow_one]
  have cancel (k : ℕ) : (2/3:ℚ)^k*(3/2)^k=1 := by rw [←mul_pow]; norm_num
  calc
    _ = (4/3:ℚ)*((2/3)^N*(3/2)^N)*((2/3)^s*(3/2)^s) := by ring
    _ = _ := by rw [cancel,cancel]; ring

theorem post_no_strict_family_gate {N s : ℕ} (pN : 0<N) (w : List Letter)
    (ok : Legal w (postRoot N s)) (gate : GateTest N s w)
    (B c : ℚ) (pB : 1≤B) (cheaper : c<B) :
    run w (physicalForward N s (9*B-1))≠c ∧
    run w (physicalForward N s (9*B-1))≠9*c-1 := by
  rw [(post_affordable_rigidity pN w ok gate).2.2]
  constructor <;> linarith

end CollatzConjecture.TriplingPostEvenRigidity










/-!
# All forward depths of the fixed-height first-gate obstruction

The binary seed is (16α−5)/3 with α=−2^L/3^(L+2); the ternary seed is 89.
Every ordinary forward/inverse word admissible at these coordinates and
satisfying an affordable endpoint test returns to the original upper endpoint.
The theorem checks the entire dyadic forward trace, including parity uniqueness.
-/

namespace CollatzConjecture.TriplingAllForwardGate

open TriplingMixedIntegerCheckpoint TriplingPostEvenRigidity

def binaryUpper (N : ℕ) : ℚ := (4*(-1-(2/3:ℚ)^N)-1)/3

def upperForward (N : ℕ) : ℕ → ℚ → ℚ
  | 0, u => u
  | 1, u => (3*u+1)/2
  | e+2, u => if e≤N then oddPrefix e ((3*u+1)/4) else physicalForward N (e-N-1) u

def oddBranch (N : ℕ) : ℕ → Bool
  | 0 => true
  | 1 => false
  | e+2 => decide (e≠N)

def upperSlope (N : ℕ) : ℕ → ℚ
  | 0 => 1
  | 1 => 3/2
  | e+2 => if e≤N then (3/4:ℚ)*(3/2)^e else (3/4:ℚ)*((3/2)^e/3)

def reversingWord (N : ℕ) : ℕ → List Letter
  | 0 => []
  | 1 => [.I]
  | e+2 => if e≤N then List.replicate e .I ++ [.D,.I] else
      (List.replicate (e-N-1) .I ++ .D :: List.replicate N .I) ++ [.D,.I]

private theorem odd_succ (i : ℕ) (x : ℚ) :
    oddPrefix (i+1) x=(3*oddPrefix i x+1)/2 := by unfold oddPrefix; rw [pow_succ]; ring

theorem upper_forward_step (N j : ℕ) (u : ℚ) :
    upperForward N (j+1) u =
      if oddBranch N j then (3*upperForward N j u+1)/2 else upperForward N j u/2 := by
  rcases j with _|(_|e)
  · rfl
  · simp [upperForward,oddBranch,oddPrefix]; ring
  · change (if e+1≤N then _ else _) = _
    by_cases inside : e<N
    · have next : e+1≤N := by omega
      simp [upperForward,oddBranch,inside.le,next,ne_of_lt inside]
      exact odd_succ e _
    · by_cases edge : e=N
      · subst e
        simp [upperForward,oddBranch,physicalForward,oddPrefix]
      · have was : N<e := by omega
        have shift : e+1-N-1=(e-N-1)+1 := by omega
        simp [upperForward,oddBranch,not_le_of_gt was,show ¬e+1≤N by omega,edge,physicalForward,shift]
        exact odd_succ _ _

theorem upper_forward_delta (N j : ℕ) (x y : ℚ) :
    upperForward N j x-upperForward N j y=upperSlope N j*(x-y) := by
  rcases j with _|(_|e)
  · simp [upperForward,upperSlope]
  · simp only [upperForward,upperSlope]; ring
  · by_cases earlier : e≤N
    · simp [upperForward,upperSlope,earlier,oddPrefix]; ring
    · obtain ⟨s,hs⟩ : ∃s,e=N+1+s := ⟨e-N-1,by omega⟩
      subst e
      simp [upperForward,upperSlope,earlier,show N+1+s-N-1=s by omega,physicalForward,oddPrefix,pow_add]
      ring

theorem actual_upper_roots (L : ℕ) :
    binaryUpper (L+2) = (16*(-(2:ℚ)^L/3^(L+2))-5)/3 ∧
    (89:ℚ)=(16*17-5)/3 := by
  constructor
  · unfold binaryUpper
    rw [div_pow,pow_add (2:ℚ)]
    ring
  · norm_num

def DyadicParity (x : ℚ) (p : Bool) : Prop :=
  ∃ a b : ℤ, 0 < b ∧ b % 2 = 1 ∧ x * (b : ℚ) = a ∧ a % 2 = if p then 1 else 0

theorem dyadicParity_unique {x : ℚ} {p q : Bool}
    (hp : DyadicParity x p) (hq : DyadicParity x q) : p = q := by
  obtain ⟨a,b,_,hb,hx,ha⟩ := hp
  obtain ⟨c,d,_,hd,hy,hc⟩ := hq
  have he : a*d = c*b := by
    exact_mod_cast (show (a:ℚ)*d = (c:ℚ)*b by rw [←hx,←hy]; ring)
  have he2 := congrArg (· % 2) he
  rw [Int.mul_emod, Int.mul_emod c, hb, hd, ha, hc] at he2
  cases p <;> cases q <;> first | rfl | norm_num at he2

private theorem threePowOdd (n : ℕ) : (3:ℤ)^n % 2 = 1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ,Int.mul_emod,ih]; decide

private theorem ratio_cancel (k : ℕ) : (2/3:ℚ)^k * 3^k = 2^k := by
  rw [←mul_pow]
  norm_num

private theorem seed_zero_parity (N : ℕ) :
    DyadicParity ((4*(-1-(2/3:ℚ)^N)-1)/3) true := by
  refine ⟨-5*3^N-4*2^N,3*3^N,by positivity,?_,?_,?_⟩
  · rw [Int.mul_emod,threePowOdd]; decide
  · push_cast
    linear_combination -4 * ratio_cancel N
  · rw [Int.sub_emod,Int.mul_emod,Int.mul_emod 4,threePowOdd]
    norm_num

private theorem seed_one_parity (N : ℕ) :
    DyadicParity ((3*((4*(-1-(2/3:ℚ)^N)-1)/3)+1)/2) false := by
  refine ⟨-2*3^N-2*2^N,3^N,by positivity,threePowOdd _,?_,?_⟩
  · push_cast
    linear_combination -2 * ratio_cancel N
  · rw [Int.sub_emod,Int.mul_emod,Int.mul_emod 2]
    norm_num

private theorem middle_parity (k : ℕ) : DyadicParity (-1-(2/3:ℚ)^k) (decide (k≠0)) := by
  refine ⟨-(3^k)-2^k,3^k,by positivity,threePowOdd _,?_,?_⟩
  · push_cast
    linear_combination -ratio_cancel k
  · cases k with
    | zero => decide
    | succ k =>
      have h3 := threePowOdd (k+1)
      rw [pow_succ (2:ℤ)]
      simp only [ne_eq, Nat.succ_ne_zero, not_false_eq_true, decide_true, ite_true]
      omega

private theorem middle_state {N e : ℕ} (h : e ≤ N) :
    oddPrefix e ((3*((4*(-1-(2/3:ℚ)^N)-1)/3)+1)/4) = -1-(2/3:ℚ)^(N-e) := by
  let k := N-e
  have nform : N = e+k := by dsimp [k]; omega
  have cancel : (3/2:ℚ)^e*(2/3)^e=1 := by rw [←mul_pow]; norm_num
  change _ = -1 - (2/3:ℚ)^k
  unfold oddPrefix
  rw [nform,pow_add]
  linear_combination -(2/3:ℚ)^k*cancel


theorem binary_upper_forward_parity (N j : ℕ) :
    DyadicParity (upperForward N j (binaryUpper N)) (oddBranch N j) := by
  rcases j with _ | (_ | e)
  · exact seed_zero_parity N
  · exact seed_one_parity N
  · by_cases h : e ≤ N
    · simp only [upperForward,oddBranch,ite_eq_left h,binaryUpper,middle_state h]
      have he : (N-e ≠ 0) ↔ (e ≠ N) := by omega
      simpa only [he] using middle_parity (N-e)
    · have he : e ≠ N := by omega
      simp only [upperForward,oddBranch,ite_eq_right h,binaryUpper,post_mixed_roots,
        decide_eq_true he]
      exact ⟨-1,1,by decide,by decide,by norm_num,by decide⟩

def InitialTest (root cap : ℚ) (w : List Letter) : Prop :=
  slope w ≤ cap/196609 ∨
  (slope w ≤ cap/9 ∧ Integral3 ((run w root-1)/9)) ∨
  (slope w ≤ cap ∧ Integral3 ((run w root-8)/81))

private theorem initial_back_positive {n m : ℕ} {w : List Letter} (p : Back n w m)
    (hn : 0 < n) : 0 < m := by
  induction p with
  | nil => exact hn
  | double _ ih => exact ih (by omega)
  | inverse eqv _ ih => exact ih (by omega)

private theorem initial_candidates {n m : ℕ} {w : List Letter} {cap : ℚ}
    (hn : 0 < n) (budget : cap*(n : ℚ) ≤ 90) (walk : Back n w m)
    (test : InitialTest n cap w) : m = 1 ∨ m = 10 ∨ m = 8 ∨ m = 89 := by
  have out := back_eval walk
  have bound := run_le w (n : ℚ)
  rw [out] at bound
  have scaled (d : ℕ) (hd : 0 < d) (cost : slope w ≤ cap/d) : (m : ℚ)*d ≤ 90 := by
    have c := (le_div_iff₀ (show 0 < (d : ℚ) by exact_mod_cast hd)).mp cost
    calc
      (m : ℚ)*d ≤ (slope w*n)*d := mul_le_mul_of_nonneg_right bound (by positivity)
      _ = (slope w*d)*n := by ring
      _ ≤ cap*n := mul_le_mul_of_nonneg_right c (by positivity)
      _ ≤ 90 := budget
  have pm := initial_back_positive walk hn
  apply family_endpoint_candidates _ pm
  rcases test with h | ⟨h, target⟩ | ⟨h, target⟩
  · have b := scaled 196609 (by decide) h
    norm_num at b
    have pos : (1 : ℚ) ≤ m := by exact_mod_cast pm
    exfalso
    linarith
  · have b := scaled 9 (by decide) h
    norm_num at b
    rw [out] at target
    exact Or.inl ⟨by linarith, target⟩
  · have b := scaled 1 (by decide) (by simpa using h)
    norm_num at b
    have boundQ : (m : ℚ) ≤ 90 := by exact_mod_cast b
    rw [out] at target
    exact Or.inr ⟨by linarith, target⟩

theorem initial_zero_rigidity (w : List Letter) (ok : Legal w 89)
    (test : InitialTest 89 1 w) : w = [] ∧ run w 89 = 89 := by
  obtain ⟨m, walk⟩ := back_of_legal (N := 89) w (by decide) ok
  have candidates := initial_candidates (cap := 1) (by decide) (by norm_num) walk test
  have ext : Back 67 (.D :: .I :: w) m :=
    Back.double (Back.inverse (v := 89) (by decide) walk)
  obtain ⟨rfl, word⟩ := residual_back_67 candidates ext
  exact ⟨by simpa using word, back_eval walk⟩

/-- After one forward step from the upper endpoint, every affordable
ternary-legal word consists exactly of the odd inverse. -/
theorem initial_one_rigidity (w : List Letter) (ok : Legal w 134)
    (test : InitialTest 134 (2/3) w) : w = [.I] ∧ run w 134 = 89 := by
  obtain ⟨m, walk⟩ := back_of_legal (N := 134) w (by decide) ok
  have candidates := initial_candidates (cap := 2/3) (by decide) (by norm_num) walk test
  have ext : Back 67 (.D :: w) m := Back.double walk
  obtain ⟨rfl, word⟩ := residual_back_67 candidates ext
  exact ⟨by simpa using word, back_eval walk⟩

def beforeSlope (e : ℕ) (w : List Letter) : ℚ := slope w*(3/2:ℚ)^e

/-- Price and ternary target at the virtual input after the first even
letter and any subsequent initial segment of odd forward letters. -/
inductive BeforeTest (e : ℕ) (w : List Letter) : Prop where
  | cheap (cost : beforeSlope e w ≤ 4/(3*196609))
  | lower (cost : beforeSlope e w ≤ 4/27)
      (ternary : Integral3 ((run w (oddPrefix e 67)-1)/9))
  | upper (cost : beforeSlope e w ≤ 4/3)
      (ternary : Integral3 ((run w (oddPrefix e 67)-8)/81))

private theorem before_length {e : ℕ} {w : List Letter} (gate : BeforeTest e w) :
    e ≤ w.length := by
  by_contra short
  obtain ⟨g,hg⟩ : ∃ g : ℕ, e=w.length+(g+1) := ⟨e-w.length-1,by omega⟩
  have form : beforeSlope e w =
      3^(doubles w)*(3/2:ℚ)^g*(3/2) := by
    unfold beforeSlope
    rw [hg,pow_add,pow_succ,← mul_assoc (slope w),prefix_coefficient,mul_assoc]
  have p : (1:ℚ)≤(3/2:ℚ)^g := one_le_pow₀ (by norm_num)
  have q : (1:ℚ)≤(3:ℚ)^(doubles w) := one_le_pow₀ (by norm_num)
  have h : (1:ℚ)≤3^(doubles w)*(3/2:ℚ)^g := one_le_mul_of_one_le_of_one_le q p
  have cap : beforeSlope e w≤4/3 := by cases gate <;> linarith
  linarith

private theorem inverse_only {w : List Letter} (hd : doubles w=0) :
    w=List.replicate w.length .I := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    cases c with
    | D => simp [doubles] at hd
    | I => simpa only [List.length_cons,List.replicate_succ,List.cons.injEq,true_and] using ih hd

private theorem ordinary_positive {y m : ℕ} {w : List Letter} (p : Back y w m)
    (pos : 0 < y) : 0 < m := by
  induction p with
  | nil => exact pos
  | double _ ih => exact ih (by omega)
  | inverse pre _ ih => exact ih (by omega)

/-- Every affordable legal virtual word at this depth exactly reverses
the prescribed physical O,E,O^e word, for all rational input endpoints. -/
theorem before_affordable_rigidity (e : ℕ) (w : List Letter)
    (ok : Legal w (oddPrefix e 67)) (gate : BeforeTest e w) :
    w=List.replicate e .I ++ [.D,.I] ∧ run w (oddPrefix e 67)=89 ∧
      ∀ u : ℚ, run w (oddPrefix e ((3*u+1)/4))=u := by
  let pre := w.take e
  let tail := w.drop e
  have lens : pre.length=e := by simp [pre,Nat.min_eq_left (before_length gate)]
  have split : pre++tail=w := List.take_append_drop _ _
  obtain ⟨lp,lt⟩ := (legal_append pre tail _).mp (split.symm ▸ ok)
  rw [←lens] at lp
  obtain ⟨v,sig⟩ := signed_from_odd_prefix 67 lp
  have cp := integral_checkpoint sig (67:ℚ)
  rw [lens] at cp
  have vb := (signed_bounds sig (by decide)).2
  simp only [mul_one] at vb
  have le : (2:ℕ)^(doubles pre)≤3^(doubles pre) :=
    Nat.pow_le_pow_left (by decide) _
  let y := 3^(doubles pre)*68 - v
  have p3 : (0:ℕ)<3^(doubles pre) := Nat.pow_pos (by decide)
  have py : 0<y := by dsimp [y]; omega
  have yout : run pre (oddPrefix e 67)=(y:ℚ) := by
    dsimp only [y]
    rw [Nat.cast_sub (by omega)]
    push_cast
    norm_num at cp ⊢
    linear_combination cp
  rw [yout] at lt
  obtain ⟨m,walk⟩ := back_of_legal tail py lt
  have actual : run w (oddPrefix e 67)=(m:ℚ) := by
    rw [←split,run_append,yout,back_eval walk]
  have pm := ordinary_positive walk py
  have upper : (m:ℚ)<69*beforeSlope e w := by
    rw [←actual]
    apply (run_le _ _).trans_lt
    unfold oddPrefix beforeSlope
    have p : 0<slope w*(3/2:ℚ)^e := by positivity [slope_pos w]
    linarith [slope_pos w]
  have candidates : m=1 ∨ m=10 ∨ m=8 ∨ m=89 := by
    apply family_endpoint_candidates _ pm
    cases gate with
    | cheap cost =>
      have hp : (1:ℚ) ≤ m := by exact_mod_cast pm
      exfalso
      linarith
    | lower cost target => rw [actual] at target; exact Or.inl ⟨by linarith,target⟩
    | upper cost target => rw [actual] at target; exact Or.inr ⟨by linarith,target⟩
  have bound := residual_back_bound candidates walk
  have hd : doubles pre=0 := by
    by_contra h
    have pow : (3:ℕ)≤3^doubles pre :=
      by simpa using Nat.pow_le_pow_right (show 0<(3:ℕ) by decide) (show 1≤doubles pre by omega)
    dsimp [y] at bound
    omega
  have peq : pre=List.replicate e .I := lens ▸ inverse_only hd
  have sy : y=67 := by
    have vp := (signed_bounds sig (by decide)).1
    rw [hd] at vb
    simp only [pow_zero] at vb
    dsimp only [y]
    rw [hd]
    omega
  rw [sy] at walk
  obtain ⟨he,suffix⟩ := residual_back_67 candidates walk
  have rev : w=List.replicate e .I ++ [.D,.I] := by rw [←split,peq,suffix]
  refine ⟨rev,by simpa [he] using actual,?_⟩
  intro u
  rw [rev,run_append,run_tower,oddPrefix]
  have cancel : (2/3:ℚ)^e*(3/2)^e=1 := by rw [←mul_pow]; norm_num
  simp only [run]
  linear_combination ((3*u+1)/3+4/3)*cancel

/-- Prices use slopes relative to the actual upper input U. The common cheap
bound includes both paid-label tariffs and both foreign endpoints. -/
inductive MixedGate (binaryRoot ternaryRoot physicalSlope : ℚ) (w : List Letter) : Prop where
  | cheap (price : slope w * physicalSlope ≤ 1/196609)
  | lower (price : slope w * physicalSlope ≤ 1/9)
      (binary : BinaryClass (run w binaryRoot) 10)
      (ternary : Integral3 ((run w ternaryRoot-1)/9))
  | upper (price : slope w * physicalSlope ≤ 1)
      (binary : BinaryClass (run w binaryRoot) 9)
      (ternary : Integral3 ((run w ternaryRoot-8)/81))

abbrev FirstGate (N j : ℕ) (w : List Letter) :=
  MixedGate (upperForward N j (binaryUpper N)) (upperForward N j 89) (upperSlope N j) w

private theorem initial_gate_test {N j : ℕ} {w : List Letter} (g : FirstGate N j w)
    (cap : ℚ) (positive : 0<upperSlope N j) (scaled : cap*upperSlope N j=1) :
    InitialTest (upperForward N j 89) cap w := by
  have scale (d : ℚ) (hd : 0<d) (cost : slope w*upperSlope N j≤1/d) : slope w ≤ cap/d := by
    apply (le_div_iff₀ hd).mpr
    apply (mul_le_mul_iff_left₀ positive).mp
    calc
      slope w*d*upperSlope N j = (slope w*upperSlope N j)*d := by ring
      _ ≤ 1 := (le_div_iff₀ hd).mp cost
      _ = _ := scaled.symm
  cases g with
  | cheap cost => exact Or.inl (scale _ (by norm_num) cost)
  | lower cost _ target => exact Or.inr (Or.inl ⟨scale _ (by norm_num) cost,target⟩)
  | upper cost _ target =>
    exact Or.inr (Or.inr ⟨by simpa using scale 1 (by norm_num) (by simpa using cost),target⟩)

private theorem before_gate_test {N e : ℕ} {w : List Letter}
    (inside : e≤N) (g : FirstGate N (e+2) w) : BeforeTest e w := by
  have scaled : slope w * upperSlope N (e+2)=(3/4:ℚ)*beforeSlope e w := by
    simp [upperSlope,inside,beforeSlope]; ring
  have root : upperForward N (e+2) 89=oddPrefix e 67 := by
    simp [upperForward,inside]; norm_num
  cases g with
  | cheap cost => rw [scaled] at cost; exact .cheap (by linarith)
  | lower cost _ tgt => rw [scaled] at cost; exact .lower (by linarith) (root ▸ tgt)
  | upper cost _ tgt => rw [scaled] at cost; exact .upper (by linarith) (root ▸ tgt)

private theorem after_gate_test {N s : ℕ} {w : List Letter}
    (g : FirstGate N ((N+1+s)+2) w) : GateTest N s w := by
  have later : ¬N+1+s≤N := by omega
  have sub : N+1+s-N-1=s := by omega
  have scaled : slope w * upperSlope N ((N+1+s)+2)=(3/4:ℚ)*postSlope N s w := by
    simp [upperSlope,later,postSlope]; ring
  have ter : upperForward N ((N+1+s)+2) 89=postRoot N s := by
    simpa [upperForward,later,sub] using (post_mixed_roots N s).1
  have bin : upperForward N ((N+1+s)+2) (binaryUpper N) = -1 := by
    simpa [upperForward,later,sub,binaryUpper] using (post_mixed_roots N s).2
  cases g with
  | cheap cost => rw [scaled] at cost; exact .cheap (by linarith)
  | lower cost b t => rw [scaled] at cost; exact .lower (by linarith) (bin ▸ b) (ter ▸ t)
  | upper cost b t => rw [scaled] at cost; exact .upper (by linarith) (bin ▸ b) (ter ▸ t)

/-- All ordinary forward depths and inverse word lengths. The unique virtual
candidate is the exact inverse word, and it returns every physical input to itself. -/
theorem all_depth_rigidity {N : ℕ} (large : 0<N) (j : ℕ) (w : List Letter)
    (ok : Legal w (upperForward N j 89)) (g : FirstGate N j w) :
    w=reversingWord N j ∧ ∀u : ℚ, run w (upperForward N j u)=u := by
  rcases j with _|(_|e)
  · have test := initial_gate_test g 1 (by norm_num [upperSlope]) (by norm_num [upperSlope])
    obtain ⟨rfl,_⟩ := initial_zero_rigidity w ok test
    exact ⟨rfl,fun _ => rfl⟩
  · have test := initial_gate_test g (2/3) (by norm_num [upperSlope]) (by norm_num [upperSlope])
    have root : upperForward N 1 89=134 := by norm_num [upperForward]
    rw [root] at ok test
    obtain ⟨rfl,_⟩ := initial_one_rigidity w ok test
    refine ⟨rfl,?_⟩
    intro u
    simp only [upperForward,run]
    ring
  · by_cases inside : e≤N
    · have root : upperForward N (e+2) 89=oddPrefix e 67 := by
        simp [upperForward,inside]; norm_num
      have res := before_affordable_rigidity e w (root ▸ ok) (before_gate_test inside g)
      simpa only [reversingWord,upperForward,ite_eq_left inside] using And.intro res.1 res.2.2
    · obtain ⟨s,rfl⟩ : ∃s,e=N+1+s := ⟨e-N-1,by omega⟩
      have sub : N+1+s-N-1=s := by omega
      have root : upperForward N ((N+1+s)+2) 89=postRoot N s := by
        simpa [upperForward,inside,sub] using (post_mixed_roots N s).1
      have res := post_affordable_rigidity large w (root ▸ ok) (after_gate_test g)
      simpa only [reversingWord,upperForward,ite_eq_right inside,sub] using And.intro res.1 res.2.2

/-- The gate meets the original upper price exactly and misses both physical
endpoints of every strictly cheaper positive family parent. -/
theorem all_depth_no_strict_gate {N : ℕ} (large : 0<N) (j : ℕ) (w : List Letter)
    (ok : Legal w (upperForward N j 89)) (g : FirstGate N j w) :
    slope w*upperSlope N j=1 ∧
    ∀ (B c : ℚ), 1≤B → c<B →
      run w (upperForward N j (9*B-1))≠c ∧ run w (upperForward N j (9*B-1))≠9*c-1 := by
  have fixed := (all_depth_rigidity large j w ok g).2
  constructor
  · have delta := run_difference w (upperForward N j 1) (upperForward N j 0)
    rw [fixed,fixed,upper_forward_delta] at delta
    linarith
  · intro B c pB cheap
    rw [fixed]
    constructor <;> linarith

def applyBranch (b : Bool) (u : ℚ) : ℚ := if b then (3*u+1)/2 else u/2

def forwardRun : List Bool → ℚ → ℚ
  | [], u => u
  | p :: r, u => forwardRun r (applyBranch p u)

def ForwardLegal : List Bool → ℚ → Prop
  | [], _ => True
  | p :: r, x => DyadicParity x p ∧ ForwardLegal r (applyBranch p x)

/-- Any finite forward word that is legal at the actual dyadic seed is
the prescribed parity trace, so it has that trace's affine action everywhere. -/
theorem legal_forward_agrees (N : ℕ) (f : List Bool) (j : ℕ)
    (ok : ForwardLegal f (upperForward N j (binaryUpper N))) (u : ℚ) :
    forwardRun f (upperForward N j u)=upperForward N (j+f.length) u := by
  induction f generalizing j with
  | nil => simp [forwardRun]
  | cons p rest ih =>
    obtain ⟨hp,tail⟩ := ok
    have eq := dyadicParity_unique hp (binary_upper_forward_parity N j)
    have step (v : ℚ) : applyBranch p (upperForward N j v)=upperForward N (j+1) v := by
      rw [eq,upper_forward_step]; rfl
    rw [step] at tail
    rw [forwardRun,step,ih (j+1) tail]
    congr 1
    simp; omega

def heightUpper (L : ℕ) : ℚ := (16*(-(2:ℚ)^L/3^(L+2))-5)/3

/-- At every fixed height L (hence every L≥78), the actual dyadic and ternary
roots rule out every strictly cheaper first gate for every finite forward/inverse
word. The dyadic forward law, the canonical reverse, the original slope tie and
the return to every physical affine input are all inside this theorem. -/
theorem fixed_height_all_first_gate (L : ℕ) (forward : List Bool) (back : List Letter)
    (fw : ForwardLegal forward (heightUpper L))
    (bw : Legal back (forwardRun forward 89))
    (test : MixedGate (forwardRun forward (heightUpper L)) (forwardRun forward 89)
      (forwardRun forward 1-forwardRun forward 0) back) :
    back = reversingWord (L+2) forward.length ∧
    slope back*(forwardRun forward 1-forwardRun forward 0)=1 ∧
    (∀ u : ℚ, run back (forwardRun forward u)=u) ∧
    ∀ B c : ℚ, 1≤B → c<B →
      run back (forwardRun forward (9*B-1))≠c ∧
      run back (forwardRun forward (9*B-1))≠9*c-1 := by
  let N := L+2
  have seed : binaryUpper N=heightUpper L := (actual_upper_roots L).1
  have ok : ForwardLegal forward (upperForward N 0 (binaryUpper N)) := seed.symm ▸ fw
  have traces (u : ℚ) : forwardRun forward u=upperForward N forward.length u := by
    simpa only [upperForward,Nat.zero_add] using legal_forward_agrees N forward 0 ok u
  have delta : forwardRun forward 1-forwardRun forward 0=upperSlope N forward.length := by
    rw [traces,traces,upper_forward_delta]; ring
  rw [traces] at bw
  rw [←seed,traces,traces,delta] at test
  obtain ⟨exactWord,returns⟩ := all_depth_rigidity (N:=N) (by dsimp [N]; omega) _ back bw test
  obtain ⟨tie,strict⟩ := all_depth_no_strict_gate (N:=N) (by dsimp [N]; omega) _ back bw test
  refine ⟨exactWord,delta ▸ tie,fun u => (traces u) ▸ returns u,?_⟩
  intro B c pB cheaper
  rw [traces]
  exact strict B c pB cheaper

/-- Lower dyadic arm at the mixed point. -/
def heightLower (L : ℕ) : ℚ := (heightUpper L + 1) / 9

private theorem heightLower_fraction (L : ℕ) :
    heightLower L = (-(16:ℚ)*2^L - 2*3^(L+2))/(27*3^(L+2)) := by
  unfold heightLower heightUpper
  field_simp
  <;> ring

private theorem heightLower_bounds (L : ℕ) : -(1:ℚ)/3 < heightLower L ∧ heightLower L < 0 := by
  rw [heightLower_fraction]
  have dp : (0:ℚ) < 27*3^(L+2) := by positivity
  have hp : (2:ℚ)^L ≤ 3^L := by gcongr <;> norm_num
  have h3 : (0:ℚ) < 3^L := by positivity
  have h2 : (0:ℚ) < 2^L := by positivity
  constructor
  · apply (lt_div_iff₀ dp).2
    rw [pow_add]
    norm_num
    linarith
  · apply (div_lt_iff₀ dp).2
    linarith

private theorem heightLower_even (L : ℕ) : DyadicParity (heightLower L) false := by
  let d : ℤ := 27*3^(L+2)
  refine ⟨-16*2^L-2*3^(L+2),d,by dsimp [d]; positivity,?_,?_,?_⟩
  · dsimp [d]
    rw [Int.mul_emod,threePowOdd]
    decide
  · rw [heightLower_fraction]
    dsimp [d]
    push_cast
    field_simp
  · simp [Int.sub_emod, Int.mul_emod]

private theorem heightLower_half_odd (L : ℕ) :
    DyadicParity (heightLower L/2) true := by
  let d : ℤ := 27*3^(L+2)
  refine ⟨-8*2^L-3^(L+2),d,by dsimp [d]; positivity,?_,?_,?_⟩
  · dsimp [d]
    rw [Int.mul_emod,threePowOdd]
    decide
  · rw [heightLower_fraction]
    dsimp [d]
    push_cast
    field_simp
    <;> ring
  · simp [Int.sub_emod, Int.mul_emod, threePowOdd]

private theorem forwardRun_pos (f : List Bool) (x : ℚ) (hx : 0 < x) :
    0 < forwardRun f x := by
  induction f generalizing x with
  | nil => exact hx
  | cons p tail ih =>
    rw [forwardRun]
    apply ih
    cases p <;> simp only [applyBranch, Bool.false_eq_true, if_false, if_true] <;> positivity

private theorem lowerForward_gt_neg_one (L : ℕ) (f : List Bool)
    (ok : ForwardLegal f (heightLower L)) :
    -1 < forwardRun f (heightLower L) := by
  obtain ⟨lo, _⟩ := heightLower_bounds L
  cases f with
  | nil => simpa [forwardRun] using (show (-1:ℚ) < heightLower L by linarith)
  | cons p tail =>
    have hp := dyadicParity_unique ok.1 (heightLower_even L)
    subst p
    have tailOk : ForwardLegal tail (heightLower L/2) := by
      simpa [applyBranch] using ok.2
    cases tail with
    | nil =>
      simp [forwardRun, applyBranch]
      linarith
    | cons q tail =>
      have hq := dyadicParity_unique tailOk.1 (heightLower_half_odd L)
      subst q
      simp only [forwardRun, applyBranch, Bool.false_eq_true, if_false, if_true]
      have hpos : (0:ℚ) < (3*(heightLower L/2)+1)/2 := by linarith
      have := forwardRun_pos tail _ hpos
      linarith

private theorem upperForward_le_neg_one (N j : ℕ) :
    upperForward N j (binaryUpper N) ≤ -1 := by
  rcases j with _ | (_ | e)
  · simp only [upperForward, binaryUpper]
    have h : (0:ℚ) ≤ (2/3:ℚ)^N := by positivity
    linarith
  · simp only [upperForward, binaryUpper]
    have h : (0:ℚ) ≤ (2/3:ℚ)^N := by positivity
    linarith
  · by_cases inside : e ≤ N
    · simp only [upperForward, if_pos inside, binaryUpper, middle_state inside]
      have h : (0:ℚ) ≤ (2/3:ℚ)^(N-e) := by positivity
      linarith
    · simp only [upperForward, if_neg inside, binaryUpper, post_mixed_roots]
      norm_num

/-- Independently chosen forward clocks on the two mixed dyadic arms never meet. -/
theorem fixed_height_no_direct_meeting (L : ℕ) (lower upper : List Bool)
    (hl : ForwardLegal lower (heightLower L))
    (hu : ForwardLegal upper (heightUpper L)) :
    forwardRun lower (heightLower L) ≠ forwardRun upper (heightUpper L) := by
  have seed : binaryUpper (L+2) = heightUpper L := (actual_upper_roots L).1
  have ok : ForwardLegal upper (upperForward (L+2) 0 (binaryUpper (L+2))) :=
    seed.symm ▸ hu
  rw [← seed]
  have eq := legal_forward_agrees (L+2) upper 0 ok (binaryUpper (L+2))
  have hstart : upperForward (L+2) 0 (binaryUpper (L+2)) = binaryUpper (L+2) := rfl
  rw [hstart, Nat.zero_add] at eq
  rw [eq]
  have hi := upperForward_le_neg_one (L+2) upper.length
  have lo := lowerForward_gt_neg_one L lower hl
  intro h
  exact (not_lt_of_ge hi) (h ▸ lo)

end CollatzConjecture.TriplingAllForwardGate














namespace CollatzConjecture.TriplingMixedIntegerCheckpoint

def inverses : List Letter → ℕ
  | [] => 0
  | .D :: w => inverses w
  | .I :: w => inverses w + 1

theorem letters_count (w : List Letter) : w.length = doubles w + inverses w := by
  induction w with
  | nil => rfl
  | cons c w ih => cases c <;> simp [inverses, doubles, ih] <;> omega

/-- Beyond the normalized first double, every signed I costs a factor at most 5/6. -/
theorem signed_contraction {n w v} (p : Signed n w v) (hn : 2 ≤ n) :
    2 ≤ v ∧ 6^(inverses w)*v ≤ 5^(inverses w)*2^(doubles w)*n := by
  induction p with
  | nil n => simpa [inverses, doubles] using hn
  | @double n m w tail ih =>
    obtain ⟨hm,b⟩ := ih (by omega)
    exact ⟨hm, by simpa [inverses,doubles,pow_succ,mul_assoc] using b⟩
  | @inverse n v m w pre tail ih =>
    obtain ⟨hm,b⟩ := ih (by omega)
    have small : 6*v ≤ 5*n := by omega
    refine ⟨hm,?_⟩
    calc
      6^(inverses (.I::w))*m = 6*(6^(inverses w)*m) := by simp [inverses,pow_succ]; ring
      _ ≤ 6*(5^(inverses w)*2^(doubles w)*v) := Nat.mul_le_mul_left _ b
      _ = (5^(inverses w)*2^(doubles w))*(6*v) := by ring
      _ ≤ (5^(inverses w)*2^(doubles w))*(5*n) := Nat.mul_le_mul_left _ small
      _ = 5^(inverses (.I::w))*2^(doubles (.I::w))*n := by simp [inverses,doubles,pow_succ]; ring

private theorem growth {h t : ℕ} (hp : 0<h) (ht : 4*h≤t) : 5^t*2^h < 6^t := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ht
  have strict : ((5:ℕ)^4*2)^h < ((6:ℕ)^4)^h :=
    Nat.pow_lt_pow_left (by decide) (by omega)
  have pos : 0<5^d := by positivity
  have weak : (5:ℕ)^d ≤ 6^d := Nat.pow_le_pow_left (by decide) _
  calc
    5^(4*h+d)*2^h = ((5^4*2)^h)*5^d := by rw [pow_add,pow_mul,mul_pow]; ring
    _ < (6^4)^h*5^d := Nat.mul_lt_mul_of_pos_right strict pos
    _ ≤ (6^4)^h*6^d := Nat.mul_le_mul_left _ weak
    _ = 6^(4*h+d) := by rw [pow_add,pow_mul]

theorem normalized_length {w v} (p : Signed 1 (.D::w) v) :
    (.D::w).length < 5*doubles (.D::w) := by
  cases p with
  | double tail =>
    have ⟨hv,b⟩ := signed_contraction tail (by decide)
    have small : inverses w < 4*(doubles w+1) := by
      by_contra! ht
      have g := growth (h:=doubles w+1) (by omega) ht
      have b' : 6^(inverses w)*v ≤ 5^(inverses w)*2^(doubles w+1) := by
        simpa [pow_succ,mul_assoc] using b
      have le : 6^(inverses w) ≤ 6^(inverses w)*v := by
        simpa using Nat.mul_le_mul_left (6^(inverses w)) (show 1≤v by omega)
      omega
    simp only [List.length_cons,doubles]
    rw [letters_count]
    omega

/-- Count even signed parents before the first visit to 1, with bounded fuel. -/
def signedTest : ℕ → ℕ → Option ℕ
  | 0, n => if n=1 then some 0 else none
  | k+1, n =>
      if n=1 then some 0
      else if n%2=0 then (signedTest k (n/2)).map (·+1)
      else signedTest k ((3*n-1)/2)

private theorem shift_map (x : Option ℕ) (h : ℕ) :
    (x.map (·+1)).map (·+h) = x.map (·+(h+1)) := by
  cases x <;> simp [Nat.add_comm,Nat.add_left_comm]

theorem signed_test_transport {n w v} (p : Signed n w v) (hn : 2≤n) (k : ℕ) :
    signedTest (w.length+k) v = (signedTest k n).map (·+doubles w) := by
  induction p generalizing k with
  | nil n => simp [doubles]
  | @double n m w tail ih =>
    have eqLen : (.D::w).length+k=w.length+(k+1) := by simp; omega
    rw [eqLen,ih (by omega)]
    simp only [signedTest,show 2*n ≠ 1 by omega,ite_false,show 2*n%2=0 by omega,ite_true,
      show 2*n/2=n by omega,doubles,shift_map]
  | @inverse n z m w pre tail ih =>
    have eqLen : (.I::w).length+k=w.length+(k+1) := by simp; omega
    rw [eqLen,ih (by omega)]
    simp only [signedTest,show z ≠ 1 by omega,ite_false,show z%2≠0 by omega,
      show (3*z-1)/2=n by omega,doubles]

/-- Every normalized nonempty signed prefix passes the bounded deterministic
test with its exact count of even parents. -/
theorem normalized_signed_test {w v} (p : Signed 1 (.D::w) v) :
    signedTest (5*doubles (.D::w)) v = some (doubles (.D::w)) := by
  have h := normalized_length p
  cases p with
  | double tail =>
    have enough : w.length+1 ≤ 5*(doubles w+1) := by simpa [doubles] using h.le
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le enough
    change signedTest (5*(doubles w+1)) v = some (doubles w+1)
    rw [hk,show w.length+1+k=w.length+(k+1) by omega, signed_test_transport tail (by decide)]
    have one : signedTest k 1 = some 0 := by cases k <;> simp [signedTest]
    simp [signedTest,one,Nat.add_comm]

/-- Initial signed I letters fix 1, so the test also covers nonnormalized words. -/
theorem signed_test_of_path {w v} (p : Signed 1 w v) :
    signedTest (5*doubles w) v = some (doubles w) := by
  induction w with
  | nil => cases p; rfl
  | cons c w ih =>
    cases c with
    | D => exact normalized_signed_test p
    | I =>
      cases p with
      | @inverse _ z _ _ pre tail =>
        have hz : z=1 := by omega
        subst z
        exact ih tail

private theorem signed_join {n u m w v} (p : Signed n u m) (q : Signed m w v) :
    Signed n (u++w) v := by
  induction p with
  | nil => exact q
  | double _ ih => exact .double (ih q)
  | inverse pre _ ih => exact .inverse pre (ih q)

private theorem doubles_join (u w : List Letter) : doubles (u++w)=doubles u+doubles w := by
  induction u with
  | nil => simp [doubles]
  | cons c u ih => cases c <;> simp [doubles,ih]; omega

/-- A positive test result reconstructs an actual signed inverse word. -/
theorem path_of_signed_test {fuel v h} (pv : 0<v) (hit : signedTest fuel v = some h) :
    ∃ w, Signed 1 w v ∧ doubles w=h ∧ w.length≤fuel := by
  induction fuel generalizing v h with
  | zero =>
    by_cases one : v=1
    · subst v
      simp [signedTest] at hit
      exact ⟨[],.nil 1,hit,le_rfl⟩
    · simp [signedTest,one] at hit
  | succ k ih =>
    by_cases one : v=1
    · subst v
      simp [signedTest] at hit
      exact ⟨[],.nil 1,hit,by simp⟩
    · by_cases even : v%2=0
      · cases hv : signedTest k (v/2) with
        | none => simp [signedTest,one,even,hv] at hit
        | some h' =>
          simp [signedTest,one,even,hv] at hit
          obtain ⟨w,path,hd,hl⟩ := ih (by omega) hv
          have edge : Signed (v/2) [.D] v := by
            apply Signed.double
            exact (show 2*(v/2)=v by omega).symm ▸ Signed.nil v
          exact ⟨w++[.D],signed_join path edge,by simpa [doubles_join,doubles,hd] using hit,
            by simp; omega⟩
      · simp [signedTest,one,even] at hit
        obtain ⟨w,path,hd,hl⟩ := ih (by omega) hit
        have edge : Signed ((3*v-1)/2) [.I] v := .inverse (by omega) (.nil v)
        exact ⟨w++[.I],signed_join path edge,by simpa [doubles_join,doubles] using hd,
          by simp; omega⟩

/-- Executable exact criterion for a signed seed with a prescribed number of D
letters. It uses fuel linear in that number, independent of the endpoint. -/
theorem signed_endpoint_iff {v h : ℕ} (pv : 0<v) :
    (∃ w, Signed 1 w v ∧ doubles w=h) ↔ signedTest (5*h) v=some h := by
  constructor
  · rintro ⟨w,p,rfl⟩
    exact signed_test_of_path p
  · intro hit
    obtain ⟨w,p,hd,_⟩ := path_of_signed_test pv hit
    exact ⟨w,p,hd⟩

end CollatzConjecture.TriplingMixedIntegerCheckpoint

namespace CollatzConjecture.TriplingFixedGateTransfer

open TriplingMixedIntegerCheckpoint TriplingAllForwardGate

/-- The family parent and its upper endpoint on the physical progression. -/
def familyParent (k : ℕ) : ℚ := 10+144*(k : ℚ)

def familyUpper (k : ℕ) : ℚ := 9*familyParent k-1

def pathValue (f : List Bool) (b : List Letter) (u : ℚ) : ℚ := run b (forwardRun f u)

def pathSlope (f : List Bool) (b : List Letter) : ℚ :=
  slope b*(forwardRun f 1-forwardRun f 0)

private theorem forward_difference (f : List Bool) (x y : ℚ) :
    forwardRun f x-forwardRun f y = (forwardRun f 1-forwardRun f 0)*(x-y) := by
  induction f generalizing x y with
  | nil => simp [forwardRun]
  | cons p f ih =>
    simp only [forwardRun]
    rw [ih (applyBranch p x) (applyBranch p y), ih (applyBranch p 1) (applyBranch p 0)]
    cases p <;> simp [applyBranch] <;> ring

theorem path_affine (f : List Bool) (b : List Letter) (u : ℚ) :
    pathValue f b u = pathSlope f b*u+pathValue f b 0 := by
  have d := run_difference b (forwardRun f u) (forwardRun f 0)
  rw [forward_difference, sub_zero] at d
  unfold pathValue pathSlope
  linear_combination d

/-- A fixed path with excessive slope exceeds the affine tariff at every
sufficiently large progression index, for any fixed allowance C. -/
theorem eventual_price_failure (f : List Bool) (b : List Letter) (a C : ℚ)
    (h : a < pathSlope f b) :
    ∃ K : ℕ, ∀ k ≥ K, a*familyUpper k+C < pathValue f b (familyUpper k) := by
  obtain ⟨K, hK⟩ := exists_nat_gt ((C-pathValue f b 0)/(pathSlope f b-a))
  refine ⟨K, ?_⟩
  intro k hk
  have hcast : (K : ℚ) ≤ k := by exact_mod_cast hk
  have grows : (k : ℚ) ≤ familyUpper k := by
    unfold familyUpper familyParent
    linarith [show 0 ≤ (k : ℚ) by positivity]
  have step := (div_lt_iff₀ (sub_pos.mpr h)).mp (hK.trans_le (hcast.trans grows))
  rw [path_affine]
  linarith only [step]

/-- Affordable endpoints at arbitrarily large indices force the path slope
below the same tariff, irrespective of a fixed additive allowance. -/
theorem cofinal_price_bound (f : List Bool) (b : List Letter) (a C : ℚ)
    (hits : ∀ K : ℕ, ∃ k ≥ K, pathValue f b (familyUpper k) ≤ a*familyUpper k+C) :
    pathSlope f b ≤ a := by
  by_contra! excess
  obtain ⟨K, tail⟩ := eventual_price_failure f b a C excess
  obtain ⟨k, hk, affordable⟩ := hits K
  exact (not_lt_of_ge affordable) (tail k hk)

/-- A lower family endpoint bought below its parent budget has slope at most 1/9. -/
theorem cofinal_lower_price (f : List Bool) (b : List Letter)
    (hits : ∀ K : ℕ, ∃ k ≥ K, pathValue f b (familyUpper k) ≤ familyParent k) :
    pathSlope f b ≤ 1/9 := by
  apply cofinal_price_bound f b (1/9) (1/9)
  intro K
  obtain ⟨k, hk, hp⟩ := hits K
  refine ⟨k, hk, hp.trans_eq ?_⟩
  unfold familyUpper
  ring

/-- An upper family endpoint below the original upper endpoint has slope at most one. -/
theorem cofinal_upper_price (f : List Bool) (b : List Letter)
    (hits : ∀ K : ℕ, ∃ k ≥ K, pathValue f b (familyUpper k) ≤ familyUpper k) :
    pathSlope f b ≤ 1 := by
  apply cofinal_price_bound f b 1 0
  simpa using hits

/-- The common relaxed cheap budget bounds the slopes of both paid and
foreign endpoints. The bound permits the entire upper family budget 9B. -/
theorem cofinal_cheap_price (f : List Bool) (b : List Letter)
    (hits : ∀ K : ℕ, ∃ k ≥ K, 196609*pathValue f b (familyUpper k) ≤ 9*familyParent k) :
    pathSlope f b ≤ 1/196609 := by
  apply cofinal_price_bound f b (1/196609) (1/196609)
  intro K
  obtain ⟨k, hk, hp⟩ := hits K
  refine ⟨k, hk, ?_⟩
  unfold familyUpper at hp ⊢
  linarith

end CollatzConjecture.TriplingFixedGateTransfer

namespace CollatzConjecture.TriplingFixedGateTransfer

open TriplingMixedIntegerCheckpoint TriplingAllForwardGate

/-- A rational difference lies in the given integral power of 3. -/
private def Close3 (n : ℕ) (x y : ℚ) : Prop :=
  ∃ q : ℚ, Integral3 q ∧ x-y=3^n*q

private theorem ternary_scale (c : ℕ) {q : ℚ} (hq : Integral3 q) :
    Integral3 (c*q) := by
  obtain ⟨a,b,hb,h⟩ := hq
  exact ⟨c*a,b,hb,by push_cast; linear_combination (c:ℚ)*h⟩

private theorem ternary_half {q : ℚ} (hq : Integral3 q) : Integral3 (q/2) := by
  obtain ⟨a,b,hb,h⟩ := hq
  refine ⟨a,2*b,?_,?_⟩
  · omega
  · push_cast
    linear_combination h

private theorem ternary_sub {x y : ℚ} (hx : Integral3 x) (hy : Integral3 y) :
    Integral3 (x-y) := by
  obtain ⟨a,b,hb,h⟩ := hx
  obtain ⟨c,d,hd,g⟩ := hy
  refine ⟨a*d-c*b,b*d,?_,?_⟩
  · intro hz
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp (Nat.dvd_of_mod_eq_zero hz) with hv|hv
    · exact hb (Nat.mod_eq_zero_of_dvd hv)
    · exact hd (Nat.mod_eq_zero_of_dvd hv)
  · push_cast
    linear_combination (d:ℚ)*h - (b:ℚ)*g

private theorem ternary_read {n : ℕ} {x y : ℚ} (h : Close3 n x y) (hx : Integral3 x) :
    Integral3 y := by
  obtain ⟨q,hq,e⟩ := h
  have hg : Integral3 ((3:ℚ)^n*q) := by simpa using ternary_scale (3^n) hq
  convert ternary_sub hx hg using 1
  linarith

private theorem forward_close (f : List Bool) {n : ℕ} {x y : ℚ} (h : Close3 n x y) :
    Close3 n (forwardRun f x) (forwardRun f y) := by
  induction f generalizing x y with
  | nil => exact h
  | cons p rest ih =>
    apply ih
    obtain ⟨q,hq,e⟩ := h
    cases p with
    | false =>
      refine ⟨q/2,ternary_half hq,?_⟩
      simp only [applyBranch,Bool.false_eq_true,ite_false]
      linear_combination e/2
    | true =>
      refine ⟨3*q/2,ternary_half (by simpa using ternary_scale 3 hq),?_⟩
      simp only [applyBranch,ite_true]
      linear_combination 3*e/2

private theorem inverse_double_close {n : ℕ} {x y : ℚ} (h : Close3 (n+1) x y) :
    Close3 n (2*x) (2*y) := by
  obtain ⟨q,hq,e⟩ := h
  refine ⟨6*q,by simpa using ternary_scale 6 hq,?_⟩
  rw [pow_succ] at e
  linear_combination 2*e

private theorem inverse_odd_close {n : ℕ} {x y : ℚ} (h : Close3 (n+1) x y) :
    Close3 n ((2*x-1)/3) ((2*y-1)/3) := by
  obtain ⟨q,hq,e⟩ := h
  refine ⟨2*q,by simpa using ternary_scale 2 hq,?_⟩
  rw [pow_succ] at e
  linear_combination 2*e/3

private theorem inverse_close (w : List Letter) (d : ℕ) {x y : ℚ}
    (h : Close3 (w.length+d) x y) :
    (Legal w x → Legal w y) ∧ Close3 d (run w x) (run w y) := by
  induction w generalizing x y with
  | nil => exact ⟨id,by simpa [run] using h⟩
  | cons c w ih =>
    rw [List.length_cons,show w.length+1+d=(w.length+d)+1 by omega] at h
    cases c with
    | D =>
      have step := inverse_double_close h
      obtain ⟨leg,fin⟩ := ih step
      exact ⟨fun a => ⟨ternary_read step a.1,leg a.2⟩,fin⟩
    | I =>
      have step := inverse_odd_close h
      obtain ⟨leg,fin⟩ := ih step
      exact ⟨fun a => ⟨ternary_read step a.1,leg a.2⟩,fin⟩

private theorem read_target {x y : ℚ} {n d : ℕ} (r : ℚ) (hd : d≤n) (h : Close3 n x y)
    (hx : Integral3 ((x-r)/3^d)) : Integral3 ((y-r)/3^d) := by
  obtain ⟨q,hq,e⟩ := h
  apply ternary_read (n:=n-d) _ hx
  refine ⟨q,hq,?_⟩
  rw [←sub_div,show x-r-(y-r)=x-y by ring,e]
  apply (div_eq_iff (by positivity)).mpr
  conv_lhs => rw [show n=(n-d)+d from (Nat.sub_add_cancel hd).symm,pow_add]
  ring

/-- A word of b inverse letters loses at most b ternary digits. The
coefficient 1296 contributes four more digits to the input difference. -/
theorem ternary_transfer (f : List Bool) (back : List Letter) (k : ℕ)
    (hk : 3^back.length ∣ k) :
    (Legal back (forwardRun f (89+1296*(k:ℚ))) → Legal back (forwardRun f 89)) ∧
    ∀ (r : ℚ) (d : ℕ), d≤4 →
      Integral3 ((run back (forwardRun f (89+1296*(k:ℚ)))-r)/3^d) →
      Integral3 ((run back (forwardRun f 89)-r)/3^d) := by
  obtain ⟨j,hj⟩ := hk
  have c : Close3 (back.length+4) (89+1296*(k:ℚ)) 89 := by
    refine ⟨16*(j:ℚ),⟨(16:ℤ)*j,1,by decide,by push_cast; ring⟩,?_⟩
    rw [hj,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add]
    ring
  obtain ⟨legal,fin⟩ := inverse_close back 4 (forward_close f c)
  exact ⟨legal,fun r _ hd hx => read_target r hd fin hx⟩


end CollatzConjecture.TriplingFixedGateTransfer

namespace CollatzConjecture.TriplingGateBinaryTransfer
open TriplingAllForwardGate TriplingMixedIntegerCheckpoint TriplingPostEvenRigidity

/-- A rational difference divisible by 2^h with an odd denominator. -/
def DyadicClose (h : ℕ) (x y : ℚ) : Prop :=
  ∃ (a : ℤ) (b : ℕ), b%2=1 ∧ (x-y)*(b:ℚ)=(2:ℚ)^h*a

private theorem parity_transfer {x y : ℚ} {p : Bool} {h : ℕ}
    (near : DyadicClose (h+1) x y) (ok : DyadicParity x p) : DyadicParity y p := by
  obtain ⟨m,d,hd,diff⟩ := near
  obtain ⟨a,b,pb,hb,val,pa⟩ := ok
  have dd : (d:ℤ)%2=1 := by exact_mod_cast hd
  have pd : 0 < (d:ℤ) := by exact_mod_cast (by omega : 0<d)
  refine ⟨a*d-2^(h+1)*m*b,b*d,by positivity,?_,?_,?_⟩
  · rw [Int.mul_emod,hb,dd]; decide
  · push_cast
    linear_combination (d:ℚ)*val-(b:ℚ)*diff
  · have zero : (2:ℤ)^(h+1)*m*b %2=0 := by
      apply Int.emod_eq_zero_of_dvd
      exact ⟨2^h*m*b,by rw [pow_succ]; ring⟩
    rw [Int.sub_emod,zero,Int.mul_emod,dd,sub_zero,mul_one,Int.emod_emod]
    simpa only [Int.emod_emod] using pa

private theorem after_forward {x y : ℚ} {h : ℕ} (p : Bool)
    (near : DyadicClose (h+1) x y) :
    DyadicClose h (applyBranch p x) (applyBranch p y) := by
  obtain ⟨m,d,hd,diff⟩ := near
  cases p with
  | false =>
    refine ⟨m,d,hd,?_⟩
    simp only [applyBranch,Bool.false_eq_true,ite_false]
    rw [pow_succ] at diff
    linear_combination diff/2
  | true =>
    refine ⟨3*m,d,hd,?_⟩
    simp only [applyBranch,ite_true,Int.cast_mul,Int.cast_ofNat]
    rw [pow_succ] at diff
    linear_combination 3*diff/2

/-- Forward words consume exactly one unit of available binary precision
per branch. A legal physical word is legal at the centre at that precision. -/
theorem forward_shadow (f : List Bool) (h : ℕ) (x y : ℚ)
    (near : DyadicClose (f.length+h) x y) (legal : ForwardLegal f x) :
    ForwardLegal f y ∧ DyadicClose h (forwardRun f x) (forwardRun f y) := by
  induction f generalizing x y with
  | nil => exact ⟨trivial,by simpa [forwardRun] using near⟩
  | cons p r ih =>
    obtain ⟨head,tail⟩ := legal
    have c : DyadicClose (r.length+h+1) x y := by
      simpa only [List.length_cons,Nat.succ_add,Nat.succ_eq_add_one] using near
    obtain ⟨fy,ending⟩ := ih (applyBranch p x) (applyBranch p y) (after_forward p c) tail
    exact ⟨⟨parity_transfer c head,fy⟩,ending⟩

/-- The inverse letters lose no binary precision, independently of the
ternary legality checks. -/
theorem inverse_shadow (b : List Letter) (h : ℕ) (x y : ℚ)
    (near : DyadicClose h x y) : DyadicClose h (run b x) (run b y) := by
  induction b generalizing x y with
  | nil => exact near
  | cons c r ih =>
    obtain ⟨m,d,hd,diff⟩ := near
    cases c with
    | D =>
      apply ih (2*x) (2*y)
      refine ⟨2*m,d,hd,?_⟩
      push_cast
      linear_combination 2*diff
    | I =>
      apply ih ((2*x-1)/3) ((2*y-1)/3)
      refine ⟨2*m,3*d,by omega,?_⟩
      push_cast
      linear_combination 2*diff

theorem binary_class_transfer (x y : ℚ) (r : ℕ)
    (near : DyadicClose 4 x y) (input : BinaryClass x r) : BinaryClass y r := by
  obtain ⟨m,d,hd,diff⟩ := near
  obtain ⟨b,c,hc,hx⟩ := input
  refine ⟨b*d-m*c,c*d,?_,?_⟩
  · rw [Nat.mul_mod,hd,hc]
  · push_cast
    norm_num at diff
    linear_combination (d:ℚ)*hx-(c:ℚ)*diff

theorem physical_upper_close (L k h : ℕ)
    (bin : 2^h ∣ 3^(L+2)*(17+243*k)+2^L) :
    DyadicClose h (9*(10+144*(k:ℚ))-1) (TriplingAllForwardGate.heightUpper L) := by
  obtain ⟨q,hq⟩ := bin
  have rat : (3:ℚ)^(L+2)*(17+243*(k:ℚ))+2^L=2^h*(q:ℚ) := by exact_mod_cast hq
  refine ⟨16*(q:ℤ),3*3^(L+2),?_,?_⟩
  · have h3 : (3:ℕ) ≡ 1 [MOD 2] := by decide
    have hb := h3.mul (h3.pow (L+2))
    simpa [Nat.ModEq] using hb
  · calc
      _ = 16*((3:ℚ)^(L+2)*(17+243*(k:ℚ))+2^L) := by
        unfold TriplingAllForwardGate.heightUpper
        push_cast
        field_simp
        ring
      _ = _ := by rw [rat]; push_cast; ring

/-- An integer residue class produces the corresponding rational binary class. -/
theorem binaryClass_of_integer {n r : ℕ} (h : n ≡ r [MOD 16]) :
    TriplingPostEvenRigidity.BinaryClass (n:ℚ) r := by
  obtain ⟨a,ha⟩ := h.symm.dvd
  refine ⟨a,1,by decide,?_⟩
  simp only [Nat.cast_one,mul_one]
  exact_mod_cast ha


/-- A single prescribed finite binary window transfers the physical forward word
and all endpoint congruences after an arbitrarily long inverse word. -/
theorem physical_binary_transfer (L k : ℕ) (f : List Bool) (back : List Letter) (u : ℚ)
    (hu : u=9*(10+144*(k:ℚ))-1)
    (bin : 2^(f.length+4) ∣ 3^(L+2)*(17+243*k)+2^L)
    (fok : ForwardLegal f u) :
    ForwardLegal f (heightUpper L) ∧ ∀ r : ℕ,
      BinaryClass (run back (forwardRun f u)) r →
      BinaryClass (run back (forwardRun f (heightUpper L))) r := by
  subst u
  obtain ⟨ok,close⟩ := forward_shadow f 4 _ _ (physical_upper_close L k _ bin) fok
  exact ⟨ok,fun r input => binary_class_transfer _ _ r (inverse_shadow back 4 _ _ close) input⟩

end CollatzConjecture.TriplingGateBinaryTransfer

namespace CollatzConjecture.TriplingFixedGateTransfer

open TriplingMixedIntegerCheckpoint TriplingPostEvenRigidity

/-- The first disjunct deliberately relaxes all original cash and foreign
prices into one larger budget. A paid endpoint has H*m ≤ B with H ≥ 196609.
A foreign endpoint has m ≤ 9*c with 1769481*c < B. Both imply 196609*m ≤ 9*B.
The other disjuncts retain the original strict same-family price c < B. -/
def GatePurchase (B m : ℕ) : Prop :=
  196609*m ≤ 9*B ∨ (∃ c, c%144=10 ∧ c<B ∧ m=c) ∨
    (∃ c, c%144=10 ∧ c<B ∧ m=9*c-1)

/-- Each affordable family endpoint has both of the mixed residue classes
used in its gate test. -/
theorem purchase_data {B m : ℕ} (h : GatePurchase B m) :
    196609*m ≤ 9*B ∨
    (m ≤ B ∧ BinaryClass (m:ℚ) 10 ∧ Integral3 (((m:ℚ)-1)/9)) ∨
    (m ≤ 9*B-1 ∧ BinaryClass (m:ℚ) 9 ∧ Integral3 (((m:ℚ)-8)/81)) := by
  rcases h with cheap | ⟨c,hc,lt,eq⟩ | ⟨c,hc,lt,eq⟩
  · exact Or.inl cheap
  · subst m
    obtain ⟨k,hk⟩ : ∃ k, c=10+144*k := ⟨c/144,by omega⟩
    subst c
    refine Or.inr (Or.inl ⟨lt.le,?_,?_⟩)
    · refine ⟨9*(k:ℤ),1,by decide,?_⟩
      push_cast
      ring
    · refine ⟨1+16*(k:ℤ),1,by decide,?_⟩
      push_cast
      ring
  · subst m
    obtain ⟨k,hk⟩ : ∃ k, c=10+144*k := ⟨c/144,by omega⟩
    have hm : 9*c-1 = 89+1296*k := by omega
    refine Or.inr (Or.inr ⟨by omega,?_,?_⟩) <;> rw [hm]
    · refine ⟨5+81*(k:ℤ),1,by decide,?_⟩
      push_cast
      ring
    · refine ⟨1+16*(k:ℤ),1,by decide,?_⟩
      push_cast
      ring

theorem upper_not_purchased (k : ℕ) : ¬GatePurchase (10+144*k) (9*(10+144*k)-1) := by
  rintro (cheap | ⟨_,_,lt,eq⟩ | ⟨_,_,lt,eq⟩) <;> omega

/-- An integer backward walk has ternary-integral output at every letter. -/
theorem back_implies_legal {n m : ℕ} {w : List Letter} (p : Back n w m) : Legal w (n:ℚ) := by
  have integral (v : ℕ) : Integral3 (v:ℚ) := ⟨v,1,by decide,by simp⟩
  induction p with
  | nil => trivial
  | @double n m w r ih =>
    change Integral3 (2*(n:ℚ)) ∧ Legal w (2*(n:ℚ))
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using And.intro (integral (2*n)) ih
  | @inverse n v m w pre r ih =>
    have eq : 3*(v:ℚ)+1=2*n := by exact_mod_cast pre
    change Integral3 ((2*(n:ℚ)-1)/3) ∧ Legal w ((2*(n:ℚ)-1)/3)
    rw [show (2*(n:ℚ)-1)/3=v by linarith]
    exact ⟨integral v,ih⟩

end CollatzConjecture.TriplingFixedGateTransfer

namespace CollatzConjecture.TriplingFixedGateTransfer

open TriplingMixedIntegerCheckpoint TriplingPostEvenRigidity TriplingAllForwardGate

/-- An actual ordinary forward/inverse purchase. All forward parities must be
legal at the physical input, and the inverse suffix is an integer Collatz walk. -/
def PurchasesAt (f : List Bool) (b : List Letter) (k : ℕ) : Prop :=
  ForwardLegal f (familyUpper k) ∧ ∃ y m : ℕ,
    forwardRun f (familyUpper k)=y ∧ Back y b m ∧ GatePurchase (10+144*k) m

private theorem price_settles (f : List Bool) (b : List Letter) (a C : ℚ) :
    ∃ D : ℕ, ∀ k ≥ D, pathValue f b (familyUpper k) ≤ a*familyUpper k+C → pathSlope f b ≤ a := by
  by_cases small : pathSlope f b≤a
  · exact ⟨0,fun _ _ _ => small⟩
  · obtain ⟨D,fail⟩ := eventual_price_failure f b a C (lt_of_not_ge small)
    exact ⟨D,fun k hk h => ((not_lt_of_ge h) (fail k hk)).elim⟩

/-- One fixed word fails throughout a whole sufficiently high mixed neighbourhood
at every fixed height. The required binary and ternary precisions are explicit. -/
theorem fixed_path_neighborhood (L : ℕ) (f : List Bool) (b : List Letter) :
    ∃ D : ℕ, ∀ k ≥ D, 3^b.length ∣ k →
      2^(f.length+4) ∣ 3^(L+2)*(17+243*k)+2^L → ¬PurchasesAt f b k := by
  obtain ⟨d₀,cheap⟩ := price_settles f b (1/196609) (1/196609)
  obtain ⟨d₁,lower⟩ := price_settles f b (1/9) (1/9)
  obtain ⟨d₂,upper⟩ := price_settles f b 1 0
  refine ⟨d₀+d₁+d₂,?_⟩
  intro k hk ter dy purchase
  obtain ⟨fw,y,m,ey,bw,buy⟩ := purchase
  have fm : run b (forwardRun f (familyUpper k)) = (m:ℚ) := by rw [ey,back_eval bw]
  have out : pathValue f b (familyUpper k) = (m:ℚ) := fm
  have uf : familyUpper k=(89+1296*(k:ℚ)) := by unfold familyUpper familyParent; ring
  have tm := ternary_transfer f b k ter
  rw [←uf] at tm
  have legit : Legal b (forwardRun f 89) := tm.1 (ey ▸ back_implies_legal bw)
  obtain ⟨center,bin⟩ := TriplingGateBinaryTransfer.physical_binary_transfer L k f b (familyUpper k) rfl dy fw
  have mixed : MixedGate (forwardRun f (heightUpper L)) (forwardRun f 89)
      (forwardRun f 1-forwardRun f 0) b := by
    rcases purchase_data buy with pc | ⟨pc,bc,tc⟩ | ⟨pc,bc,tc⟩
    · apply MixedGate.cheap
      apply cheap k (by omega)
      rw [out]
      have val : 196609*(m:ℚ)≤9*(10+144*(k:ℚ)) := by exact_mod_cast pc
      unfold familyUpper familyParent
      linarith
    · apply MixedGate.lower
      · apply lower k (by omega)
        rw [out]
        have val : (m:ℚ)≤10+144*(k:ℚ) := by exact_mod_cast pc
        unfold familyUpper familyParent
        linarith
      · exact bin _ (fm ▸ bc)
      · apply tm.2 1 2 (by decide)
        simpa only [fm,show (3:ℚ)^2=9 by norm_num] using tc
    · apply MixedGate.upper
      · apply upper k (by omega)
        rw [out]
        have aux : 1≤9*(10+144*k) := by omega
        have h' := (show (m:ℚ)≤((9*(10+144*k)-1:ℕ):ℚ) by exact_mod_cast pc)
        rw [Nat.cast_sub aux] at h'
        push_cast at h'
        unfold familyUpper familyParent
        linarith
      · exact bin _ (fm ▸ bc)
      · apply tm.2 8 4 (by decide)
        simpa only [fm,show (3:ℚ)^4=81 by norm_num] using tc
  have fixed := (fixed_height_all_first_gate L f b center legit mixed).2.2.1 (familyUpper k)
  rw [fm] at fixed
  have nm : m=9*(10+144*k)-1 := by
    have eq : (m:ℚ)=9*((10:ℚ)+144*k)-1 := fixed
    exact_mod_cast (show (m:ℚ)=((9*(10+144*k)-1:ℕ):ℚ) by
      rw [Nat.cast_sub (by omega : 1≤9*(10+144*k))]; push_cast; exact eq)
  exact upper_not_purchased k (nm ▸ buy)

/-- Every finite menu is excluded on one common neighbourhood of the mixed point. -/
theorem finite_menu_neighborhood (L : ℕ) (menu : List (List Bool × List Letter)) :
    ∃ H R D : ℕ, ∀k≥D, 3^R∣k → 2^H∣3^(L+2)*(17+243*k)+2^L →
      ∀ pair ∈ menu, ¬PurchasesAt pair.1 pair.2 k := by
  induction menu with
  | nil => exact ⟨0,0,0,by simp⟩
  | cons p menu ih =>
    obtain ⟨H,R,D,tail⟩ := ih
    obtain ⟨d,head⟩ := fixed_path_neighborhood L p.1 p.2
    refine ⟨max H (p.1.length+4),max R p.2.length,max D d,?_⟩
    intro k hk ter dy pair mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact head k (by omega)
        ((Nat.pow_dvd_pow _ (le_max_right _ _)).trans ter)
        ((Nat.pow_dvd_pow _ (le_max_right _ _)).trans dy)
    · exact tail k (by omega)
        ((Nat.pow_dvd_pow _ (le_max_left _ _)).trans ter)
        ((Nat.pow_dvd_pow _ (le_max_left _ _)).trans dy) pair mem

/-- For each fixed height and every finite fixed-path menu, there are arbitrarily
large genuine original-rank sparse parents on which every listed first-gate test
fails. The witnesses can simultaneously approach both mixed coordinates to any
prescribed precision. -/
theorem genuine_sparse_misses_every_fixed_menu (L : ℕ) (menu : List (List Bool × List Letter))
    (H R D : ℕ) :
    ∃ k : ℕ, D≤k ∧ 3^R∣k ∧ 2^L∣17+243*k ∧ ¬2^(L+1)∣17+243*k ∧
      2^H∣3^(L+2)*(17+243*k)+2^L ∧ TriplingMersenneSupport.S (10+144*k) ∧
      TriplingOneFamilySparseRequests.rank Nat.size TriplingMersenneSupport.paperRequests
        196609 (10+144*k)=10+144*k ∧ ∀ pair ∈ menu, ¬PurchasesAt pair.1 pair.2 k := by
  obtain ⟨h,r,d,miss⟩ := finite_menu_neighborhood L menu
  obtain ⟨k,large,t,exactL,notSucc,dy,sparse,rank⟩ :=
    TriplingFixedHeightSparse.fixed_height_mixed_cofinal L (max H h) (max R r) 0 (max D d)
  have ter := Nat.modEq_zero_iff_dvd.mp t
  refine ⟨k,by omega,(Nat.pow_dvd_pow _ (le_max_left _ _)).trans ter,exactL,notSucc,
    (Nat.pow_dvd_pow _ (le_max_left _ _)).trans dy,sparse,rank,?_⟩
  exact miss k (by omega) ((Nat.pow_dvd_pow _ (le_max_right _ _)).trans ter)
    ((Nat.pow_dvd_pow _ (le_max_right _ _)).trans dy)

end CollatzConjecture.TriplingFixedGateTransfer

#print axioms CollatzConjecture.TriplingMixedIntegerCheckpoint.long_line_of_ternary_legality
#print axioms CollatzConjecture.TriplingMixedIntegerCheckpoint.signed_endpoint_iff
#print axioms CollatzConjecture.TriplingPostEvenRigidity.post_affordable_rigidity
#print axioms CollatzConjecture.TriplingAllForwardGate.fixed_height_no_direct_meeting
#print axioms CollatzConjecture.TriplingAllForwardGate.fixed_height_all_first_gate
#print axioms CollatzConjecture.TriplingFixedHeightSparse.fixed_height_mixed_cofinal
#print axioms CollatzConjecture.TriplingFixedGateTransfer.genuine_sparse_misses_every_fixed_menu


namespace CollatzConjecture.TriplingGateBounded
open TriplingMixedIntegerCheckpoint TriplingAllForwardGate TriplingFixedGateTransfer

private def words {α : Type} (alphabet : List α) : ℕ → List (List α)
  | 0 => [[]]
  | n+1 => [] :: alphabet.flatMap (fun c => (words alphabet n).map (List.cons c))

private theorem in_words {α : Type} (a : List α) (all : ∀ x, x∈a) (n : ℕ) (w : List α)
    (bound : w.length≤n) : w∈words a n := by
  induction n generalizing w with
  | zero => cases w <;> simp_all [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons x xs =>
      apply List.mem_cons_of_mem
      apply List.mem_flatMap.mpr
      exact ⟨x,all _,List.mem_map.mpr ⟨xs,ih _ (by simpa using bound),rfl⟩⟩

/-- An input-dependent choice of a forward and backward word has no uniformly
bounded length on the genuine sparse set at any fixed dyadic height. -/
theorem misses_bounded_words (L J M H R D : ℕ) :
    ∃ k : ℕ, D≤k ∧ 3^R∣k ∧ 2^L∣17+243*k ∧ ¬2^(L+1)∣17+243*k ∧
      2^H∣3^(L+2)*(17+243*k)+2^L ∧ TriplingMersenneSupport.S (10+144*k) ∧
      TriplingOneFamilySparseRequests.rank Nat.size TriplingMersenneSupport.paperRequests
        196609 (10+144*k)=10+144*k ∧
      ∀ (f : List Bool) (b : List Letter), f.length≤J → b.length≤M → ¬PurchasesAt f b k := by
  let fs := words [false,true] J
  let bs := words [Letter.D,Letter.I] M
  let menu := fs.flatMap (fun f => bs.map (fun b => (f,b)))
  obtain ⟨k,kd,ter,b1,b2,b3,mem,rank,nom⟩ := genuine_sparse_misses_every_fixed_menu L menu H R D
  refine ⟨k,kd,ter,b1,b2,b3,mem,rank,?_⟩
  intro f b fj bm
  have fa : f∈fs := in_words [false,true] (by intro x; cases x <;> simp) _ _ fj
  have ba : b∈bs := in_words [Letter.D,Letter.I] (by intro x; cases x <;> simp) _ _ bm
  apply nom (f,b)
  exact List.mem_flatMap.mpr ⟨f,fa,List.mem_map.mpr ⟨b,ba,rfl⟩⟩

private theorem natural_branch (n : ℕ) :
    ∃ p : Bool, DyadicParity n p ∧ applyBranch p n = (shortcutStep n : ℕ) := by
  by_cases he : n%2=0
  · have e : Even n := Nat.even_iff.mpr he
    refine ⟨false,⟨n,1,by decide,by decide,by simp,by simpa using
      (show (n:ℤ)%2=0 by exact_mod_cast he)⟩,?_⟩
    have step : 2*shortcutStep n=n := by rw [shortcutStep,ite_eq_left e]; omega
    have hq : (2:ℚ)*(shortcutStep n:ℕ)=n := by exact_mod_cast step
    simpa [applyBranch] using (show (n:ℚ)/2=shortcutStep n by linarith)
  · have e : ¬Even n := fun e => he (Nat.even_iff.mp e)
    have ho : n%2=1 := by omega
    refine ⟨true,⟨n,1,by decide,by decide,by simp,by simpa using
      (show (n:ℤ)%2=1 by exact_mod_cast ho)⟩,?_⟩
    have step : 2*shortcutStep n=3*n+1 := by rw [shortcutStep,ite_eq_right e]; omega
    have hq : (2:ℚ)*(shortcutStep n:ℕ)=3*n+1 := by exact_mod_cast step
    simpa [applyBranch] using (show (3*(n:ℚ)+1)/2=shortcutStep n by linarith)

/-- The actual shortcut orbit of any natural start provides a legal rational forward
word of each requested length, with exactly its natural endpoint. -/
theorem natural_trace (j n : ℕ) :
    ∃ f : List Bool, f.length=j ∧ ForwardLegal f (n:ℚ) ∧
      forwardRun f (n:ℚ) = (shortcutStep^[j] n : ℕ) := by
  induction j generalizing n with
  | zero => exact ⟨[],rfl,trivial,rfl⟩
  | succ j ih =>
    obtain ⟨p,hp,st⟩ := natural_branch n
    obtain ⟨f,hf,legal,run⟩ := ih (shortcutStep n)
    refine ⟨p::f,by simp [hf],⟨hp,by simpa [st] using legal⟩,?_⟩
    simpa only [forwardRun,st,Function.iterate_succ_apply] using run

/-- Neither forward parity words nor input-dependent choices need to be supplied:
every natural forward clock and inverse walk within the two budgets misses payment. -/
theorem genuine_sparse_misses_bounded_natural_walks (L J M H R D : ℕ) :
    ∃ k : ℕ, D≤k ∧ 3^R∣k ∧ 2^L∣17+243*k ∧ ¬2^(L+1)∣17+243*k ∧
      2^H∣3^(L+2)*(17+243*k)+2^L ∧ TriplingMersenneSupport.S (10+144*k) ∧
      TriplingOneFamilySparseRequests.rank Nat.size TriplingMersenneSupport.paperRequests
        196609 (10+144*k)=10+144*k ∧
      ∀ (j : ℕ) (b : List Letter) (m : ℕ), j≤J → b.length≤M →
        Back (shortcutStep^[j] (9*(10+144*k)-1)) b m → ¬GatePurchase (10+144*k) m := by
  obtain ⟨k,kd,t,b1,b2,b3,mem,rank,absent⟩ := misses_bounded_words L J M H R D
  refine ⟨k,kd,t,b1,b2,b3,mem,rank,?_⟩
  intro j b m jJ bM back pay
  obtain ⟨f,len,legal,val⟩ := natural_trace j (9*(10+144*k)-1)
  have e : ((9*(10+144*k)-1:ℕ):ℚ)=familyUpper k := by
    rw [Nat.cast_sub (by omega : 1≤9*(10+144*k))]
    simp [familyUpper,familyParent]
  rw [e] at legal val
  exact absent f b (len ▸ jJ) bM ⟨legal,_,m,val,back,pay⟩

#print axioms genuine_sparse_misses_bounded_natural_walks
#print axioms misses_bounded_words
end CollatzConjecture.TriplingGateBounded
