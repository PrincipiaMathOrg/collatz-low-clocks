import Collatz.Ledger.HLTwoDistances

/-!
# Restart at an inverse path, including after an expensive signed comparison

All prices refer to the original priority witness. Odd shifts, arbitrary
common shortcut endpoints and signed schedules may be composed. We only
require any extra tests to admit a finite prefix.
-/

namespace CollatzConjecture.HLRestartPrice

open HLScopeFilter HLScopeLagScore HLPriority
open HLScopeCommon (pos_shift unb_shift score_shift shift)
open Function

variable {x e y f : Seq} {L : List Test} {k i j m n a b : ℕ}

def cons (a : ℕ) (f : Seq) : Seq
  | 0 => a
  | n+1 => f n

def Prefix (t : Test) : Prop := ∀ {f}, t.holds f → ∀ k, t.holds (cons k f)

def Stable (L : List Test) : Prop := ∀ t ∈ L, Prefix t

theorem field_prefix {F : Type} [Field F] [CharZero F] {R : F} (h : R ≠ 0) :
    Prefix (fieldTest R) := by
  rintro f ⟨⟨B,b⟩,U,u,c⟩ k
  let z := (R+2^k*U 0)/R
  let V : ℕ → F := fun n => match n with
    | 0 => z
    | j+1 => U j
  refine ⟨⟨max k B,?_⟩,V,?_,?_⟩
  · rintro (_|n)
    · exact le_max_left _ _
    exact (b n).trans (le_max_right _ _)
  · apply (u.insert z).subset
    rintro _ ⟨(_|n),rfl⟩
    · exact Set.mem_insert _ _
    exact Set.mem_insert_of_mem _ (show U n ∈ Set.range U from ⟨n,rfl⟩)
  rintro (_|n)
  · change R*((R+2^k*U 0)/R) = R+2^k*U 0
    field_simp
  exact c n

theorem spectral_prefix {R : ℝ} (h : R ≠ 0) : Prefix (spectral R) :=
  field_prefix h

theorem stable_nil : Stable [] := fun _ m => by simp at m

theorem stable_tests (st : Stable L) : Stable (tests L) := by
  intro t ht
  simp only [tests,List.mem_cons] at ht
  rcases ht with rfl|rfl|rfl|m
  · exact spectral_prefix (by norm_num)
  · exact spectral_prefix HLScopeRoot.pos.ne'
  · exact spectral_prefix (by norm_num)
  exact st _ m

def Seen (L : List Test) (e : Seq) (m : ℕ) : Prop :=
  ∃ (z g : Seq) (r : ℕ), m=2^r*z 0 ∧ Marks z g ∧ keep L e g

theorem Seen.mark (hy : Marks y f) (p : keep L e f) (i : ℕ) : Seen L e (y i) :=
  ⟨_,_,0,by simp,shift hy i,p.trans (keep_tail L f i)⟩

theorem prepend (hy : Marks y f) (a : 0 < k) (g : 2^k*y 0=3*m+1) :
    Marks (cons m y) (cons k f) := by
  constructor
  · rintro (_|n)
    · exact a
    exact hy.pos n
  rintro (_|n)
  · exact g
  exact hy.step n

theorem Seen.back (st : Stable L) (h : Seen L e (shortcutStep m)) : Seen L e m := by
  obtain ⟨z,g,r,eq,hz,p⟩ := h
  rw [shortcutStep] at eq
  split at eq
  next ev =>
    refine ⟨z,g,r+1,?_,hz,p⟩
    rw [pow_succ',mul_assoc]
    rw [Nat.even_iff] at ev
    omega
  next od =>
    have edge : 2^(r+1)*z 0=3*m+1 := by
      rw [pow_succ',mul_assoc]
      rw [Nat.even_iff] at od
      omega
    exact ⟨_,_,0,by simp [cons],prepend hz (Nat.zero_lt_succ r) edge,
      fun t ht k => st t ht (p t ht k) _⟩

theorem Seen.back_iter (st : Stable L) (h : Seen L e (shortcutStep^[i] m)) : Seen L e m := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [iterate_succ_apply'] at h
    exact ih (h.back st)

private theorem odd (h : Marks x e) (i : ℕ) : ¬ Even (x i) := by
  have v := h.step i
  have m := h.pos i
  obtain ⟨n,t⟩ := Nat.exists_eq_succ_of_ne_zero (show e i ≠ 0 by omega)
  rw [t,pow_succ',mul_assoc] at v
  rw [Nat.even_iff]
  omega

private theorem gap_le (h : Marks x e) (k : Marks y f) (i : ℕ) (eq : x i = y i) : e i ≤ f i := by
  by_contra! bad
  have a : 2^(f i+1) ∣ 2^(f i)*y (i+1) := by
    rw [k.step,← eq,← h.step]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ bad) _
  rw [pow_succ] at a
  have b := (Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < (2:ℕ)^(f i)) a)
  exact odd k (i+1) (even_iff_two_dvd.mpr b)

theorem Seen.of_odd (h : Seen L e (y 0)) (hy : Marks y f) : keep L e f := by
  obtain ⟨z,g,r,eq,hz,p⟩ := h
  have eq0 : y 0=z 0 := by
    cases r with
    | zero => simpa using eq
    | succ r =>
      exfalso
      rw [pow_succ',mul_assoc] at eq
      exact odd hy 0 (even_iff_two_dvd.mpr ⟨_,eq⟩)
  have t (i : ℕ) : y i=z i := by
    induction i with
    | zero => exact eq0
    | succ i ih =>
      have same := le_antisymm (gap_le hy hz i ih) (gap_le hz hy i ih.symm)
      apply Nat.mul_left_cancel (show 0 < (2:ℕ)^(f i) by positivity)
      rw [hy.step,same,hz.step,ih]
  have eg : f=g := funext fun i =>
    le_antisymm (gap_le hy hz i (t i)) (gap_le hz hy i (t i).symm)
  rwa [eg]

private theorem halve (r z : ℕ) :
    shortcutStep^[r] (2^r*z)=z ∧ shortcutOddCount r (2^r*z)=0 := by
  induction r with
  | zero => simp [shortcutOddCount]
  | succ r ih =>
    rw [pow_succ',mul_assoc,iterate_succ_apply,shortcutOddCount]
    simpa [shortcutStep,Nat.even_iff] using ih

theorem Seen.forward (st : Stable L) (h : Seen L e m) (i : ℕ) :
    Seen L e (shortcutStep^[i] m) := by
  obtain ⟨z,g,r,rfl,hz,p⟩ := h
  have hi : i ≤ date g i+r := by
    exact le_trans (hz.inc.id_le i) (Nat.le_add_right _ _)
  have h0 : shortcutStep^[date g i+r] (2^r*z 0) = z i := by
    rw [iterate_add_apply,(halve r (z 0)).1,hz.hit]
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hi
  apply Seen.back_iter (i:=k) st
  rw [← iterate_add_apply,Nat.add_comm k i,← hk,h0]
  exact Seen.mark hz p i

theorem Seen.contact (st : Stable L) (h : Seen L e m)
    (meet : shortcutStep^[j] n = shortcutStep^[i] m) : Seen L e n :=
  Seen.back_iter (i:=j) st (meet.symm ▸ h.forward st i)

private theorem unb_hit (u : HasUnboundedOrbit m)
    (hit : shortcutStep^[j] n = shortcutStep^[i] m) : HasUnboundedOrbit n := by
  apply (hasUnboundedOrbit_iff_not_hasBoundedOrbit _).mpr
  intro hb
  exact (hasUnboundedOrbit_iff_not_hasBoundedOrbit _).mp u
    ((hasBoundedOrbit_iff_of_commonShortcutEndpoint hit).mp hb)

theorem Seen.lower (h : Compared L x e) (v : Seen (tests L) e m)
    (u : HasUnboundedOrbit m) :
    shortcutLimitScore (x 0) ≤ shortcutLimitScore m := by
  obtain ⟨z,g,r,rfl,hz,p⟩ := v
  obtain ⟨t,d⟩ := halve r (z 0)
  have uz := unb_hit (j:=0) u t.symm
  have le := (h.compare hz uz p).2
  have hp := pos_shift hz 0
  have a := shortcutLimitScore_iterate_eq_gain_mul
    (show 0 < 2^r*z 0 by positivity) u r
  rw [t,d,pow_zero,one_div] at a
  exact le.trans (a.trans_le (mul_le_of_le_one_left
    (HLScopeWeighted.positive (by positivity) u).le
    (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))))

#print axioms field_prefix
#print axioms stable_tests
#print axioms Seen.of_odd
#print axioms Seen.contact
#print axioms Seen.lower

/-- A ratio at a real endpoint, retaining the selected gap properties. -/
structure Reach (L : List Test) (x e : Seq) (m a b : ℕ) : Prop where
  pos : 0 < m
  unb : HasUnboundedOrbit m
  seen : Seen (tests L) e m
  price : (a:ℝ)*shortcutLimitScore (x 0) = (b:ℝ)*shortcutLimitScore m

theorem start (h : Compared L x e) : Reach L x e (x 0) 1 1 :=
  ⟨pos_shift h.marks 0,h.escapes,Seen.mark h.marks (fun _ _ => id) 0,rfl⟩

theorem Reach.le (t : Reach L x e m a b) (h : Compared L x e) : b ≤ a := by
  have low := Seen.lower h t.seen t.unb
  have v := mul_le_mul_of_nonneg_left low (Nat.cast_nonneg b)
  rw [← t.price] at v
  exact_mod_cast le_of_mul_le_mul_right v h.positive

theorem Reach.contact (t : Reach L x e m a b) (st : Stable L) (pn : 0 < n)
    (meet : shortcutStep^[j] n = shortcutStep^[i] m) :
    Reach L x e n (a*3^shortcutOddCount i m*2^j) (b*2^i*3^shortcutOddCount j n) := by
  have u := unb_hit t.unb meet
  refine ⟨pn,u,t.seen.contact (stable_tests st) meet,?_⟩
  have g := shortcutLimitScore_iterate_eq_gain_mul t.pos t.unb i
  rw [← meet,shortcutLimitScore_iterate_eq_gain_mul pn u j] at g
  field_simp at g
  push_cast
  linear_combination (3:ℝ)^shortcutOddCount i m*2^j*t.price - (b:ℝ)*g

variable {p q : Terms} {d D : ℕ} {w : Seq}

theorem signed (t : Reach L x e (y 0) a b) (s : Schedule y f p q d D w) :
    Reach L x e (value y f p q D w 0) (a*(leading p-leading q)) (b*(D*2^(w 0))) := by
  have adm := s.admissible t.pos t.unb
  have hy := adm.output
  have k := (t.seen.of_odd s.marks).trans (keep_signed _ s)
  refine ⟨pos_shift hy 0,adm.unbounded t.unb,Seen.mark hy k 0,?_⟩
  have z := s.score t.pos t.unb
  rw [Nat.cast_mul,Nat.cast_sub s.slope.le,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  linear_combination ((leading p:ℝ)-leading q)*t.price + (b:ℝ)*z

theorem incoming (h : Compared L x e) (st : Stable L) (pn : 0 < n)
    (meet : shortcutStep^[j] n = shortcutStep^[i] (x 0)) :
    2^i*3^shortcutOddCount j n ≤ 2^j*3^shortcutOddCount i (x 0) := by
  simpa [Nat.mul_comm] using ((start h).contact st pn meet).le h

#print axioms start
#print axioms Reach.le
#print axioms Reach.contact
#print axioms signed
#print axioms incoming

theorem Reach.inverse1 (t : Reach L x e m a b) (st : Stable L) (c : m%3=2) :
    Reach L x e ((2*m-1)/3) (2*a) (3*b) := by
  let z := (2*m-1)/3
  have hz : 0 < z := by unfold z; omega
  have od : ¬ Even z := by rw [Nat.even_iff]; unfold z; omega
  have hit : shortcutStep^[1] z = shortcutStep^[0] m := by
    rw [iterate_one,iterate_zero_apply,shortcutStep,ite_eq_right od]
    unfold z
    omega
  have u := t.contact st hz hit
  have c1 : shortcutOddCount 1 z = 1 := by simp [shortcutOddCount,od]
  rw [c1] at u
  simpa [shortcutOddCount,Nat.mul_comm,z] using u

theorem Reach.inverse1_price (t : Reach L x e m a b) (h : Compared L x e)
    (st : Stable L) (c : m%3=2) : 3*b ≤ 2*a :=
  (t.inverse1 st c).le h

theorem signed_price (h : Compared L x e) (st : Stable L) (s : Schedule x e p q d D w)
    (c : value x e p q D w 0 % 3 = 2) :
    3*(D*2^(w 0)) ≤ 2*(leading p-leading q) := by
  simpa using (signed (start h) s).inverse1_price h st c

theorem Reach.mark (t : Reach L x e (y 0) a b) (hy : Marks y f) (k : ℕ) :
    Reach L x e (y k) (a*3^k) (b*2^date f k) := by
  refine ⟨pos_shift hy k,unb_shift hy t.unb k,Seen.mark hy (t.seen.of_odd hy) k,?_⟩
  rw [score_shift hy t.unb]
  push_cast
  rw [show (a:ℝ)*3^k*shortcutLimitScore (x 0)=3^k*((a:ℝ)*shortcutLimitScore (x 0)) by ring,t.price]
  field_simp

private theorem edge {z q : ℕ} (hk : 0 < k) (g : 2^k*q=3*z+1) :
    shortcutStep^[k] z=q ∧ shortcutOddCount k z=1 := by
  obtain _|k := k
  · omega
  rw [pow_succ',mul_assoc] at g
  have od : ¬ Even z := by rw [Nat.even_iff]; omega
  rw [iterate_succ_apply,shortcutOddCount,shortcutStep,ite_eq_right od,ite_eq_right od,
    show (3*z+1)/2=2^k*q by omega,(halve k q).1,(halve k q).2]
  simp

/-- Changing an odd gap k+2l into k at the same output divides the
incoming score by 4^l. -/
theorem Reach.shorten (t : Reach L x e m a b) (st : Stable L)
    {q l : ℕ} (hk : 0 < k) (g : 2^(k+2*l)*q=3*m+1) :
    ∃ z, 2^k*q=3*z+1 ∧ Reach L x e z a (b*4^l) := by
  have modpow : 4^l % 3 = 1 := by
    clear g
    induction l with
    | zero => decide
    | succ l ih => rw [pow_succ,Nat.mul_mod,ih]
  rw [Nat.add_comm k _,pow_add,pow_mul,show (2:ℕ)^2=4 by decide,mul_assoc] at g
  have c : (2^k*q)%3 = 1 := by
    have u := congrArg (fun n : ℕ => n%3) g
    rw [Nat.mul_mod,modpow,one_mul,Nat.mod_mod] at u
    omega
  have pos : 0 < 2^k*q := by
    by_contra! bad
    simp [show 2^k*q=0 by omega] at g
  have w : 2 ≤ 2^k*q := by
    have a := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hk
    have : 0 < q := Nat.pos_of_mul_pos_left pos
    exact a.trans (Nat.le_mul_of_pos_right _ this)
  let z := (2^k*q-1)/3
  have hz : 0 < z := by unfold z; omega
  have ez : 2^k*q=3*z+1 := by unfold z; omega
  have a1 := edge hk ez
  have a2 := edge (k:=2*l+k) (q:=q) (z:=m) (by omega)
    (by rw [pow_add,pow_mul,show (2:ℕ)^2=4 by decide,mul_assoc]; exact g)
  have contact := a1.1.trans a2.1.symm
  have r := t.contact st hz contact
  refine ⟨z,ez,hz,r.unb,r.seen,?_⟩
  have p := r.price
  rw [a2.2,a1.2,pow_add,pow_mul,show (2:ℕ)^2=4 by decide] at p
  push_cast at p ⊢
  apply mul_left_cancel₀ (by positivity : (3:ℝ)*2^k ≠ 0)
  linear_combination p

#print axioms Reach.inverse1
#print axioms Reach.inverse1_price
#print axioms signed_price
#print axioms Reach.mark
#print axioms Reach.shorten

end CollatzConjecture.HLRestartPrice
