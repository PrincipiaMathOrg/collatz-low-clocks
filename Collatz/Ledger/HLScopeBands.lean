import Collatz.Ledger.HLScopeSeparate

/-!
# Unbounded neighbouring run counts in the two-spacing language

The positions P of gap 2 have spacings s or r. The positions Q of
the long spacing r themselves have spacings k+1 or k+2. Thus the
original spacings concatenate arbitrary runs of k or k+1 short
spacings followed by a long one, after the initial long spacing.
-/

namespace CollatzConjecture.HLScopeBands

open HLScopeFilter HLPriority HLRestartPrice HLScopeRange HLTwoDistances
open HLScopeRenewal (Candidate Target)
open HLScopeSeparate (step)
open HLScopeTerminal (barrier)
open Function

variable {x e P Q : Seq} {s r k : ℕ} {z : ℝ}

def flag (P : Seq) (r i : ℕ) : ℕ :=
  if P (i+1)=P i+r then 2 else 1

structure Band (e P Q : Seq) (s r k : ℕ) : Prop where
  src : Code e P s r
  sub : Code (flag P r) Q (k+1) (k+2)

def width (s r k : ℕ) := r+s*k

theorem Band.clock (c : Band e P Q s r k) (i : ℕ) :
    P i+(r-s)*i=s*i+(r-s)*date (flag P r) i := by
  induction i with
  | zero => simp [date,c.src.zero]
  | succ i ih =>
    have ls := c.src.lt
    have h : (r-s)+s=r := Nat.sub_add_cancel ls.le
    rw [date]
    unfold flag at *
    split
    · rename_i t
      nlinarith only [t,ih,h]
    rename_i t
    have p := (c.src.step i).resolve_right t
    nlinarith only [p,ih]

theorem Band.either (c : Band e P Q s r k) (n : ℕ) :
    P (n+(k+1))=P n+width s r k ∨ P (n+(k+2))=P n+width s r k+s := by
  have h := c.sub.either (by omega : k+2≤2*(k+1)) n
  have t := c.clock n
  have a := Nat.sub_add_cancel c.src.lt.le
  unfold width
  rcases h with p|p
  · right
    have v := c.clock (n+(k+2))
    rw [p] at v
    nlinarith only [t,a,v]
  left
  have v := c.clock (n+(k+1))
  rw [p] at v
  nlinarith only [t,a,v]

theorem Band.bound (c : Band e P Q s r k) (n : ℕ) :
    P (n+(k+1)) ≤ P n+width s r k ∧ P n+width s r k+s ≤ P (n+(k+2)) := by
  have h := c.src.step (n+(k+1))
  rw [show n+(k+1)+1=n+(k+2) by omega] at h
  have := c.src.lt
  have := c.either n
  omega

private theorem inside (c : Code e P s r) {n : ℕ}
    (h : date e (P n)=P n+n) (i : ℕ) (a : P n < i) (b : i ≤ P (n+1)) :
    date e i=i+(n+1) := by
  induction i,a using Nat.le_induction with
  | base => rw [date,c.two,h]; omega
  | succ i a ih =>
    rw [date,c.one n i a b,ih (by omega)]
    omega

private theorem at_two (c : Code e P s r) (n : ℕ) : date e (P n)=P n+n := by
  induction n with
  | zero => rw [c.zero,date,zero_add]
  | succ n ih => exact inside c ih _ (c.inc (Nat.lt_succ_self n)) le_rfl

private theorem Band.window (c : Band e P Q s r k) (i : ℕ) :
    ∃ n, date e i=i+n ∧ P (n+k) < i+width s r k ∧
      i+width s r k+s ≤ P (n+k+1+1) := by
  obtain ⟨n,p,q⟩ := c.src.cover i
  obtain ⟨a,b⟩ := c.bound n
  rcases p.eq_or_lt with h|h
  · subst i
    have t : P (n+k)<P (n+k+1) := c.src.inc (Nat.lt_succ_self _)
    rw [← Nat.add_assoc n k 1] at a
    rw [show n+(k+2)=n+k+1+1 by omega] at b
    exact ⟨n,at_two c.src n,t.trans_le a,b⟩
  have d := (c.bound (n+1)).2
  rw [show n+1+(k+2)=n+1+k+1+1 by omega] at d
  rw [show n+(k+1)=n+1+k by omega] at a
  exact ⟨n+1,inside c.src (at_two c.src n) i h q.le,by omega,by omega⟩

theorem Band.windows (c : Band e P Q s r k) (i : ℕ) :
    date e i+width s r k+(k+1) ≤ date e (i+width s r k) ∧
    date e (i+(width s r k+s)) ≤ date e i+(width s r k+s)+(k+1+1) ∧
    (date e (i+width s r k)=date e i+width s r k+(k+1) ∨
     date e (i+(width s r k+s))=date e i+(width s r k+s)+(k+1+1)) := by
  obtain ⟨n,t,p,q⟩ := c.window i
  have w (j : ℕ) (u : i+width s r k ≤ j) (v : j ≤ i+width s r k+s) :
      date e j=j+(n+k+1) ∨ date e j=j+(n+k+1+1) := by
    rcases le_or_gt j (P (n+k+1)) with a|a
    · exact Or.inl (inside c.src (at_two c.src (n+k)) j (by omega) a)
    exact Or.inr (inside c.src (at_two c.src (n+k+1)) j a (by omega))
  have a := w (i+width s r k) le_rfl (by omega)
  have b := w (i+(width s r k+s)) (by omega) (by omega)
  rcases le_or_gt (i+width s r k) (P (n+k+1)) with h|h
  · have v := inside c.src (at_two c.src (n+k)) _ p h
    omega
  have v := inside c.src (at_two c.src (n+k+1)) (i+(width s r k+s)) (by omega) (by omega)
  omega

theorem Band.strict (c : Band e P Q s r k) (i : ℕ) :
    e i < e (i+width s r k)+e (i+(width s r k+s)) := by
  have := c.src.binary (i+width s r k)
  have := c.src.binary (i+(width s r k+s))
  obtain ⟨n,p,q⟩ := c.src.cover i
  rcases p.eq_or_lt with h|h
  · have u := c.src.two n
    rw [h] at u
    rcases c.either n with a|a
    · have v := c.src.two (n+(k+1))
      rw [a,h] at v
      omega
    have v := c.src.two (n+(k+2))
    rw [a,h,Nat.add_assoc] at v
    omega
  have := c.src.one n i h q
  omega

private theorem between {z : ℝ} {Z : ℕ → ℝ}
    (v : ∀ i, e i = 1 → Z (i+1)-1=z*(Z i-1)) {i j : ℕ} (le : i ≤ j)
    (ones : ∀ k, i ≤ k → k < j → e k = 1) :
    Z j-1=z^(j-i)*(Z i-1) := by
  induction j,le using Nat.le_induction with
  | base => simp
  | succ j le ih =>
    rw [v j (ones j le (by omega)),ih (fun k h g => ones k h (by omega)),
      show j+1-i=j-i+1 by omega,pow_succ',mul_assoc]

theorem compress (c : Code e P s r) {z : ℝ} (a : 1 < z)
    (l : Light (2*z) e) :
    ∃ V : ℕ → ℝ, (Set.range V).Finite ∧
      ∀ n g, P (n+1)=P n+g → V (n+1)=step (z^g/2) (V n) := by
  obtain ⟨_,U,fin,step⟩ := l
  have p : 0 < z := lt_trans zero_lt_one a
  let Z (i : ℕ) := 2*(1-1/z)*U i-1
  have one (i : ℕ) (h : e i=1) : Z (i+1)-1=z*(Z i-1) := by
    have t := step i
    rw [h,pow_one] at t
    unfold Z
    field_simp
    linear_combination (1-z)*t
  have two (n : ℕ) : 2*Z (P n+1)=z*(Z (P n)-1) := by
    have t := step (P n)
    rw [c.two] at t
    unfold Z
    field_simp
    linear_combination (1-z)*t
  refine ⟨fun n => Z (P n+1),?_,fun n g h => ?_⟩
  · apply (fin.image (fun t => 2*(1-1/z)*t-1)).subset
    rintro _ ⟨n,rfl⟩
    exact ⟨_,⟨P n+1,rfl⟩,rfl⟩
  have b : P n+1 ≤ P (n+1) := c.inc (Nat.lt_succ_self n)
  have t := between one b (fun k h g => c.one n k h g)
  have q := two (n+1)
  rw [t,← mul_assoc,← pow_succ',show P (n+1)-(P n+1)+1=g by omega] at q
  unfold HLScopeSeparate.step
  linarith

theorem Band.long (c : Band e P Q s r k) (n : ℕ) :
    P (Q n+1)=P (Q n)+r := by
  have t := c.sub.two n
  unfold flag at t
  split at t
  · assumption
  omega

theorem Band.short (c : Band e P Q s r k) (n i : ℕ) (a : Q n < i)
    (b : i < Q (n+1)) : P (i+1)=P i+s := by
  have t := c.sub.one n i a b
  unfold flag at t
  split at t
  · omega
  exact (c.src.step i).resolve_right (by assumption)

theorem Band.choices (c : Band e P Q s r k) (a : 1 < z)
    (p : z^(width s r k)/2^(k+1) + z^(width s r k+s)/2^(k+1+1) ≤ 1)
    (l : Light (2*z) e) :
    ∃ i j : ℕ, i < j ∧ ∀ n, Q (i+n+1)=Q (i+n)+(k+1) ↔
      Q (j+n+1)=Q (j+n)+(k+1) := by
  obtain ⟨V,fin,t⟩ := compress c.src a l
  have jump (n j : ℕ) (h : Q (n+1)=Q n+(j+1)) :
      V (Q (n+1)+1) = step (z^r/2) ((step (z^s/2))^[j] (V (Q n+1))) := by
    have rep (i : ℕ) (u : i ≤ j) :
        V (Q n+1+i)=(step (z^s/2))^[i] (V (Q n+1)) := by
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [← Nat.add_assoc (Q n+1) i 1,t _ s (c.short n _ (by omega) (by omega)),
          ih (by omega),iterate_succ_apply']
    rw [t _ r (c.long (n+1)),show Q (n+1)=Q n+1+j by omega,rep j le_rfl]
  have p0 : 0 < z := zero_lt_one.trans a
  have pp : z^s/2 < z^r/2 := by
    exact div_lt_div_of_pos_right (pow_lt_pow_right₀ a c.src.lt) (by norm_num)
  have v : z^r/2 * (z^s/2)^k + z^r/2 * (z^s/2)^(k+1) ≤ 1 := by
    have left : z^r/2*(z^s/2)^k=z^(width s r k)/2^(k+1) := by
      rw [width,pow_add,div_pow,pow_mul,pow_succ]
      ring
    have right : z^r/2*(z^s/2)^(k+1)=z^(width s r k+s)/2^(k+1+1) := by
      rw [pow_succ (z^s/2),← mul_assoc,left,pow_add,pow_succ (2:ℝ) (k+1)]
      ring
    rwa [left,right]
  have f : (Set.range (fun n => V (Q n+1))).Finite := by
    apply fin.subset
    rintro _ ⟨n,rfl⟩
    exact ⟨Q n+1,rfl⟩
  apply HLScopeSeparate.bands (B:=fun n => Q (n+1)=Q n+(k+1)) k
    (by positivity) pp v f
  intro n
  by_cases b : Q (n+1)=Q n+(k+1)
  · exact Or.inl ⟨b,jump n _ b⟩
  exact Or.inr ⟨b,jump n (k+1) ((c.sub.step n).resolve_left b)⟩

private theorem repeat_word (c : Code e P s r) {i j : ℕ}
    (h : ∀ n, P (i+n)+P j=P (j+n)+P i) (n : ℕ) :
    e (P i+n)=e (P j+n) := by
  obtain ⟨k,p,q⟩ := c.cover (P i+n)
  have ge : i ≤ k := by
    by_contra! z
    have := c.inc.monotone (show k+1 ≤ i by omega)
    omega
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le ge
  have h0 := h m
  have h1 := h (m+1)
  rw [← Nat.add_assoc i m 1,← Nat.add_assoc j m 1] at h1
  by_cases z : P i+n=P (i+m)
  · rw [z,show P j+n=P (j+m) by omega,c.two,c.two]
  rw [c.one (i+m) (P i+n) (by omega) q,c.one (j+m) (P j+n) (by omega) (by omega)]

theorem Band.decode (c : Band e P Q s r k) (hx : Marks x e)
    (u : HasUnboundedOrbit (x 0)) (a : 1 < z)
    (p : z^(width s r k)/2^(k+1) + z^(width s r k+s)/2^(k+1+1) ≤ 1) :
    ¬ Light (2*z) e := by
  intro l
  obtain ⟨i,j,lt,h⟩ := c.choices a p l
  have same (n : ℕ) : Q (i+n)+Q j=Q (j+n)+Q i := by
    induction n with
    | zero => exact Nat.add_comm _ _
    | succ n ih =>
      rw [← Nat.add_assoc i n 1,← Nat.add_assoc j n 1]
      have t := h n
      have := c.sub.step (i+n)
      have := c.sub.step (j+n)
      omega
  have rep (n : ℕ) : P (Q i+n)+P (Q j)=P (Q j+n)+P (Q i) := by
    induction n with
    | zero => exact Nat.add_comm _ _
    | succ n ih =>
      rw [← Nat.add_assoc (Q i) n 1,← Nat.add_assoc (Q j) n 1]
      have t := repeat_word c.sub same n
      unfold flag at t
      have := c.src.step (Q i+n)
      have := c.src.step (Q j+n)
      split at t <;> split at t <;> omega
  exact (c.src.inc (c.sub.inc lt)).ne
    (HLScopeLift.distinct hx u (repeat_word c.src rep))

theorem Band.candidate (c : Band e P Q s r k) :
    Candidate e (width s r k) s (k+1) where
  count := by omega
  fits := by
    have := c.src.pos
    have := c.src.lt
    have := Nat.le_mul_of_pos_left k c.src.pos
    unfold width
    omega
  bounded := c.src.bounded
  lo := fun i => (c.windows i).1
  hi := fun i => (c.windows i).2.1
  windows := fun i => (c.windows i).2.2
  strict := c.strict
  decode := fun h u a p => c.decode h u a p

theorem no_tail {L : List Test} (h : Compared L x e) (st : Stable L)
    (m : barrier Target ∈ L) (i : ℕ) (c : Band (fun n => e (i+n)) P Q s r k) : False :=
  HLScopeRenewal.no_tail h st m i ⟨_,_,_,c.candidate⟩

def extra (L : List Test) : List Test :=
  barrier Target :: HLAllPrimes.marker :: L

noncomputable def suite (L : List Test) : List Test := HLScopeMali.suite (extra L)

theorem stable {L : List Test} (st : Stable L) : Stable (suite L) := by
  apply HLScopeMali.suite_stable
  intro t m
  simp only [extra,List.mem_cons] at m
  rcases m with rfl|rfl|n
  · exact HLScopeTerminal.barrier_stable _
  · exact HLAllPrimes.marker_stable
  exact st _ n

theorem mem (L : List Test) : barrier Target ∈ suite L := by
  simp [suite,HLScopeMali.suite,HLScopeMali.extra,extra]

theorem marker (L : List Test) : HLAllPrimes.marker ∈ suite L := by
  simp [suite,HLScopeMali.suite,HLScopeMali.extra,extra]

structure Remaining (L : List Test) (x e : Seq) : Prop where
  prior : HLScopeMali.Remaining (extra L) x e
  renewal : ∀ i, ¬ Target (fun n => e (i+n))
  bands : ∀ i P Q s r k, ¬ Band (fun n => e (i+n)) P Q s r k

theorem reduce {L : List Test} (st : Stable L) {m : ℕ}
    (hp : 0 < m) (hu : HasUnboundedOrbit m) : ∃ x e, Remaining L x e := by
  obtain ⟨x,e,h⟩ := HLScopeMali.reduce (extra L) hp hu
  have t := h.prior.prior.first.compared
  exact ⟨x,e,h,HLScopeRenewal.no_tail t (stable st) (mem L),
    fun i _ _ _ _ _ c => no_tail t (stable st) (mem L) i c⟩

theorem noDivergentOrbit_iff {L : List Test} (st : Stable L) :
    NoDivergentOrbit ↔ ¬ ∃ x e, Remaining L x e := by
  constructor
  · rintro h ⟨x,e,r⟩
    exact (HLScopeMali.noDivergentOrbit_iff (extra L)).mp h ⟨x,e,r.prior⟩
  intro h n hp
  by_contra bad
  exact h (reduce st hp ((hasUnboundedOrbit_iff_not_hasBoundedOrbit _).mpr bad))

#print axioms stable
#print axioms marker
#print axioms reduce
#print axioms noDivergentOrbit_iff
#print axioms Band.decode
#print axioms Band.candidate
#print axioms no_tail
#print axioms Band.choices
#print axioms Band.either
#print axioms Band.windows
#print axioms Band.strict

end CollatzConjecture.HLScopeBands
