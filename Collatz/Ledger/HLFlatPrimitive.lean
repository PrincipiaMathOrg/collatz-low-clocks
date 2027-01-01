import Collatz.Ledger.HLFlatHeight

/-!
# The odd denominator at long unit runs

Use Hart's modular propagation: reduce the impulse relation at an odd
prime and extend a zero run by the last coefficient nonzero mod p.
The strict drop at the left endpoint rules out denominator one.
-/

namespace CollatzConjecture.HLFlatPrimitive

open HLScopeFilter HLScopeLagScore HLScopeRange HLPriority HLRestartPrice
open HLFlatHeight Finset

variable {x e f w : Seq} {p q : Terms} {d D k n i j a b m L R u v : ℕ}
variable {S : Finset ℕ} {c : ℕ → ℤ}

def Rel (e w : Seq) (S : Finset ℕ) (c : ℕ → ℤ) (D : ℕ) : Prop :=
  ∀ i, (∑ j ∈ S, c j*impulse (date e) (i+j))=(D:ℤ)*impulse w i

/-- Some later impulse is nonzero modulo every odd prime. -/
def Primitive (e : Seq) (R : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → ∃ i, R ≤ i ∧ ¬(p:ℤ) ∣ impulse (date e) i

theorem of_two (h : e R=2) : Primitive e R := by
  intro p hp op
  refine ⟨R,le_rfl,?_⟩
  have t : impulse (date e) R = (2:ℤ)^(date e R+1) := by
    unfold impulse
    rw [date,h,pow_add,pow_succ]
    ring
  rw [t]
  intro g
  have r := (HLClippedClock.cop (date e R+1) op).symm.dvd_of_dvd_mul_left
    (show (p:ℤ) ∣ 2^(date e R+1)*1 by simpa using g)
  have w : p ∣ 1 := by exact_mod_cast r
  exact hp.ne_one (Nat.eq_one_of_dvd_one w)

theorem propagate (r : Rel e w S c D) (h : m.Prime) (mD : m ∣ D)
    (hj : j ∈ S) (nz : ¬(m:ℤ) ∣ c j)
    (mx : ∀ a ∈ S, ¬(m:ℤ) ∣ c a → a ≤ j) (le : L+j < R)
    (flat : ∀ i, L < i → i < R → e i=1)
    (n : ℕ) : L < n → (m:ℤ) ∣ impulse (date e) n := by
  have mp : Prime (m:ℤ) := Nat.prime_iff_prime_int.mp h
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro lo
    by_cases z : n < R
    · rw [(zero_iff e n).mpr (flat n lo z)]
      exact dvd_zero _
    have a : (m:ℤ) ∣ (D:ℤ)*impulse w (n-j) :=
      dvd_mul_of_dvd_left (by exact_mod_cast mD) _
    rw [← r,←sum_erase_add _ _ hj,Nat.sub_add_cancel (by omega : j≤n)] at a
    apply (mp.dvd_or_dvd ((dvd_add_right _).mp a)).resolve_left nz
    apply dvd_sum
    intro b hb
    obtain ⟨ne,hb⟩ := mem_erase.mp hb
    by_cases d : (m:ℤ) ∣ c b
    · exact dvd_mul_of_dvd_left d _
    have := mx b hb d
    exact dvd_mul_of_dvd_right (ih _ (by omega) (by omega)) _

theorem cancel (r : Rel e w S c D) (o : Odd D)
    (mx : ∀ j ∈ S, j≤v) (len : L+v < R)
    (flat : ∀ i, L < i → i < R → e i=1)
    (hit : Primitive e R) : ∃ c', Rel e w S c' 1 := by
  induction D using Nat.strong_induction_on generalizing c with
  | ind D ih =>
    by_cases one : D=1
    · exact ⟨c,one ▸ r⟩
    obtain ⟨m,hp,hm⟩ := Nat.exists_prime_and_dvd one
    have odd : Odd m := by
      rw [←Nat.coprime_two_right]
      exact (Nat.coprime_two_right.mpr o).of_dvd_left hm
    have all (i : ℕ) (hi : i ∈ S) : (m:ℤ) ∣ c i := by
      by_contra bad
      let T := S.filter (fun j => ¬ (m:ℤ) ∣ c j)
      have ne : T.Nonempty := ⟨i,mem_filter.mpr ⟨hi,bad⟩⟩
      let j := T.max' ne
      have s : j ∈ S ∧ ¬(m:ℤ) ∣ c j := mem_filter.mp (max'_mem T ne)
      have top (a : ℕ) (ha : a ∈ S) (g : ¬(m:ℤ) ∣ c a) : a ≤ j :=
        le_max' T a (mem_filter.mpr ⟨ha,g⟩)
      obtain ⟨n,t,z⟩ := hit m hp odd
      exact z (propagate r hp hm s.1 s.2 top (by have := mx j s.1; omega : L+j < R)
        flat n (by omega))
    obtain ⟨B,hB⟩ := hm
    have lt : B < D := by
      have g := o.pos
      have := hp.one_lt
      nlinarith
    have ob := (Nat.coprime_two_right.mpr o).of_dvd_left
      (show B∣D by rw [hB]; exact dvd_mul_left _ _)
    apply ih B lt (c:=fun i => c i/(m:ℤ)) _ (Nat.coprime_two_right.mp ob)
    intro n
    apply mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (m:ℤ)≠0)
    rw [mul_sum,←mul_assoc,←Nat.cast_mul,←hB,←r]
    apply sum_congr rfl
    intro i hi
    rw [←mul_assoc,Int.mul_ediv_cancel' (all i hi)]

private theorem form (z : Seq) (i d : ℕ) (h : z i+1 < z (i+1)) (g : z (i+1)=z i+d) :
    impulse z i = ((2^(d-1)-1:ℕ):ℤ)*2^(z i+1) ∧ Odd (2^(d-1)-1:ℕ) := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le (show 2 ≤ d by omega)
  rw [hn,show 2+n-1=n+1 by omega]
  have a : 0 < (2:ℕ)^n := by positivity
  constructor
  · unfold impulse
    rw [show z (i+1)=z i+1+(n+1) by omega,pow_add,Nat.cast_sub (show 1≤(2:ℕ)^(n+1) by exact Nat.one_le_pow _ _ (by decide))]
    push_cast
    rw [pow_succ]
    ring
  rw [Nat.odd_iff,pow_succ]
  omega

theorem nondrop (r : Rel e w S c 1) (hu : u ∈ S) (mn : ∀ j ∈ S, u ≤ j)
    (mx : ∀ j ∈ S, j ≤ v)
    (lo : u≤L) (len : L+v < R)
    (flat : ∀ i, L < i → i < R → e i=1)
    (lh : 1 < e L) (fh : 1 < w (L-u+1)-w (L-u)) :
    e L ≤ w (L-u+1)-w (L-u) := by
  have z := r (L-u)
  rw [sum_eq_single_of_mem u hu (fun j hj ne => by
    rw [(zero_iff e _).mpr (flat _ (by have := mn j hj; omega)
      (by have := mx j hj; omega)),mul_zero]),Nat.sub_add_cancel lo,Nat.cast_one,one_mul] at z
  let f := w (L-u+1)-w (L-u)
  obtain ⟨b,odd⟩ := form (date e) L (e L) (by rw [date]; omega) (by rw [date])
  obtain ⟨t,_⟩ := form w (L-u) f (by omega) (by unfold f; omega)
  rw [b,t] at z
  have q : ((2^(e L-1)-1:ℕ):ℤ) ∣ ((2^(f-1)-1:ℕ):ℤ)*2^(w (L-u)+1) := by
    rw [←z]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have h := (HLClippedClock.cop (w (L-u)+1) odd).symm.dvd_of_dvd_mul_right q
  have h' : (2:ℕ)^(e L-1)-1 ∣ 2^(f-1)-1 := by exact_mod_cast h
  have a := pow_right_strictMono₀ (by decide : (1:ℕ)<2)
  have m : 1 < (2:ℕ)^(f-1) := one_lt_pow₀ (by decide) (by unfold f; omega)
  have le := Nat.le_of_dvd (by omega) h'
  have t₁ := a.le_iff_le.mp (show (2:ℕ)^(e L-1) ≤ 2^(f-1) by omega)
  unfold f at *
  omega

theorem no_span (h : StrictMono w) (t : StrictMono (date e)) (odd : Odd D)
    (hu : u ∈ S) (hv : v ∈ S) (mn : ∀ j ∈ S, u ≤ j) (mx : ∀ j ∈ S, j ≤ v)
    (nz : ∀ j ∈ S, c j ≠ 0)
    (eq : ∀ i, (∑ j ∈ S, c j*(2:ℤ)^date e (i+j))=(D:ℤ)*2^w i)
    (lo : u≤L) (len : L+v < R)
    (lh : 1 < e L) (rh : 1 < e R) (flat : ∀ i, L < i → i < R → e i=1)
    (hit : Primitive e R) : u=v := by
  by_contra ne
  have lt : u < v := by have := mn v hv; omega
  obtain ⟨f,g,_⟩ := HLFlatHeight.drop h t odd hu hv mn mx nz eq lt lo len lh rh flat
  obtain ⟨c',r⟩ := cancel (spikes eq) odd mx len flat hit
  exact (nondrop r hu mn mx lo len flat lh f).not_gt g

def Rich (e : Seq) : Prop :=
  ∀ n, ∃ L R, n ≤ L ∧ L+n < R ∧ 1 < e L ∧ 1 < e R ∧
    (∀ i, L < i → i < R → e i=1) ∧ Primitive e R

theorem monomial (s : Schedule x e p q d D w) (a : Rich e) :
    ∃ j, (fun i => w (i+1)-w i) = (fun i => e (j+i)) := by
  obtain ⟨c,S,ne,nz,eq⟩ := representation s
  let u := S.min' ne
  let v := S.max' ne
  have hu : u ∈ S := min'_mem _ _
  have hv : v ∈ S := max'_mem _ _
  have mn : ∀ j ∈ S, u ≤ j := fun _ hj => min'_le _ _ hj
  have mx : ∀ j ∈ S, j ≤ v := fun _ hj => le_max' _ _ hj
  have dp : D ≠ 0 := by
    rintro rfl
    exact (by decide : ¬ Nat.Coprime 0 2) s.oddD
  obtain ⟨L,R,lo,len,lh,rh,flat,hit⟩ := a v
  have z := no_span s.inc s.marks.inc (Nat.coprime_two_right.mp s.oddD) hu hv mn mx nz eq
    ((mn v hv).trans lo) len lh rh flat hit
  have one : S={u} := by
    ext i
    rw [mem_singleton]
    constructor
    · intro p
      exact le_antisymm ((mx i p).trans z.ge) (mn i p)
    rintro rfl
    exact hu
  refine ⟨u,?_⟩
  rw [one] at eq
  simp only [sum_singleton] at eq
  funext i
  have v := eq (i+1)
  rw [show i+1+u=i+u+1 by omega,date,pow_add,← mul_assoc,eq i,mul_assoc] at v
  have t := mul_left_cancel₀ (by exact_mod_cast dp : (D:ℤ)≠0) v
  rw [← pow_add] at t
  have a := (pow_right_strictMono₀ (by decide : (1:ℤ)<2)).injective t
  rw [Nat.add_comm u i]
  omega


open HLRestartSpike (Ones)

/-- There are arbitrarily late, arbitrarily long runs of 1s ending at 2. -/
def Twos (e : Seq) : Prop :=
  ∀ n, ∃ i, n ≤ i ∧ Ones e i n ∧ e (i+n)=2

theorem Twos.tail (h : Twos e) (j : ℕ) : Twos (fun i => e (j+i)) := by
  intro n
  obtain ⟨i,l,a,v⟩ := h (j+n)
  refine ⟨i,by omega,fun k x y => a _ (by omega) (by omega),?_⟩
  dsimp only
  rwa [show j+(i+n)=i+(j+n) by omega]

theorem Twos.pre (h : Twos (fun i => e (j+i))) : Twos e := by
  intro n
  obtain ⟨i,l,a,v⟩ := h n
  refine ⟨j+i,by omega,?_,by rwa [Nat.add_assoc]⟩
  intro k x y
  have q := a (k-j) (by omega) (by omega)
  dsimp only at q
  rwa [Nat.add_sub_of_le (by omega : j ≤ k)] at q

theorem Twos.cons (h : Twos e) (d : ℕ) : Twos (HLRestartPrice.cons d e) := by
  apply Twos.pre (j:=1)
  simpa only [Nat.add_comm 1,HLRestartPrice.cons] using h

theorem Twos.rich (h : Twos e) (hx : Marks x e) : Rich e := by
  intro n
  obtain ⟨m,hm,_,z⟩ := h n
  obtain ⟨i,t,a,v⟩ := h (m+n+1)
  let R := i+(m+n+1)
  let T := (range R).filter (fun j => 1 < e j)
  have ne : T.Nonempty :=
    ⟨m+n,mem_filter.mpr ⟨mem_range.mpr (by unfold R; omega),by omega⟩⟩
  let L := T.max' ne
  have left : L < R ∧ 1 < e L := by
    have q : L ∈ T := max'_mem T ne
    simpa [T] using q
  have low : m+n ≤ L := le_max' T _ (mem_filter.mpr
    ⟨mem_range.mpr (by unfold R; omega),by omega⟩)
  have high : L < i := by
    by_contra! u
    have := a L u left.1
    omega
  have vr : e R=2 := v
  refine ⟨L,R,by omega,by unfold R; omega,left.2,by omega,?_,of_two vr⟩
  intro j p q
  have b := hx.pos j
  by_contra u
  have s : j ∈ T := mem_filter.mpr ⟨mem_range.mpr q,by omega⟩
  exact p.not_ge (le_max' T j s)

theorem Twos.shift (h : Twos e) (s : Schedule x e p q d D w) :
    ∃ j, (fun i => w (i+1)-w i) = (fun i => e (j+i)) :=
  monomial s (h.rich s.marks)

def gate (P : Seq → Prop) (tail : ∀ {e}, P e → ∀ i, P (fun n => e (i+n))) :
    Test where
  holds e := Twos e ∧ P e
  tail := fun h i => ⟨h.1.tail i,tail h.2 i⟩
  signed := by
    intro x e p q d D w s h
    obtain ⟨i,eq⟩ := h.1.shift s
    rw [eq]
    exact ⟨h.1.tail i,tail h.2 i⟩

theorem stable (P : Seq → Prop) (tail : ∀ {e}, P e → ∀ i, P (fun n => e (i+n)))
    (pre : ∀ {e}, P e → ∀ j, P (cons j e)) : Prefix (gate P tail) :=
  fun h j => ⟨h.1.cons j,pre h.2 j⟩

#print axioms of_two
#print axioms propagate
#print axioms cancel
#print axioms nondrop
#print axioms no_span
#print axioms monomial
#print axioms Twos.tail
#print axioms Twos.pre
#print axioms Twos.cons
#print axioms Twos.rich
#print axioms Twos.shift
#print axioms stable

end CollatzConjecture.HLFlatPrimitive
