import Collatz.Ledger.HLLeftFork

/-!
# Adjacent right forks preserve a gap exactly

If a common past has three extensions (a,b), (a+d,*), (a,b+d),
then a signed schedule still gives three such extensions with
the very same b. The orientation of d changes exactly when the
last coefficient is negative.
-/
namespace CollatzConjecture.HLScopeCorners

open HLScopeFilter HLScopeLagScore HLPriority HLLeftFork Finset

variable {e f w x : Seq} {p q : Terms} {d D v i j k n a b : ℕ}
variable {S : Finset ℕ} {c : ℕ → ℤ}

def gap (w : Seq) (n : ℕ) := w (n+1)-w n

def Same (e : Seq) (i j n : ℕ) := ∀ h<n, e (i+h)=e (j+h)

structure Corner (e : Seq) (n i j k : ℕ) : Prop where
  one : Same e i j n
  two : Same e i k (n+1)
  ne : e (i+n) ≠ e (j+n)
  eq : e (j+n)+e (i+n+1)=e (i+n)+e (k+n+1)

theorem Same.balance (h : Same e i j n) (m : ℕ) (hm : m≤n) :
    date e (i+m)+date e j=date e (j+m)+date e i := by
  induction m with
  | zero => simp [Nat.add_comm]
  | succ m ih =>
    have := ih (by omega)
    rw [← Nat.add_assoc,← Nat.add_assoc j,date,date,h m (by omega)]
    omega

theorem Same.align (h : Same e i j (n+v)) (r : Rows e w S c D)
    (nz : D≠0) (mx : ∀ a∈S, a≤v) (m : ℕ) (hm : m≤n) :
    w (i+m)+date e j=w (j+m)+date e i := by
  have t := r.sub (i+m) (j+m) (date e i) (date e j)
  have a := (mul_eq_zero.mp (t.trans (sum_eq_zero (fun b hb => by
    have z := h.balance (m+b) (by have := mx b hb; omega)
    rw [Nat.add_assoc,Nat.add_assoc j m b,z,sub_self,mul_zero])))).resolve_left
      (by exact_mod_cast nz)
  exact (pow_right_strictMono₀ (by decide : (1:ℤ)<2)).injective (sub_eq_zero.mp a)

theorem Same.image (h : Same e i j (n+v)) (r : Rows e w S c D)
    (nz : D≠0) (mx : ∀ a∈S, a≤v) : Same (gap w) i j n := by
  intro m hm
  have := h.align r nz mx m hm.le
  have u := h.align r nz mx (m+1) hm
  rw [← Nat.add_assoc,← Nat.add_assoc j] at u
  unfold gap
  omega

theorem Same.last (h : Same e i j (n+v)) (r : Rows e w S c D)
    (nz : D≠0) (mx : ∀ a∈S, a≤v) (mem : v∈S) (inc : StrictMono w) :
    (D:ℤ)*2^w (i+n)*(2^gap w (j+n)-2^gap w (i+n))=
      c v*2^date e (i+n+v)*(2^e (j+n+v)-2^e (i+n+v)) := by
  have z := r.sub (j+n+1) (i+n+1) (date e j) (date e i)
  rw [sum_eq_single_of_mem v mem (fun b hb ne => by
    have g := h.balance (n+1+b) (by have := mx b hb; omega)
    rw [show j+n+1+b=j+(n+1+b) by omega,show i+n+1+b=i+(n+1+b) by omega,
        g,sub_self,mul_zero])] at z
  have p := h.balance (n+v) le_rfl
  rw [← Nat.add_assoc,← Nat.add_assoc j] at p
  have u := h.align r nz mx n le_rfl
  have x : w (i+n) < w (i+n+1) := inc (by omega)
  have y : w (j+n) < w (j+n+1) := inc (by omega)
  have a : w (j+n+1)+date e i=w (i+n)+date e j+gap w (j+n) := by unfold gap; omega
  have b : w (i+n+1)+date e j=w (i+n)+date e j+gap w (i+n) := by unfold gap; omega
  have g : date e (j+n+1+v)+date e i=date e (i+n+v)+date e j+e (j+n+v) := by
    rw [show j+n+1+v=j+n+v+1 by omega,date]; omega
  have t : date e (i+n+1+v)+date e j=date e (i+n+v)+date e j+e (i+n+v) := by
    rw [show i+n+1+v=i+n+v+1 by omega,date]; omega
  rw [a,b,g,t] at z
  simp only [pow_add] at z
  apply mul_right_cancel₀ (show (2:ℤ)^date e j ≠ 0 from by positivity)
  linear_combination z

private theorem high {a b c d : ℕ} (lt : b<a)
    (q : (2:ℤ)^a-2^b=2^c-2^d) : a≤c := by
  have m := pow_right_strictMono₀ (by decide : (1:ℤ)<2)
  by_contra! bad
  have b1 := m.monotone (show b≤a-1 by omega)
  have c1 := m.monotone (show c≤a-1 by omega)
  have z := pow_succ (2:ℤ) (a-1)
  rw [Nat.sub_add_cancel (by omega : 1≤a)] at z
  have : 0<(2:ℤ)^d := by positivity
  omega

theorem diff_unique {a b c d : ℕ} (ne : c≠d)
    (q : (2:ℤ)^a-2^b=2^c-2^d) : a=c ∧ b=d := by
  have m := pow_right_strictMono₀ (by decide : (1:ℤ)<2)
  have main {a b c d : ℕ} (lt : d<c)
      (t : (2:ℤ)^a-2^b=2^c-2^d) : a=c ∧ b=d := by
    have h : (2:ℤ)^d<2^c := m lt
    have x : b<a := m.lt_iff_lt.mp (show (2:ℤ)^b<2^a by omega)
    have y := le_antisymm (high x t) (high lt t.symm)
    subst a
    exact ⟨rfl,m.injective (by omega)⟩
  rcases lt_or_gt_of_ne ne with h|h
  · have := main (a:=b) (b:=a) h (by omega)
    exact this.symm
  exact main h q

#print axioms Same.image
#print axioms Same.last
#print axioms diff_unique

private theorem orient {r s : ℤ} {a b x y : ℕ} (p : 0<r) (q : s≠0) (ne : x≠y)
    (h : r*(2^b-2^a)=s*(2^y-2^x)) :
    a≠b ∧ (a<b ↔ (0<s ↔ x<y)) := by
  have m := pow_right_strictMono₀ (by decide : (1:ℤ)<2)
  have u := sub_ne_zero.mpr (m.injective.ne ne.symm)
  constructor
  · intro e
    rw [e,sub_self,mul_zero] at h
    exact mul_ne_zero q u h.symm
  have h1 : a<b ↔ (2:ℤ)^a<2^b := m.lt_iff_lt.symm
  have h2 : x<y ↔ (2:ℤ)^x<2^y := m.lt_iff_lt.symm
  rw [h1,← sub_pos,← mul_pos_iff_of_pos_left p,h,mul_pos_iff,h2]
  change (2:ℤ)^y-2^x≠0 at u
  omega

private theorem match_gap {a b c x y z : ℕ} {p q : ℤ} (nz : p≠0) (ne : a≠b)
    (t : y+z=x+c) (g : p*(2^b-2^a)=q*(2^y-2^x))
    {l m : ℕ}
    (k : p*2^a*(2^m-2^l)=q*2^x*(2^c-2^z)) :
    l=z ∧ b+l=a+m := by
  have eq : (2:ℤ)^x*(2^c-2^z)=2^z*(2^y-2^x) := by
    rw [mul_sub,← pow_add,← t,pow_add]; ring
  have s : (2:ℤ)^(a+m)-2^(a+l)=2^(z+b)-2^(z+a) := by
    rw [pow_add,pow_add,pow_add,pow_add,← mul_sub,← mul_sub]
    apply mul_left_cancel₀ nz
    rw [← mul_assoc,k,mul_assoc q,eq,mul_left_comm p,g]
    ring
  have := diff_unique (by omega : z+b≠z+a) s
  omega

theorem Corner.image (h : Corner e (n+v) i j k) (r : Rows e w S c D)
    (nz : 0<D) (mx : ∀ a∈S, a≤v) (mem : v∈S) (inc : StrictMono w)
    (nc : c v≠0) :
    Corner (gap w) n i j k ∧ gap w (i+n+1)=e (i+(n+v)+1) ∧
      (gap w (i+n)<gap w (j+n) ↔ (0<c v ↔ e (i+(n+v))<e (j+(n+v)))) := by
  have h2 := h.two
  rw [show n+v+1=n+1+v by omega] at h2
  have l := h.one.last r nz.ne' mx mem inc
  have t := h2.last r nz.ne' mx mem inc
  have p : (0:ℤ)<D := by exact_mod_cast nz
  have p1 : (0:ℤ)<D*2^w (i+n) := by positivity
  have p2 : (0:ℤ)<2^date e (i+n+v) := by positivity
  have ne := h.ne
  rw [← Nat.add_assoc,← Nat.add_assoc j] at ne
  obtain ⟨df,sign⟩ := orient p1 (mul_ne_zero nc p2.ne') ne l
  rw [mul_pos_iff_of_pos_right p2,Nat.add_assoc j,Nat.add_assoc i n v] at sign
  have u : w (i+n+1)=w (i+n)+gap w (i+n) := by
    unfold gap
    exact (Nat.add_sub_of_le (inc (show i+n < i+n+1 by omega)).le).symm
  rw [← Nat.add_assoc i n 1,← Nat.add_assoc k n 1] at t
  rw [u,pow_add,← mul_assoc,show i+n+1+v=i+n+v+1 by omega,date,
    pow_add,← mul_assoc (c v)] at t
  have w0 := h.eq
  rw [← Nat.add_assoc,← Nat.add_assoc i n v,← Nat.add_assoc k n v,
    show k+n+v+1=k+n+1+v by omega] at w0
  obtain ⟨eq,pair⟩ := match_gap p1.ne' df w0 l t
  rw [Nat.add_assoc i n v] at eq
  exact ⟨⟨h.one.image r nz.ne' mx,h2.image r nz.ne' mx,df,pair⟩,eq,sign⟩

#print axioms Corner.image

def Double (e : Seq) := ∀ n, ∃ i j k u l m,
  Corner e n i j k ∧ Corner e n u l m ∧ e (i+n+1)≠e (u+n+1) ∧
  (e (i+n)<e (j+n) ↔ e (u+n)<e (l+n))

theorem Double.signed (h : Double e) (s : Schedule x e p q d D w) :
    Double (gap w) := by
  obtain ⟨c,S,ns,nz,r⟩ := HLFlatHeight.representation s
  let v := S.max' ns
  have hv : v∈S := max'_mem _ _
  have mx : ∀ a∈S, a≤v := fun _ ha => le_max' _ _ ha
  have dp : 0<D := (Nat.coprime_two_right.mp s.oddD).pos
  intro n
  obtain ⟨i,j,k,u,l,m,p1,p2,ne,si⟩ := h (n+v)
  obtain ⟨a,b,g⟩ := p1.image r dp mx hv s.inc (nz v hv)
  obtain ⟨d,e',f⟩ := p2.image r dp mx hv s.inc (nz v hv)
  exact ⟨i,j,k,u,l,m,a,d,by rwa [b,e'],by rw [g,f,si]⟩

theorem Corner.tail {l : ℕ} (h : Corner e (l+n) i j k) :
    Corner (fun t => e (l+t)) n i j k := by
  refine ⟨?_,?_,?_,?_⟩
  · intro a ha
    simpa only [Nat.add_assoc,Nat.add_left_comm l i,Nat.add_left_comm l j] using
      h.one (l+a) (by omega)
  · intro a ha
    simpa only [Nat.add_assoc,Nat.add_left_comm l i,Nat.add_left_comm l k] using
      h.two (l+a) (by omega)
  · simpa only [Nat.add_assoc,Nat.add_left_comm l i,Nat.add_left_comm l j] using h.ne
  simpa only [Nat.add_assoc,Nat.add_left_comm l i,Nat.add_left_comm l k,
    Nat.add_left_comm l j] using h.eq

theorem Double.tail (h : Double e) (b : ℕ) : Double (fun i => e (b+i)) := by
  intro n
  obtain ⟨i,j,k,u,l,m,p1,p2,ne,si⟩ := h (b+n)
  refine ⟨i,j,k,u,l,m,p1.tail,p2.tail,?_,?_⟩
  · simpa only [Nat.add_assoc,Nat.add_left_comm b i,Nat.add_left_comm b u] using ne
  simpa only [Nat.add_assoc,Nat.add_left_comm b i,Nat.add_left_comm b u,
    Nat.add_left_comm b j,Nat.add_left_comm b l] using si

theorem Corner.pre (h : Corner (fun i => e (a+i)) n i j k) :
    Corner e n (a+i) (a+j) (a+k) := by
  refine ⟨fun t ht => ?_,fun t ht => ?_,?_,?_⟩
  · simpa only [Nat.add_assoc] using h.one t ht
  · simpa only [Nat.add_assoc] using h.two t ht
  · simpa only [Nat.add_assoc] using h.ne
  simpa only [Nat.add_assoc] using h.eq

theorem Double.pre (h : Double (fun i => e (a+i))) : Double e := by
  intro n
  obtain ⟨i,j,k,u,l,m,p1,p2,ne,si⟩ := h n
  refine ⟨a+i,a+j,a+k,a+u,a+l,a+m,p1.pre,p2.pre,?_,?_⟩
  · simpa only [Nat.add_assoc] using ne
  simpa only [Nat.add_assoc] using si

theorem Double.big (h : Double e) (pos : ∀ i, 0<e i) (n : ℕ) :
    ∃ j, n≤j ∧ 2<e j := by
  obtain ⟨i,j,k,u,l,m,p1,p2,ne,si⟩ := h n
  by_contra! bad
  have b (a : ℕ) : n≤a → e a=1 ∨ e a=2 := fun l => by
    have := pos a
    have := bad a l
    omega
  have b1 := b (i+n) (by omega)
  have b2 := b (j+n) (by omega)
  have b3 := b (i+n+1) (by omega)
  have b4 := b (k+n+1) (by omega)
  have c1 := b (u+n) (by omega)
  have c2 := b (l+n) (by omega)
  have c3 := b (u+n+1) (by omega)
  have c4 := b (m+n+1) (by omega)
  have a1 := p1.ne
  have a2 := p2.ne
  have y := p1.eq
  have z := p2.eq
  omega

def test : Test where
  holds := Double
  tail := fun h i => h.tail i
  signed := fun s h => h.signed s

theorem stable : HLRestartPrice.Prefix test := by
  intro e h i
  apply Double.pre (a:=1)
  simpa only [Nat.add_comm 1,HLRestartPrice.cons] using (show Double e from h)

#print axioms Double.signed
#print axioms Double.tail
#print axioms Double.pre
#print axioms Double.big
#print axioms stable

end CollatzConjecture.HLScopeCorners
