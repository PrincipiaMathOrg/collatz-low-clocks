import Collatz.Ledger.HLRestartSpike
import Collatz.Ledger.HLClippedClock

/-!
# The height before a long run of unit gaps decreases

Subtract twice the previous signed equation. At each nonunit gap
the resulting impulse has one more factor of two than the old date.
Propagate divisibility leftward through the coefficients at the right
end of a run, then compare at the left end.
-/

namespace CollatzConjecture.HLFlatHeight

open HLScopeFilter HLScopeLagScore HLScopeRange HLPriority HLRestartPrice
open HLRestartSpike Finset

variable {x e f w : Seq} {p q : Terms} {d D k n i j B a : ℕ}

private def coeff : Terms → ℕ → ℤ
  | [],_ => 0
  | (k,a)::p,j => (if j=k then (a:ℤ) else 0) + coeff p j

private theorem eval (h : Fits p d) (u : Seq) (i : ℕ) :
    (dot p u i:ℤ) = ∑ j ∈ range (d+1), coeff p j*(u (i+j):ℤ) := by
  induction p with
  | nil => simp [dot,coeff]
  | cons a p ih =>
    obtain ⟨k,a⟩ := a
    have hd : k ≤ d := h (k,a) (by simp)
    have ht : Fits p d := fun t m => h t (List.mem_cons_of_mem _ m)
    simp only [dot,coeff,Nat.cast_add,Nat.cast_mul,add_mul,sum_add_distrib,ih ht]
    simp [ite_mul,hd]

theorem representation (s : Schedule x e p q d D w) :
    ∃ (c : ℕ → ℤ) (S : Finset ℕ), S.Nonempty ∧ (∀ j ∈ S, c j ≠ 0) ∧
      ∀ i, (∑ j ∈ S, c j*(2:ℤ)^date e (i+j))=(D:ℤ)*2^w i := by
  let c (j : ℕ) := coeff p j - coeff q j
  let S := (range (d+1)).filter (fun j => c j ≠ 0)
  have eq (i : ℕ) : (∑ j ∈ S, c j*(2:ℤ)^date e (i+j))=(D:ℤ)*2^w i := by
    have a := eval s.fitsP (power e) i
    have b := eval s.fitsQ (power e) i
    rw [s.dates] at a
    simp only [power,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at a b
    have sub : (∑ j ∈ S, c j*(2:ℤ)^date e (i+j)) =
        ∑ j ∈ range (d+1), c j*(2:ℤ)^date e (i+j) := by
      apply sum_subset (filter_subset _ _)
      intro j m n
      have t : c j=0 := not_ne_iff.mp (fun r => n (mem_filter.mpr ⟨m,r⟩))
      rw [t,zero_mul]
    rw [sub]
    simp only [c,sub_mul,sum_sub_distrib,← a,← b]
    ring
  refine ⟨c,S,?_,fun _ a => (mem_filter.mp a).2,eq⟩
  by_contra z
  have a := eq 0
  have dp : D ≠ 0 := by
    rintro rfl
    exact (by decide : ¬ Nat.Coprime 0 2) s.oddD
  simp [not_nonempty_iff_eq_empty.mp z,dp] at a

variable {c : ℕ → ℤ} {S : Finset ℕ} {u v : ℕ}

def impulse (z : Seq) (i : ℕ) := (2:ℤ)^z (i+1) - 2*2^z i

theorem flat_iff (z : Seq) (i : ℕ) :
    impulse z i = 0 ↔ z (i+1)-z i=1 := by
  unfold impulse
  rw [sub_eq_zero,mul_comm (2:ℤ) (2^z i),←pow_succ]
  have inj : Function.Injective (fun n : ℕ => (2:ℤ)^n) :=
    (pow_right_strictMono₀ (by decide : (1:ℤ)<2)).injective
  constructor
  · intro h
    have p : z (i+1)=z i+1 := inj h
    omega
  intro h
  rw [show z (i+1)=z i+1 by omega]

theorem zero_iff (e : Seq) (i : ℕ) :
    impulse (date e) i=0 ↔ e i=1 := by rw [flat_iff,date,Nat.add_sub_cancel_left]

theorem spikes (eq : ∀ i,
    (∑ j ∈ S, c j*(2:ℤ)^date e (i+j))=(D:ℤ)*2^w i) (i : ℕ) :
    (∑ j ∈ S, c j*impulse (date e) (i+j))=(D:ℤ)*impulse w i := by
  calc
    _ = ∑ j ∈ S, (c j*2^date e (i+1+j)-2*(c j*2^date e (i+j))) := by
      apply sum_congr rfl
      intro j _
      unfold impulse
      rw [show i+1+j=i+j+1 by omega]
      ring
    _ = _ := by rw [sum_sub_distrib,←mul_sum,eq,eq]; unfold impulse; ring

variable {L R l r m : ℕ}

theorem factor (h : StrictMono w) (i : ℕ) :
    ∃ a : ℕ, impulse w i=(2:ℤ)^(w i+1)*a ∧ (w i+1<w (i+1) → Odd a) := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show w i+1 ≤ w (i+1) from h (Nat.lt_succ_self _))
  refine ⟨2^k-1,?_,?_⟩
  · unfold impulse
    rw [hk,pow_add,Nat.cast_sub (show 1≤(2:ℕ)^k by exact Nat.one_le_pow _ _ (by decide))]
    push_cast
    rw [pow_succ]
    ring
  intro big
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  rw [pow_succ,Nat.odd_iff]
  have : 0 < (2:ℕ)^j := by positivity
  omega

private theorem divi (h : StrictMono w) (i : ℕ) : (2:ℤ)^(w i+1) ∣ impulse w i := by
  obtain ⟨a,r,_⟩ := factor h i
  exact ⟨a,r⟩

private theorem strip (h : StrictMono w) (hit : w i+1<w (i+1))
    {C : ℤ} (v : (2:ℤ)^k ∣ C * impulse w i) : (2:ℤ)^k ∣ C * 2^(w i+1) := by
  obtain ⟨a,r,o⟩ := factor h i
  rw [r,←mul_assoc] at v
  exact (HLClippedClock.cop k (o hit)).dvd_of_dvd_mul_right v

private theorem rise (h : StrictMono w) (t : i≤j) : w i+(j-i)≤w j := by
  induction j, t using Nat.le_induction with
  | base => simp
  | succ j ij ih =>
    have : w j < w (j+1) := h (Nat.lt_succ_self j)
    omega

private theorem onward (h : StrictMono w) (hit : w i+1<w (i+1)) (t : i<j)
    {C : ℤ} (v : (2:ℤ)^k ∣ C * impulse w i) :
    (2:ℤ)^(k+(j-i)+1) ∣ C * impulse w j := by
  have a := strip h hit v
  have b := rise h (show i+1≤j from t)
  have l : w i+1+(j-i)+1≤w j+1 := by omega
  have q := dvd_trans (pow_dvd_pow (2:ℤ) l) (divi h j)
  rw [add_assoc (w i+1),pow_add] at q
  obtain ⟨z,r⟩ := q
  rw [r,←mul_assoc,←mul_assoc,add_assoc k,pow_add]
  exact dvd_mul_of_dvd_left (mul_dvd_mul a (dvd_refl _)) _

private def degree (w : Seq) (R v j : ℕ) := w (R-v)+(v-j)+1+(if j<v then 1 else 0)

private theorem sweep (h : StrictMono w) (t : StrictMono (date e))
    (mx : ∀ j ∈ S, j ≤ v)
    (eq : ∀ i, (∑ j ∈ S, c j*(2:ℤ)^date e (i+j))=(D:ℤ)*2^w i)
    (lo : v ≤ R) (flat : ∀ i, R-v ≤ i → i<R → e i=1)
    (rt : date e R+1<date e (R+1)) (rw' : w (R-v)+1<w (R-v+1))
    (n : ℕ) : ∀ j ∈ S, v-j=n → (2:ℤ)^degree w R v j ∣ c j * impulse (date e) R := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro j hj jn
    have hj' := mx j hj
    have lim : degree w R v j ≤ w (R-j)+1 := by
      unfold degree
      split
      · have a := rise h (show R-v+1 ≤ R-j by omega)
        omega
      · rw [show j=v by omega]
        omega
    have z := dvd_trans (pow_dvd_pow (2:ℤ) lim) (divi h (R-j))
    have all := dvd_mul_of_dvd_right z (D:ℤ)
    rw [←spikes eq,←sum_erase_add _ _ hj,Nat.sub_add_cancel (by omega : j≤R)] at all
    apply (dvd_add_right _).mp all
    apply dvd_sum
    intro a ha
    obtain ⟨ne,as⟩ := mem_erase.mp ha
    have al := mx a as
    rcases lt_or_gt_of_ne ne with lt|lt
    · rw [(zero_iff e _).mpr (flat _ (by omega) (by omega)),mul_zero]
      exact dvd_zero _
    have u := ih (v-a) (by omega) a as rfl
    have g := onward t rt (show R<R-j+a by omega) u
    refine dvd_trans (pow_dvd_pow (2:ℤ) ?_) g
    unfold degree
    split_ifs <;> omega

private theorem limit (h : StrictMono w) (big : w l+1<w (l+1))
    (odd : Odd D) (d : (2:ℤ)^k ∣ (D:ℤ)*impulse w l*2^n) : k ≤ w l+1+n := by
  obtain ⟨a,r,o⟩ := factor h l
  have b : (2:ℤ)^k ∣ (D:ℤ)*((a:ℤ)*2^(w l+1+n)) := by
    rw [r] at d
    rw [pow_add]
    convert d using 1
    ring
  have t := (HLClippedClock.cop k (o big)).dvd_of_dvd_mul_left
    ((HLClippedClock.cop k odd).dvd_of_dvd_mul_left b)
  have tl : (2:ℕ)^k ∣ (2:ℕ)^(w l+1+n) := by exact_mod_cast t
  exact (pow_right_strictMono₀ (by decide : (1:ℕ)<2)).le_iff_le.mp
    (Nat.le_of_dvd (by positivity) tl)

private theorem leftEdge (h : StrictMono w) (t : StrictMono (date e))
    (big : w l+1<w (l+1)) (rt : date e R+1<date e (R+1))
    (odd : Odd D) (lr : L<R) {C : ℤ} (q : C*impulse (date e) L = (D:ℤ)*impulse w l)
    (b : (2:ℤ)^k ∣ C * impulse (date e) R) : k ≤ w l+1+(date e R-date e L) := by
  have y := strip t rt b
  obtain ⟨a,z,_⟩ := factor t L
  apply limit h big odd
  rw [←q,z]
  convert dvd_mul_of_dvd_left y (a:ℤ) using 1
  rw [show date e R+1=date e L+1+(date e R-date e L) by have := t lr; omega,pow_add]
  ring

private theorem edge (h : StrictMono w) (hi : 1 < e (i+j)) {C : ℤ} (nz : C≠0)
    (p : C*impulse (date e) (i+j) = (D:ℤ)*impulse w i) : w i+1 < w (i+1) := by
  have t : impulse w i≠0 := by
    intro bad
    rw [bad,mul_zero] at p
    have := (zero_iff e _).mp ((mul_eq_zero.mp p).resolve_left nz)
    omega
  have a := mt (flat_iff w i).mpr t
  have b : w i < w (i+1) := h (Nat.lt_succ_self _)
  omega

/-- At every complete long run, the nonunit at its left strictly decreases
    while the length of the run drops by exactly the filter span. -/
theorem drop (h : StrictMono w) (t : StrictMono (date e)) (odd : Odd D)
    (hu : u ∈ S) (hv : v ∈ S) (mn : ∀ j ∈ S, u ≤ j) (mx : ∀ j ∈ S, j ≤ v)
    (nz : ∀ j ∈ S, c j ≠ 0)
    (eq : ∀ i, (∑ j ∈ S, c j*(2:ℤ)^date e (i+j))=(D:ℤ)*2^w i)
    (span : u < v) (lo : u≤L) (len : L+v < R)
    (lh : 1 < e L) (rh : 1 < e R) (flat : ∀ i, L < i → i < R → e i=1) :
    let f := fun i => w (i+1)-w i
    1 < f (L-u) ∧ f (L-u) < e L ∧ 1 < f (R-v) ∧
      ∀ i, L-u < i → i < R-v → f i=1 := by
  have left := spikes eq (L-u)
  rw [sum_eq_single_of_mem u hu (fun j hj ne => by
    rw [(zero_iff e _).mpr (flat _ (by have := mn j hj; omega)
      (by have := mx j hj; omega)),mul_zero])] at left
  have right := spikes eq (R-v)
  rw [sum_eq_single_of_mem v hv (fun j hj ne => by
    rw [(zero_iff e _).mpr (flat _ (by omega) (by have := mx j hj; omega)),mul_zero])] at right
  have hl := edge h (by rwa [Nat.sub_add_cancel lo]) (nz u hu) left
  have hr := edge h (by rwa [Nat.sub_add_cancel (by omega : v≤R)]) (nz v hv) right
  have rt : date e R+1 < date e (R+1) := by rw [date]; omega
  have z := sweep h t mx eq (by omega : v≤R)
    (fun _ a b => flat _ (by omega) b) rt hr (v-u) u hu rfl
  rw [Nat.sub_add_cancel lo] at left
  have bound := leftEdge h t hl rt odd (by omega : L < R) left z
  unfold degree at bound
  simp only [span, ↓reduceIte] at bound
  have ne : D≠0 := by rw [Nat.odd_iff] at odd; omega
  have d : date e R = date e L+e L+(R-(L+1)) := by
    have q : Ones e (L+1) (R-(L+1)) := fun i a b => flat _ (by omega) (by omega)
    have b := q.date_eq
    rwa [Nat.add_sub_of_le (by omega : L+1 ≤ R),date] at b
  have a := rise h (show L-u+1 ≤ R-v by omega)
  dsimp only
  refine ⟨by omega,by omega,by omega,?_⟩
  intro i li ir
  have p := spikes eq i
  rw [sum_eq_zero (fun j hj => by
    rw [(zero_iff e _).mpr (flat _ (by have := mn j hj; omega)
      (by have := mx j hj; omega)),mul_zero])] at p
  exact (flat_iff w i).mp ((mul_eq_zero.mp p.symm).resolve_left (by exact_mod_cast ne))

/-- Arbitrarily late, arbitrarily long complete runs of unit gaps
    with preceding gap at most k. -/
def Low (e : Seq) (k : ℕ) : Prop :=
  ∀ n, ∃ L R, n ≤ L ∧ L+n < R ∧ 1 < e L ∧ e L ≤ k ∧ 1 < e R ∧
    ∀ i, L < i → i < R → e i=1

theorem Low.two (q : Low e k) : 2 ≤ k := by
  obtain ⟨L,R,_,_,a,b,_⟩ := q 0
  omega

theorem Low.mono (q : Low e k) (le : k ≤ n) : Low e n := by
  intro i
  obtain ⟨L,R,a,b,c,d,h⟩ := q i
  exact ⟨L,R,a,b,c,d.trans le,h⟩

theorem Low.tail (q : Low e k) (j : ℕ) : Low (fun i => e (j+i)) k := by
  intro n
  obtain ⟨L,R,a,b,c,d,h,z⟩ := q (j+n)
  refine ⟨L-j,R-j,by omega,by omega,?_,?_,?_,fun i p q => z _ (by omega) (by omega)⟩
  · dsimp only
    rwa [Nat.add_sub_of_le (by omega : j≤L)]
  · dsimp only
    rwa [Nat.add_sub_of_le (by omega : j≤L)]
  · dsimp only
    rwa [Nat.add_sub_of_le (by omega : j≤R)]

theorem Low.pre (q : Low (fun i => e (j+i)) k) : Low e k := by
  intro n
  obtain ⟨L,R,a,b,c,d,h,z⟩ := q n
  refine ⟨j+L,j+R,by omega,by omega,c,d,h,?_⟩
  intro i l r
  have t := z (i-j) (by omega) (by omega)
  dsimp only at t
  rwa [Nat.add_sub_of_le (by omega : j ≤ i)] at t

theorem Low.cons (q : Low e k) (i : ℕ) : Low (HLRestartPrice.cons i e) k := by
  apply Low.pre (j:=1)
  simpa only [Nat.add_comm 1,HLRestartPrice.cons] using q

theorem dichotomy (s : Schedule x e p q d D w) :
    let f := fun i => w (i+1)-w i
    (∃ j, f = (fun i => e (j+i))) ∨ (∀ k, Low e k → Low f (k-1)) := by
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
  dsimp only
  by_cases z : u=v
  swap
  · right
    intro k t n
    obtain ⟨L,R,a,b,l,g,r,h⟩ := t (v+n)
    have lt : u<v := by have := mn v hv; omega
    obtain ⟨h₁,h₂,h₃,rest⟩ := drop s.inc s.marks.inc (Nat.coprime_two_right.mp s.oddD)
      hu hv mn mx nz eq lt (by omega : u≤L) (by omega : L+v<R) l r h
    exact ⟨L-u,R-v,by omega,by omega,h₁,by omega,h₃,rest⟩
  left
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

theorem Low.signed (t : Low e k) (s : Schedule x e p q d D w) :
    Low (fun i => w (i+1)-w i) k := by
  rcases dichotomy s with ⟨j,z⟩|h
  · rw [z]
    exact t.tail j
  exact (h k t).mono (by omega)

def test (k : ℕ) : Test where
  holds e := Low e k
  tail := Low.tail
  signed := fun s t => t.signed s

theorem stable (k : ℕ) : Prefix (test k) := fun h j => Low.cons h j

/-- At the first available height, any suffix property is preserved
    modulo a move to a strictly smaller height. -/
def gate (k : ℕ) (P : Seq → Prop) (tail : ∀ {e}, P e → ∀ i, P (fun n => e (i+n))) :
    Test where
  holds e := Low e (k-1) ∨ (Low e k ∧ P e)
  tail := by
    rintro e (a|⟨b,c⟩) i
    · exact .inl (a.tail i)
    exact .inr ⟨b.tail i,tail c i⟩
  signed := by
    rintro x e p q d D w s (a|⟨b,c⟩)
    · exact .inl (a.signed s)
    rcases dichotomy s with ⟨i,eq⟩|h
    · rw [eq]
      exact .inr ⟨b.tail i,tail c i⟩
    exact .inl (h k b)

theorem gate_stable (k : ℕ) (P : Seq → Prop)
    (tail : ∀ {e}, P e → ∀ i, P (fun n => e (i+n)))
    (pre : ∀ {e}, P e → ∀ j, P (cons j e)) : Prefix (gate k P tail) := by
  rintro e (a|⟨b,c⟩) i
  · exact .inl (a.cons i)
  exact .inr ⟨b.cons i,pre c i⟩

#print axioms drop
#print axioms Low.two
#print axioms Low.mono
#print axioms Low.tail
#print axioms Low.pre
#print axioms Low.cons
#print axioms dichotomy
#print axioms Low.signed
#print axioms stable
#print axioms gate_stable

end CollatzConjecture.HLFlatHeight
