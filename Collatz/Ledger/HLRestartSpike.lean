import Collatz.Ledger.HLUnboundedGaps

/-!
# An isolated output gap forces a monomial signed schedule

A long interval of output gaps equal to one contains a long
interval of input gaps equal to one, by bounded drift. Apply
the signed schedule to the difference of successive powers with
ratio two. A single isolated output impulse can only arise from
a filter whose least and greatest nonzero indices coincide.
-/

namespace CollatzConjecture.HLRestartSpike

open HLScopeFilter HLScopeLagScore HLScopeRange HLPriority HLRestartPrice
open HLScopeAdaptive Finset

variable {x e f w : Seq} {p q : Terms} {d D k n i j B a : ℕ}

def Pure (e : Seq) (d : ℕ) : Prop :=
  1 < d ∧ ∀ n, ∃ i, n ≤ i ∧ e i=d ∧
    ∀ j, i ≤ j+n → j ≤ i+n → j ≠ i → e j=1

theorem Pure.tail (h : Pure e d) (j : ℕ) : Pure (fun i => e (j+i)) d := by
  refine ⟨h.1,fun n => ?_⟩
  obtain ⟨i,p,v,t⟩ := h.2 (j+n)
  refine ⟨i-j,by omega,by dsimp; rwa [Nat.add_sub_of_le (by omega : j ≤ i)],fun l h₁ h₂ h₃ => ?_⟩
  exact t _ (by omega) (by omega) (by omega)

theorem Pure.pre (h : Pure (fun i => e (j+i)) d) : Pure e d := by
  refine ⟨h.1,fun n => ?_⟩
  obtain ⟨i,p,v,t⟩ := h.2 n
  refine ⟨j+i,by omega,v,fun l h₁ h₂ h₃ => ?_⟩
  have q := t (l-j) (by omega) (by omega) (by omega)
  dsimp only at q
  rwa [Nat.add_sub_of_le (by omega : j ≤ l)] at q

theorem Pure.cons {r : ℕ} (h : Pure (HLRestartPrice.cons r e) d) : Pure e d := by
  have t := h.tail 1
  have eq : (fun i => HLRestartPrice.cons r e (1+i))=e := by
    funext i
    rw [Nat.add_comm]
    rfl
  rwa [eq] at t

def Ones (e : Seq) (i n : ℕ) : Prop := ∀ j, i ≤ j → j < i+n → e j=1

theorem Ones.date_eq (h : Ones e i n) : date e (i+n)=date e i+n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [←Nat.add_assoc,date,h (i+n) (by omega) (by omega),
      ih (fun j l u => h j l (by omega)),Nat.add_assoc]

private theorem rise (hx : Marks x e) (i n : ℕ) :
    date e i+n ≤ date e (i+n) ∧
    (date e (i+n)=date e i+n → Ones e i n) := by
  induction n with
  | zero => exact ⟨le_rfl,fun _ _ a b => False.elim (by omega)⟩
  | succ n ih =>
    rw [←Nat.add_assoc i n 1,date]
    have p := hx.pos (i+n)
    refine ⟨by omega,fun u j l r => ?_⟩
    by_cases z : j=i+n
    · rw [z]; omega
    exact ih.2 (by omega) _ l (by omega)

theorem quiet (hx : Marks x e)
    (dr : ∀ i, date e i ≤ date f i+B ∧ date f i ≤ date e i+B)
    (w : Ones f a ((2*B+1)*k)) :
    ∃ j, a ≤ j ∧ j+k ≤ a+(2*B+1)*k ∧ Ones e j k := by
  by_contra! no
  have grow (n : ℕ) (t : n ≤ 2*B+1) :
      date e a+n*k+n ≤ date e (a+n*k) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have lo := ih (by omega)
      rw [Nat.succ_mul,←Nat.add_assoc a]
      have lim := Nat.mul_le_mul_right k t
      rw [Nat.succ_mul] at lim
      have y := no (a+n*k) (by omega) (by omega)
      have h := rise hx (a+n*k) k
      have g := mt h.2 y
      omega
  have g := grow (2*B+1) le_rfl
  have u := (dr (a+(2*B+1)*k)).1
  rw [w.date_eq] at u
  have z := (dr a).2
  omega

-- The coefficient expansion is local to HLUnboundedGaps. Use the same
-- elementary expansion to retain the min/max support witnesses here.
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

private theorem representation (s : Schedule x e p q d D w) :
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

private def impulse (z : Seq) (i : ℕ) := (2:ℤ)^z (i+1) - 2*2^z i

private theorem flat_iff (z : Seq) (i : ℕ) :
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

private theorem zero_iff (e : Seq) (i : ℕ) :
    impulse (date e) i=0 ↔ e i=1 := by rw [flat_iff,date,Nat.add_sub_cancel_left]

private theorem spikes (eq : ∀ i,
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

private theorem extend_one
    (rel : ∀ i, (∑ j ∈ S, c j*impulse (date e) (i+j))=(D:ℤ)*impulse w i)
    (hk : k ∈ S) (nz : c k ≠ 0) (flat : w (i+1)-w i=1)
    (others : ∀ j ∈ S, j ≠ k → e (i+j)=1) : e (i+k)=1 := by
  have h := rel i
  rw [sum_eq_single_of_mem k hk, (flat_iff _ _).mpr flat,mul_zero] at h
  · exact (zero_iff e _).mp ((mul_eq_zero.mp h).resolve_left nz)
  intro j hj ne
  rw [(zero_iff e _).mpr (others j hj ne),mul_zero]

theorem squeeze {L R m : ℕ} (hu : u ∈ S) (hv : v ∈ S)
    (mn : ∀ j ∈ S, u ≤ j) (mx : ∀ j ∈ S, j ≤ v) (nz : ∀ j ∈ S, c j ≠ 0)
    (eq : ∀ i, (∑ j ∈ S, c j*(2:ℤ)^date e (i+j))=(D:ℤ)*2^w i)
    (dp : D ≠ 0)
    (left : Ones e L (v+1)) (right : Ones e R (v+1)) (lo : L ≤ m) (hi : m < R)
    (flat : ∀ i, L ≤ i → i < R → i ≠ m → w (i+1)-w i=1)
    (sp : w (m+1)-w m ≠ 1) : u=v := by
  have rel := spikes eq
  have forward (k : ℕ) : L ≤ k → k < m+v → e k=1 := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro l r
      by_cases h : k < L+v
      · exact left k l (by omega)
      have t := extend_one rel hv (nz v hv) (flat (k-v) (by omega) (by omega) (by omega))
        (fun j hj ne => ih _ (by have := mx j hj; omega) (by omega)
          (by have := mx j hj; omega))
      rwa [Nat.sub_add_cancel (by omega : v ≤ k)] at t
  have back (d : ℕ) : m+d < R → ∀ k, R+u ≤ k+d → k ≤ R+v → e k=1 := by
    induction d with
    | zero =>
      intro q k l r
      exact right k (by omega) (by omega)
    | succ d ih =>
      intro q k l r
      by_cases z : R+u ≤ k+d
      · exact ih (by omega) _ z r
      have h := flat (R-(d+1)) (by omega) (by omega) (by omega)
      have t := extend_one rel hu (nz u hu) h
        (fun j hj ne => ih (by omega) _ (by have := mn j hj; omega)
          (by have := mx j hj; omega))
      rwa [show R-(d+1)+u=k by omega] at t
  by_contra ne
  have t := rel m
  have ht : ∀ j ∈ S, e (m+j)=1 := by
    intro j hj
    have p := mx j hj
    by_cases a : j=v
    · have b := mn j hj
      exact back (R-(m+1)) (by omega) _ (by omega) (by omega)
    exact forward _ (by omega) (by omega)
  rw [sum_eq_zero (fun j hj => by rw [(zero_iff e _).mpr (ht j hj),mul_zero])] at t
  exact sp ((flat_iff _ _).mp ((mul_eq_zero.mp t.symm).resolve_left (by exact_mod_cast dp)))

#print axioms Pure.tail
#print axioms Pure.pre
#print axioms quiet
#print axioms squeeze

theorem monomial (s : Schedule x e p q d D w) (h : Pure (fun i => w (i+1)-w i) k) :
    ∃ j, (fun i => w (i+1)-w i) = (fun i => e (j+i)) := by
  by_cases b : Bounded e
  swap
  · exact HLUnboundedGaps.monomial s b
  obtain ⟨B,dr⟩ := drift_signed s b
  obtain ⟨c,S,ne,nz,eq⟩ := representation s
  let u := S.min' ne
  let v := S.max' ne
  have hu : u ∈ S := min'_mem _ _
  have hv : v ∈ S := max'_mem _ _
  have mn : ∀ j ∈ S, u ≤ j := fun _ hj => min'_le _ _ hj
  have mx : ∀ j ∈ S, j ≤ v := fun _ hj => le_max' _ _ hj
  let N := (2*B+1)*(v+1)
  obtain ⟨m,hd,hit,flat⟩ := h.2 (N+1)
  obtain ⟨L,ll,lh,zl⟩ := quiet s.marks dr (a:=m-N) (k:=v+1)
    (fun j p q => flat j (by omega) (by omega) (by omega))
  obtain ⟨R,rl,rh,zr⟩ := quiet s.marks dr (a:=m+1) (k:=v+1)
    (fun j p q => flat j (by omega) (by omega) (by omega))
  have dp : D ≠ 0 := by
    rintro rfl
    exact (by decide : ¬ Nat.Coprime 0 2) s.oddD
  have z : u=v := squeeze hu hv mn mx nz eq dp zl zr (m:=m) (by omega)
    (by omega) (fun i l r q => flat i (by omega) (by omega) q)
    (by dsimp only at hit; rw [hit]; exact ne_of_gt h.1)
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

variable (H : ℕ → Prop)

def test (P : Seq → Prop) (tail : ∀ {e}, P e → ∀ i, P (fun n => e (i+n))) : Test where
  holds e := ∀ k, H k → Pure e k → P e
  tail := fun h i k hk z => tail (h k hk z.pre) i
  signed := by
    intro x e p q d D w s h k hk z
    obtain ⟨j,eq⟩ := monomial s z
    rw [eq] at z ⊢
    exact tail (h k hk z.pre) j

theorem stable (P : Seq → Prop) (tail : ∀ {e}, P e → ∀ i, P (fun n => e (i+n)))
    (pre : ∀ {e}, P e → ∀ j, P (cons j e)) : Prefix (test H P tail) :=
  fun h j k hk z => pre (h k hk z.cons) j

theorem accepts (P : Seq → Prop) (tail : ∀ {e}, P e → ∀ i, P (fun n => e (i+n))) :
    HLPrimePacket.Accepts (test H P tail) := by
  apply HLPrimePacket.of_shape
  intro y f b _ _ s
  change ∀ k, H k → Pure f k → P f
  intro k _ z
  obtain ⟨i,_,_,flat⟩ := z.2 5
  have p := flat (2*(i/2)+3) (by omega) (by omega) (by omega)
  have q := flat (2*(i/2)+5) (by omega) (by omega) (by omega)
  let a := i/2+1
  rw [show 2*(i/2)+3=2*a+1 by unfold a; omega,s.second] at p
  rw [show 2*(i/2)+5=2*(a+1)+1 by unfold a; omega,s.second] at q
  have := s.bit a
  omega

#print axioms monomial
#print axioms stable
#print axioms accepts

end CollatzConjecture.HLRestartSpike
