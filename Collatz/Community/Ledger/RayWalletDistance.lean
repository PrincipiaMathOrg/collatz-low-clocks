import Collatz.Community.Ledger.Ray29PinnedBarrier
import Mathlib.Data.Finset.Card

/-! Finite path certificates for synchronous upper-arm comparisons. -/
namespace CollatzConjecture.RayWalletDistance
open NativeUpperPathAPI RaySynchronousPivot
open Ray29PinnedBarrier (label valid initial norm labels_match)
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000
set_option Elab.async false

variable {T : Type} {E : T → ℕ → T → Prop} {x y : T} {p : List ℕ}

/-- The exact code list with the successive labels exposed. -/
inductive Trace (E : T → ℕ → T → Prop) : T → List ℕ → T → Prop where
  | done (s : T) : Trace E s [] s
  | step {s u t : T} {i : ℕ} {w : List ℕ} :
      E s i u → Trace E u w t → Trace E s (i::w) t

variable {A : Array Form} {r h : ℕ} {s t : Form}

def Usable (A : Array Form) (a : Form) : Prop :=
  ∃ (i : ℕ) (b : Bool) (hi : i < A.size), a = side b A[i]

theorem record (G : Form → Prop) (tag : Form → T)
    (contact : ∀ a b, G a → G b → Match r h a b → tag a = tag b)
    (each : ∀ (i : ℕ) (hi : i < A.size) (b : Bool),
      G (side b A[i]) ∧ G (side (!b) A[i]) ∧
      E (tag (side b A[i])) (2*i + b.toNat) (tag (side (!b) A[i])))
    (hs : G s) (ht : G t) (ok : check A r h t s p = true) :
    Trace E (tag s) p (tag t) := by
  induction p generalizing s with
  | nil =>
    unfold check at ok
    rw [contact _ _ hs ht (of_decide_eq_true ok)]
    exact .done _
  | cons c w ih =>
    by_cases hi : c/2 < A.size
    · simp only [check,dite_eq_left hi,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨a,b,e⟩ := each (c/2) hi (c%2==1)
      rw [contact _ _ hs a ok.1]
      have eq : 2*(c/2)+(c%2==1).toNat=c := by
        by_cases h1 : c%2=1
        · simp [h1]; omega
        · have h0 : c%2=0 := by omega
          simp [h0]; omega
      rw [eq] at e
      exact .step e (ih b ok.2)
    · simp [check,hi] at ok

theorem rise (d : T → ℕ) (edge : ∀ x i y, E x i y → d y ≤ d x + 1)
    (w : Trace E x p y) : d y ≤ d x + p.length := by
  induction w with
  | done => simp
  | step a _ ih =>
    have b := edge _ _ _ a
    rw [List.length_cons]; omega

theorem fall (d : T → ℕ) (edge : ∀ x i y, E x i y → d x ≤ d y + 1)
    (w : Trace E x p y) : d x ≤ d y + p.length := by
  induction w with
  | done => simp
  | step a _ ih =>
    have b := edge _ _ _ a
    rw [List.length_cons]; omega

theorem head (diff : x ≠ y) (w : Trace E x p y) :
    ∃ c q z, p = c::q ∧ E x c z ∧ Trace E z q y := by
  cases w with
  | done => contradiction
  | step e a => exact ⟨_,_,_,rfl,e,a⟩

/-- Keep only arcs that could still fit a complete word of cost ≤ k. -/
theorem restrict (a b : T → ℕ) (k : ℕ) (F : T → ℕ → T → Prop)
    (fwd : ∀ x i y, E x i y → a y ≤ a x+1)
    (rev : ∀ x i y, E x i y → b x ≤ b y+1)
    (keep : ∀ x i y, E x i y → a x+1+b y ≤ k → F x i y)
    (w : Trace E x p y) (fit : a x + p.length + b y ≤ k) : Trace F x p y := by
  induction w with
  | done => exact .done _
  | step e t ih =>
    have left := fwd _ _ _ e
    have right := fall b rev t
    rw [List.length_cons] at fit
    exact .step (keep _ _ _ e (by omega)) (ih (by omega))

def Near (a b : ℕ) := a ≤ b+1 ∧ b ≤ a+1

/-- Match equality is needed only on endpoints that can occur. -/
theorem rank_gap (G : Form → Prop) (d : Form → ℕ)
    (contact : ∀ a b, G a → G b → Match r h a b → d a = d b)
    (good : ∀ a, Usable A a → G a)
    (cost : ∀ (i : ℕ) (hi : i<A.size), Near (d A[i]) (d (upper A[i])))
    (hs : G s) (ht : G t) (ok : check A r h t s p=true) :
    Nat.dist (d s) (d t) ≤ p.length := by
  have w : Trace (fun a _ b => Near a b) (d s) p (d t) := by
    refine record G d contact ?_ hs ht ok
    intro i hi b
    refine ⟨good _ ⟨i,b,hi,rfl⟩,good _ ⟨i,!b,hi,rfl⟩,?_⟩
    have k := cost i hi
    cases b
    · exact k
    · exact ⟨k.2,k.1⟩
  have up := rise id (fun _ _ _ e => e.2) w
  have down := fall id (fun _ _ _ e => e.1) w
  simp only [id] at up down
  unfold Nat.dist
  omega

theorem first_code (diff : ¬Match r h s t) (k : ℕ)
    (only : ∀ (i : ℕ) (hi : i<A.size) (b : Bool), Match r h s (side b A[i]) →
      2*i+b.toNat=k) (ok : check A r h t s p=true) : ∃ q, p=k::q := by
  cases p with
  | nil => unfold check at ok; exact (diff (of_decide_eq_true ok)).elim
  | cons c w =>
    by_cases hi : c/2 < A.size
    · simp only [check,dite_eq_left hi,Bool.and_eq_true,decide_eq_true_eq] at ok
      have v := only (c/2) hi (c%2==1) ok.1
      refine ⟨w,?_⟩
      suffices c=k by rw [this]
      by_cases h1 : c%2=1
      · simp [h1] at v; omega
      · have h0 : c%2=0 := by omega
        simp [h0] at v; omega
    · simp [check,hi] at ok

section Signed
variable {D U z Z : ℤ} {R H k : ℕ}

def launch (D U : ℤ) (g : Form) := probe g.e (initial g) D (2^g.e*U)
def Ready (D U : ℤ) (H k : ℕ) (g : Form) :=
  valid g ∧ returns D k ((step D)^[H] (launch D U g))

theorem signed (odd : D%2=1) (eq : U=D*r+2^h*z) (g : Form) (ok : valid g) :
    (step D)^[h] (launch D U g) = ev D z (label r h g) := by
  have ha : 2^g.e*U = D*(2^g.e*r)+2^(g.e+h)*z := by rw [eq,pow_add]; ring
  rw [← norm g ok,← transport odd ha]
  unfold launch probe
  rw [← Function.iterate_add_apply,Nat.add_comm]

theorem match_of_label (a : valid s) (b : valid t)
    (eq : label r h s = label r h t) : Match r h s t := by
  have hf := Int.ofNat_inj.mp (congrArg Prod.fst eq)
  have hs := Int.ofNat_inj.mp (congrArg Prod.snd eq)
  unfold Match Original54HeightOneBook.pair
  rw [pow_add (2:ℕ) s.e,pow_add (2:ℕ) t.e,Nat.mul_div_mul_right _ _ (by positivity : 0 < (2:ℕ)^h),
    Nat.mul_div_mul_right _ _ (by positivity : 0 < (2:ℕ)^h)]
  refine ⟨?_,?_,hf,hs⟩
  · rw [mul_right_comm,show 2^s.e*(s.s/2^s.e)=s.s from a]
  · rw [mul_right_comm,show 2^t.e*(t.s/2^t.e)=t.s from b]

theorem transfer (odd : D%2=1) (root : U=D*R+2^H*Z) (eq : U=D*r+2^h*z)
    (a : Ready D U H k s) (b : Ready D U H k t) (m : Match r h s t) :
    Match R H s t := by
  have early : (step D)^[h] (launch D U s) = (step D)^[h] (launch D U t) := by
    rw [signed odd eq _ a.1,signed odd eq _ b.1,labels_match m]
  have late : (step D)^[H] (launch D U s) = (step D)^[H] (launch D U t) := by
    apply persist a.2 b.2 h
    rw [← Function.iterate_add_apply,← Function.iterate_add_apply,Nat.add_comm h H,
      Function.iterate_add_apply,Function.iterate_add_apply,early]
  rw [signed odd root _ a.1,signed odd root _ b.1] at late
  exact match_of_label a.1 b.1 (RaySynchronousPivot.inject odd Z late)

/-- A common scalar return transfers every word, preserving its actual codes. -/
theorem replay (odd : D%2=1) (root : U=D*R+2^H*Z) (eq : U=D*r+2^h*z)
    (rows : ∀ a, Usable A a → Ready D U H k a)
    (a : Ready D U H k s) (b : Ready D U H k t) (ok : check A r h t s p=true) :
    check A R H t s p=true := by
  induction p generalizing s with
  | nil =>
    unfold check at ok ⊢
    exact decide_eq_true (transfer odd root eq a b (of_decide_eq_true ok))
  | cons c w ih =>
    by_cases hi : c/2<A.size
    · simp only [check,dite_eq_left hi,Bool.and_eq_true,decide_eq_true_eq] at ok ⊢
      exact ⟨transfer odd root eq a (rows _ ⟨c/2,_,hi,rfl⟩) ok.1,
        ih (rows _ ⟨c/2,_,hi,rfl⟩) ok.2⟩
    · simp [check,hi] at ok

def leaf : Tree → List ℕ → Prop
  | .done q, w => w=q
  | .fork l u, w => leaf l w ∨ leaf u w

/-- A signed address always picks a concrete leaf in a finite verified tree. -/
theorem branch (odd : D%2=1) (eq : U=D*r+2^h*z) {tree : Tree}
    (ok : verify A s t r h tree=true) :
    ∃ p r' h' z', leaf tree p ∧ U=D*(r':ℕ)+2^(h':ℕ)*(z':ℤ) ∧ check A r' h' t s p=true := by
  induction tree generalizing r h z with
  | done w => exact ⟨w,r,h,z,rfl,eq,ok⟩
  | fork l u il iu =>
    obtain ⟨ol,ou⟩ := Bool.and_eq_true_iff.mp ok
    by_cases ez : z%2=0
    · have a : U=D*r+2^(h+1)*(z/2) := by
        rw [eq,pow_succ,mul_assoc ((2:ℤ)^h),show 2*(z/2)=z by omega]
      obtain ⟨w,i,j,v,m,e,c⟩ := il a ol
      exact ⟨w,i,j,v,.inl m,e,c⟩
    · have a : U=D*((r+2^h:ℕ):ℤ)+2^(h+1)*((z-D)/2) := by
        rw [eq,Int.natCast_add,Int.natCast_pow,show ((2:ℕ):ℤ)=2 by rfl,pow_succ]
        have hz : 2*((z-D)/2)=z-D := by omega
        rw [mul_assoc ((2:ℤ)^h),hz]; ring
      obtain ⟨w,i,j,v,m,e,c⟩ := iu a ou
      exact ⟨w,i,j,v,.inr m,e,c⟩

theorem forced_leaf (odd : D%2=1) (root : U=D*R+2^H*Z)
    (rows : ∀ a, Usable A a → Ready D U H k a)
    (a : Ready D U H k s) (b : Ready D U H k t) {tree : Tree}
    (ok : verify A s t 0 0 tree=true) :
    ∃ p, leaf tree p ∧ check A R H t s p=true := by
  have eq : U=D*((0:ℕ):ℤ)+2^(0:ℕ)*U := by simp
  obtain ⟨p,i,j,v,m,e,c⟩ := branch odd eq ok
  exact ⟨p,m,replay odd root e rows a b c⟩
end Signed

#print axioms record
#print axioms restrict
#print axioms rank_gap
#print axioms first_code
#print axioms replay
#print axioms forced_leaf

def support (p : List ℕ) := (p.map (fun c => c/2)).toFinset

/-- One helper can cross at most one integer level. This also counts distinct
indices correctly if a code, or its reverse, occurs many times. -/
theorem levels (level : ℕ → ℕ) {a b : ℕ}
    (w : Trace (fun u c v => Near u v ∧ level (c/2)=min u v) a p b)
    (j : ℕ) (crossed : min a b ≤ j ∧ j < max a b) :
    ∃ c ∈ p, level (c/2)=j := by
  induction w with
  | done => omega
  | @step u v t c q e _ ih =>
    obtain ⟨⟨h1,h2⟩,e⟩ := e
    by_cases hit : min u v=j
    · exact ⟨c, List.mem_cons_self, e.trans hit⟩
    obtain ⟨i,hi,k⟩ := ih (by omega)
    exact ⟨i,List.mem_cons_of_mem _ hi,k⟩

theorem count (level : ℕ → ℕ) {a b : ℕ}
    (w : Trace (fun u c v => Near u v ∧ level (c/2)=min u v) a p b) :
    Nat.dist a b ≤ (support p).card := by
  let L := fun i => level i - min a b
  have sub : Finset.range (Nat.dist a b) ⊆ (support p).image L := by
    intro j hj
    have small := Finset.mem_range.mp hj
    unfold Nat.dist at small
    obtain ⟨c,hc,eq⟩ := levels level w (min a b+j) (by omega)
    apply Finset.mem_image.mpr
    refine ⟨c/2,?_,?_⟩
    · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨c,hc,rfl⟩)
    · change level (c/2)-min a b=j
      omega
  have le := (Finset.card_le_card sub).trans Finset.card_image_le
  rwa [Finset.card_range] at le

theorem distinct_gap (G : Form → Prop) (d : Form → ℕ)
    (contact : ∀ a b, G a → G b → Match r h a b → d a = d b)
    (good : ∀ a, Usable A a → G a)
    (cost : ∀ (i : ℕ) (hi : i<A.size), Near (d A[i]) (d (upper A[i])))
    (hs : G s) (ht : G t) (ok : check A r h t s p=true) :
    Nat.dist (d s) (d t) ≤ (support p).card := by
  let level (i : ℕ) := if h : i<A.size then min (d A[i]) (d (upper A[i])) else 0
  refine count level (record G d contact ?_ hs ht ok)
  intro i hi b
  refine ⟨good _ ⟨i,b,hi,rfl⟩,good _ ⟨i,!b,hi,rfl⟩,?_,?_⟩
  · have v := cost i hi
    cases b
    · exact v
    · exact ⟨v.2,v.1⟩
  · have idx : (2*i+b.toNat)/2=i := by cases b <;> simp; omega
    rw [idx]
    dsimp only [level]
    rw [dite_eq_left hi]
    cases b
    · rfl
    · exact min_comm _ _

#print axioms distinct_gap
end CollatzConjecture.RayWalletDistance
