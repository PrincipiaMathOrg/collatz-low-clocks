import Collatz.Community.Ledger.ShortcutBasics
import Mathlib.Data.Finset.Prod

namespace CollatzConjecture.PairedClock

variable {α : Type*}

/-- A forward path can be restarted at its last visit to the target, keeping
    its original source when it has made no visit. -/
private theorem last_segment (f : α → α) (F R : Finset α) {y : α} (hy : y∈F) (j : ℕ) :
    ∃ s, (s∈R ∨ s∈F) ∧ ∃ n : ℕ, f^[n] s=f^[j] y ∧
      ∀ a : ℕ, 0<a → a≤n → f^[a] s∉R := by
  induction j with
  | zero => exact ⟨y,Or.inr hy,0,rfl,by omega⟩
  | succ j ih =>
    by_cases hit : f^[j+1] y∈R
    · exact ⟨f^[j+1] y,Or.inl hit,0,rfl,by omega⟩
    obtain ⟨s,hs,n,p,h⟩ := ih
    have step : f^[n+1] s=f^[j+1] y := by rw [Function.iterate_succ_apply',p,
      Function.iterate_succ_apply']
    refine ⟨s,hs,n+1,step,?_⟩
    intro a ha an
    rcases Nat.lt_or_eq_of_le an with prev|rfl
    · exact h a ha (by omega)
    · rwa [step]

/-- A finite set of terminal positions controls all visitor clocks. -/
theorem stops (f : α → α) (F R : Finset α) (D : ℕ) :
    ∃ Z : Finset α, Z.card ≤ R.card+D*(R.card+F.card) ∧
      ∀ x, (∃ y∈F, ∃ j : ℕ, f^[j] y=x) →
        (∃ i : ℕ, i≤D ∧ f^[i] x∈R) → x∈Z := by
  classical
  let ret (s : α) : ℕ := if h : ∃ a : ℕ, 0<a ∧ f^[a] s∈R then Nat.find h else 0
  let off (v : ℕ × α) := f^[ret v.2-(v.1+1)] v.2
  let pairs := Finset.range D ×ˢ (R∪F)
  refine ⟨R ∪ pairs.image off,?_,?_⟩
  · calc
      _ ≤ R.card+(pairs.image off).card := Finset.card_union_le _ _
      _ ≤ R.card+pairs.card := Nat.add_le_add_left Finset.card_image_le _
      _ ≤ R.card+D*(R.card+F.card) := by
        simp only [pairs,Finset.card_product,Finset.card_range]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Finset.card_union_le _ _)) _
  intro x hx hnext
  by_cases inR : x∈R
  · exact Finset.mem_union_left _ inR
  obtain ⟨y,hy,j,ex⟩ := hx
  obtain ⟨s,hs,n,p,clear⟩ := last_segment f F R hy j
  obtain ⟨i,iD,hi⟩ := hnext
  have ei : 0 < i := by
    by_contra! no
    rw [show i=0 by omega,Function.iterate_zero_apply] at hi
    exact inR hi
  have p' : f^[n] s=x := p.trans ex
  have hit : 0 < i+n ∧ f^[i+n] s∈R :=
    ⟨by omega,by rwa [Function.iterate_add_apply,p']⟩
  have exists_hit : ∃ a : ℕ, 0<a ∧ f^[a] s∈R := ⟨i+n,hit⟩
  have r := Nat.find_spec exists_hit
  have minimal := Nat.find_min' exists_hit hit
  have afterN : n<Nat.find exists_hit := by
    by_contra! early
    exact clear _ r.1 early r.2
  have id : ret s=Nat.find exists_hit := dite_eq_left exists_hit
  apply Finset.mem_union_right
  apply Finset.mem_image.mpr
  refine ⟨(Nat.find exists_hit-n-1,s),Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (by dsimp; omega),Finset.mem_union.mpr hs⟩,?_⟩
  change f^[ret s-(Nat.find exists_hit-n-1+1)] s=x
  rwa [id,show Nat.find exists_hit-(Nat.find exists_hit-n-1+1)=n by omega]

/-- Any earlier primary meeting advances to clock i. The same finite set
    works simultaneously at every terminal clock up to D. -/
theorem terminal (f : α → α) (F R : Finset α) (D : ℕ) :
    ∃ Z : Finset α, Z.card ≤ R.card+D*(R.card+F.card) ∧
      ∀ i : ℕ, i≤D → ∀ x, (∃ k ≤ i, ∃ y∈F, ∃ j : ℕ, f^[j] y=f^[k] x) →
        f^[D] x∈R → f^[i] x∈Z := by
  obtain ⟨Z,hZ,cover⟩ := stops f F R D
  refine ⟨Z,hZ,?_⟩
  intro i iD x meeting inside
  obtain ⟨k,ki,y,hy,j,hj⟩ := meeting
  apply cover
  · refine ⟨y,hy,i-k+j,?_⟩
    rw [Function.iterate_add_apply,hj,←Function.iterate_add_apply,Nat.sub_add_cancel ki]
  · refine ⟨D-i,by omega,?_⟩
    rwa [←Function.iterate_add_apply,Nat.sub_add_cancel iD]

#print axioms stops
#print axioms terminal
end CollatzConjecture.PairedClock

/-!
# A deterministic upper bound on the number of exceptional starting points

A single exponential moment suffices. No assumptions are made on
the number of distinct states along a forward orbit.
-/
namespace CollatzConjecture.PairedClock
open Finset
local notation "T" => shortcutStep
local notation "O" => shortcutOddCount
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 6000

private theorem weight (h k b : ℕ) :
    (((range (2^h*b)).filter (fun n => k ≤ O h n)).card : ℚ) * (3/2:ℚ)^k ≤
      b * (5/2:ℚ)^h := by
  let a:ℚ:=3/2
  let all:=range (2^h*b)
  let E:=all.filter (fun n => k ≤ O h n)
  have ha : 1 ≤ a := by norm_num [a]
  calc
    _ = ∑ _n ∈ E, a^k := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ n ∈ E, a^O h n :=
      sum_le_sum fun _ hx => pow_le_pow_right₀ ha (mem_filter.mp hx).2
    _ ≤ ∑ n ∈ all, a^O h n :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by unfold a; positivity)
    _ = _ := by unfold all;rw [sum_shortcutOddCount_pow_dyadic, nsmul_eq_mul,
      show (1:ℚ)+a=5/2 by norm_num [a]]

theorem estimate (b : ℕ) (bp : 0 < b) :
    ((range (2^1152*b)).filter (fun n => 695 ≤ O 1152 n)).card < 2^1117*b := by
  let E:=((range (2^1152*b)).filter (fun n => 695 ≤ O 1152 n))
  have small : (5/2:ℚ)^1152 < 2^1117*(3/2:ℚ)^695 := by decide +kernel
  have v : (E.card : ℚ) < 2^1117*b := by
    apply lt_of_mul_lt_mul_right _ (show (0:ℚ) ≤ (3/2)^695 by positivity)
    calc
      _ ≤ _ := weight 1152 695 b
      _ < (b:ℚ)*(2^1117*(3/2:ℚ)^695) := mul_lt_mul_of_pos_left small (by positivity)
      _ = _ := by rw [←mul_assoc,mul_comm (b:ℚ)]
  exact_mod_cast v

theorem rare (M : ℕ) (big : 2^1152 ≤ M) :
    2^34*((range (M+1)).filter (fun n => M/2^50 < T^[1152] n)).card < M := by
  let b:=M/2^1152+1
  have bp : 0 < b := by unfold b;omega
  have blo : M < 2^1152*b := by unfold b;omega
  have bhi : 2^1152*b ≤ 2*M := by unfold b;omega
  have sub : (range (M+1)).filter (fun n => M/2^50 < T^[1152] n) ⊆
      (range (2^1152*b)).filter (fun n => 695 ≤ O 1152 n) := by
    intro n hn
    obtain ⟨m,f⟩:=mem_filter.mp hn
    have l := mem_range.mp m
    have r : n < 2^1152*b := by omega
    refine mem_filter.mpr ⟨mem_range.mpr r,?_⟩
    by_contra! e
    have z:=(shortcutIterate_lt_slope_mul_iff 1152 n b).mpr r
    rw [shortcutSlope_eq_three_pow] at z
    have h := z.trans_le (Nat.mul_le_mul_right b
      (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : O 1152 n ≤ 694)))
    omega
  have w := (card_le_card sub).trans_lt (estimate b bp)
  omega

#print axioms rare
end CollatzConjecture.PairedClock

/-!
# Multiplicity of a shortcut iterate

At every step the even parent exists. The odd parent exists precisely
for targets congruent to two modulo three. Taking an odd parent consumes
one trit, so the count at depth i depends on at most i low trits.
-/

namespace CollatzConjecture.PairedClock
local notation "T" => shortcutStep

def mult : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n+1, z => mult n (2*z) + if z%3=2 then mult n ((2*z-1)/3) else 0

theorem fibers (i : ℕ) (X : Finset ℕ) (z : ℕ) :
    (X.filter (fun x => T^[i] x=z)).card ≤ mult i z := by
  induction i generalizing z with
  | zero =>
    have h : X.filter (fun x => T^[0] x=z) ⊆ {z} := by
      intro x hx
      exact Finset.mem_singleton.mpr (Finset.mem_filter.mp hx).2
    exact (Finset.card_le_card h).trans (by simp [mult])
  | succ i ih =>
    rw [mult]
    split
    next odd =>
      let A := X.filter (fun x => T^[i] x=2*z)
      let B := X.filter (fun x => T^[i] x=(2*z-1)/3)
      have h : X.filter (fun x => T^[i+1] x=z) ⊆ A ∪ B := by
        intro x hx
        obtain ⟨hx,e⟩ := Finset.mem_filter.mp hx
        rw [Function.iterate_succ_apply',shortcutStep_eq_iff_parents] at e
        rcases e with e|⟨_,e⟩
        · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨hx,e⟩))
        · exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨hx,e⟩))
      exact (Finset.card_le_card h).trans
        ((Finset.card_union_le A B).trans (Nat.add_le_add (ih _) (ih _)))
    next other =>
      rw [Nat.add_zero]
      refine le_trans (Finset.card_le_card ?_) (ih _)
      intro x hx
      obtain ⟨hx,e⟩ := Finset.mem_filter.mp hx
      rw [Function.iterate_succ_apply',shortcutStep_eq_iff_parents] at e
      exact Finset.mem_filter.mpr ⟨hx,e.resolve_right (fun bad => other bad.1)⟩

theorem mult_add (i z k : ℕ) : mult i (z+3^i*k) = mult i z := by
  induction i generalizing z k with
  | zero => rfl
  | succ i ih =>
    have d : 3^(i+1)*k=3*(3^i*k) := by rw [pow_succ]; ring
    have shift : 2*(z+3^(i+1)*k)=2*z+3^i*(6*k) := by rw [d]; ring
    have trit : (z+3^(i+1)*k)%3=z%3 := by rw [d,Nat.add_mul_mod_self_left]
    simp only [mult, trit, shift, ih]
    by_cases h : z%3=2
    · have eq : (2*z+3^i*(6*k)-1)/3=(2*z-1)/3+3^i*(2*k) := by
        rw [show 3^i*(6*k)=3*(3^i*(2*k)) by ring]
        omega
      rw [eq,ih]
    · simp only [h, ite_false]

theorem mult_mod (i z : ℕ) : mult i z = mult i (z%3^i) := by
  have h := mult_add i (z%3^i) (z/3^i)
  rwa [Nat.mod_add_div] at h

#print axioms fibers
#print axioms mult_mod
end CollatzConjecture.PairedClock

/-!
# Uniform inverse multiplicity in eleven shortcut steps

Knowing t input trits is enough for a branch until it spends t odd
inverses. At that point use the binary-tree bound on the unresolved
subtree. Split the input class only when this upper bound exceeds 64.
-/
namespace CollatzConjecture.PairedClock
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000


private theorem binary_bound (n z : ℕ) : mult n z ≤ 2^n := by
  induction n generalizing z with
  | zero => simp [mult]
  | succ n ih =>
    rw [mult,pow_succ]
    have a := ih (2*z)
    have b := ih ((2*z-1)/3)
    split <;> omega

private def cap : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 1
  | n+1,t,z => if t=0 then 2^(n+1) else
      cap n t (2*z) + if z%3=2 then cap n (t-1) ((2*z-1)/3) else 0

private theorem cap_ok (n t z k : ℕ) : mult n (z+3^t*k) ≤ cap n t z := by
  induction n generalizing t z k with
  | zero => simp [mult,cap]
  | succ n ih =>
    cases t with
    | zero =>
      rw [cap,ite_eq_left rfl]
      exact binary_bound _ _
    | succ t =>
      have a : (z+3^(t+1)*k)%3 = z%3 := by
        rw [pow_succ',mul_assoc]
        omega
      have b : 2*(z+3^(t+1)*k)=2*z+3^(t+1)*(2*k) := by ring
      rw [mult,cap,ite_eq_right (Nat.succ_ne_zero _),a,b]
      apply Nat.add_le_add (ih _ _ _)
      split
      · rw [show (2*z+3^(t+1)*(2*k)-1)/3=(2*z-1)/3+3^t*(2*k) by
          rw [pow_succ',mul_assoc]
          omega]
        exact ih _ _ _
      exact le_rfl

private def tree : ℕ → ℕ → ℕ → Bool
  | 0,t,z => decide (cap 11 t z ≤ 64)
  | r+1,t,z =>
    if cap 11 t z ≤ 64 then true else
      tree r (t+1) z && tree r (t+1) (z+3^t) && tree r (t+1) (z+2*3^t)

private theorem tree_ok {r t z : ℕ} (ok : tree r t z = true) (k : ℕ) :
    mult 11 (z+3^t*k) ≤ 64 := by
  induction r generalizing t z k with
  | zero =>
    rw [tree,decide_eq_true_eq] at ok
    exact (cap_ok _ _ _ _).trans ok
  | succ r ih =>
    rw [tree] at ok
    split at ok
    · exact (cap_ok _ _ _ _).trans (by assumption)
    rw [Bool.and_eq_true,Bool.and_eq_true] at ok
    have e : z+3^t*k=z+3^t*(k%3)+3^(t+1)*(k/3) := by
      calc
        _ = z+3^t*(k%3+3*(k/3)) := by rw [Nat.mod_add_div]
        _ = _ := by rw [pow_succ]; ring
    rw [e]
    rcases (show k%3=0 ∨ k%3=1 ∨ k%3=2 by omega) with u|u|u
    · rw [u,mul_zero,add_zero]
      exact ih ok.1.1 _
    · rw [u,mul_one]
      exact ih ok.1.2 _
    rw [u,Nat.mul_comm (3^t) 2]
    exact ih ok.2 _

private theorem root_ok : tree 9 0 0 = true := by decide +kernel

theorem eleven_all (z : ℕ) : mult 11 z ≤ 64 := by
  simpa only [pow_zero,one_mul,zero_add] using tree_ok root_ok z

theorem eleven (z : ℕ) (_h : z<3^11) : mult 11 z ≤ 64 := eleven_all z

#print axioms eleven_all
#print axioms eleven
end CollatzConjecture.PairedClock
namespace CollatzConjecture.PairedClock
open Finset
local notation "T" => shortcutStep

/-- Uniform inverse bounds multiply over consecutive intervals. -/
theorem mult_block {n C : ℕ} (h : ∀ z, mult n z ≤ C) (j z : ℕ) :
    mult (n+j) z ≤ C * mult j z := by
  induction j generalizing z with
  | zero => simpa [mult] using h z
  | succ j ih =>
    rw [← Nat.add_assoc]
    by_cases e : z%3=2
    · simp only [mult,e,ite_true,mul_add]
      exact Nat.add_le_add (ih _) (ih _)
    · simp only [mult,e,ite_false,add_zero]
      exact ih _

theorem mult_blocks (k z : ℕ) : mult (11*k) z ≤ 64^k := by
  induction k generalizing z with
  | zero => simp [mult]
  | succ k ih =>
    rw [Nat.mul_succ,pow_succ]
    exact (mult_block ih 11 z).trans (Nat.mul_le_mul_left _ (eleven_all z))

/-- Inverse multiplicity cannot decrease with the allowed depth. -/
theorem mult_mono (z : ℕ) : Monotone (fun n => mult n z) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing z with
  | zero =>
    change mult 0 z ≤ mult 1 z
    simp only [mult]
    omega
  | succ n ih =>
    change mult (n+1) z ≤ mult (n+1+1) z
    rw [mult]
    conv => rhs; rw [mult]
    split
    · exact Nat.add_le_add (ih _) (ih _)
    · exact Nat.add_le_add (ih _) le_rfl

theorem pull_of_bound (i L : ℕ) (h : ∀ z, mult i z ≤ L) (X Z : Finset ℕ) :
    (X.filter (fun x => T^[i] x ∈ Z)).card ≤ L * Z.card := by
  let U := fun z : ℕ => X.filter (fun x => T^[i] x=z)
  have sub : X.filter (fun x => T^[i] x ∈ Z) ⊆ Z.biUnion U := by
    intro x hx
    obtain ⟨hx,hz⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨_,hz,mem_filter.mpr ⟨hx,rfl⟩⟩
  calc
    _ ≤ (Z.biUnion U).card := card_le_card sub
    _ ≤ ∑ z ∈ Z, (U z).card := card_biUnion_le
    _ ≤ ∑ _z ∈ Z, L := sum_le_sum fun z _ => (fibers i X z).trans (h z)
    _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]

theorem pull (k : ℕ) (X Z : Finset ℕ) :
    (X.filter (fun x => T^[11*k] x ∈ Z)).card ≤ 64^k * Z.card :=
  pull_of_bound _ _ (mult_blocks k) X Z

#print axioms mult_mono
#print axioms pull
end CollatzConjecture.PairedClock

/-!
# Paying H by a bounded primary clock, with all visitor clocks allowed

By advancing an earlier meeting to the specified primary clock we can
reuse one terminal set across every eligible visitor and time. The
initial visitor cap is even relaxed to the full scale M.
-/
namespace CollatzConjecture.PairedClock
open Finset
local notation "T" => shortcutStep
set_option maxHeartbeats 4200000
set_option maxRecDepth 20000
set_option exponentiation.threshold 4800

noncomputable section
open scoped Classical

def Early (M i n : ℕ) : Prop := ∃ k ≤ i, ∃ j : ℕ,
  T^[k] n=T^[j] 1 ∨ ∃ p : ℕ, 0 < p ∧ 2^40*p ≤ M ∧ T^[k] n=T^[j] (2^63*p-5)

def paid (M i : ℕ) := (Icc 1 M).filter (Early M i)

theorem count (M k : ℕ) (big : 2^1152 ≤ M) (h : 11*k ≤ 1152) :
    ∃ E L : ℕ, 2^34*E < M ∧ L ≤ 1153*(M/2^50)+1152*(1+M/2^40) ∧
      (paid M (11*k)).card ≤ E+64^k*L := by
  let R:=Icc 1 (M/2^50)
  let F:=insert 1 ((Icc 1 (M/2^40)).image fun p => 2^63*p-5)
  let E:=(range (M+1)).filter (fun n => M/2^50 < T^[1152] n)
  obtain ⟨Z,e,a⟩ := terminal T F R 1152
  have r : R.card=M/2^50 := by simp [R,Nat.card_Icc]
  have f : F.card ≤ 1+M/2^40 := by
    unfold F
    apply (card_insert_le _ _).trans
    have u := card_image_le (f:=fun p:ℕ => 2^63*p-5) (s:=Icc 1 (M/2^40))
    rw [Nat.card_Icc] at u
    omega
  refine ⟨E.card,Z.card,rare M big,by omega,?_⟩
  let X:=Icc 1 M
  let G:=X.filter (fun n => T^[11*k] n ∈ Z)
  have sub : paid M (11*k) ⊆ E ∪ G := by
    intro n hn
    obtain ⟨m,i,w,j,q⟩ := mem_filter.mp hn
    obtain ⟨po,b⟩:=mem_Icc.mp m
    by_cases bad : M/2^50 < T^[1152] n
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_range.mpr (by omega),bad⟩))
    refine mem_union.mpr (.inr (mem_filter.mpr ⟨m,a _ h n ?_ ?_⟩))
    · rcases q with l|⟨p,o,s,l⟩
      · exact ⟨i,w,1,mem_insert_self _ _,j,l.symm⟩
      refine ⟨i,w,2^63*p-5,mem_insert_of_mem ?_,j,l.symm⟩
      exact mem_image.mpr ⟨p,mem_Icc.mpr ⟨o,by omega⟩,rfl⟩
    exact mem_Icc.mpr ⟨shortcutIterate_pos po _,le_of_not_gt bad⟩
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (pull k X Z) _))

theorem directly (M : ℕ) (big : 2^1152 ≤ M) :
    100000000000 * (paid M 0).card < 117*M := by
  obtain ⟨E,L,r,f,w⟩:=count M 0 big (by decide)
  change (paid M 0).card ≤ E+1*L at w
  omega

theorem forty_four (M : ℕ) (big : 2^1152 ≤ M) :
    1000 * (paid M 44).card < 19*M := by
  obtain ⟨E,L,r,f,w⟩:=count M 4 big (by decide)
  change (paid M 44).card ≤ E+64^4*L at w
  omega

#print axioms directly
#print axioms forty_four
end
end CollatzConjecture.PairedClock
