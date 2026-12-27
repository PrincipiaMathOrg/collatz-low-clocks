import Collatz.Community.Ledger.SparseBallotSurvival

/-! Exact weighted counts of finite binary words and their path events. -/
namespace CollatzConjecture.SparseBallot

open scoped BigOperators

def words : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n+1 => (words n).image (List.cons false) ∪ (words n).image (List.cons true)

@[simp] theorem mem_words {n : ℕ} {s : List Bool} : s ∈ words n ↔ s.length=n := by
  induction n generalizing s with
  | zero => simp [words]
  | succ n ih =>
    cases s with
    | nil => simp [words]
    | cons b s =>
      cases b <;> simp [words,List.cons.injEq,ih]

theorem sum_words_succ (F : List Bool → ℝ) (n : ℕ) :
    (∑ s ∈ words (n+1), F s)=
      (∑ s ∈ words n, F (false::s))+(∑ s ∈ words n, F (true::s)) := by
  have separate : Disjoint ((words n).image (List.cons false)) ((words n).image (List.cons true)) := by
    rw [Finset.disjoint_left]
    intro s hs ht
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨y,_,h⟩ := Finset.mem_image.mp ht
    simp at h
  rw [words,Finset.sum_union separate]
  rw [Finset.sum_image List.cons_injective.injOn,Finset.sum_image List.cons_injective.injOn]

theorem card_count_true (n k : ℕ) : ((words n).filter (fun s => s.count true=k)).card=n.choose k := by
  have totals (m r : ℕ) :
      (∑ s ∈ words m, if s.count true=r then (1:ℝ) else 0)=
        ((words m).filter (fun s => s.count true=r)).card := by
    rw [←Finset.sum_filter]
    simp
  induction n generalizing k with
  | zero =>
    cases k with
    | zero =>
      have all : ∀ s ∈ ({[]} : Finset (List Bool)), s.count true=0 := by
        intro s hs
        obtain rfl := Finset.mem_singleton.mp hs
        rfl
      rw [words,Finset.filter_true_of_mem all]
      simp
    | succ k => simp [words]
  | succ n ih =>
    have asReal : (((words (n+1)).filter (fun s => s.count true=k)).card:ℝ)=
        ((n+1).choose k:ℝ) := by
      rw [←totals,sum_words_succ]
      cases k with
      | zero =>
        simp [totals,ih]
      | succ k =>
        simp [totals,ih,Nat.choose_succ_succ,add_comm]
    exact_mod_cast asReal

namespace Walk

def bitWeight (w : Walk) (b : Bool) : ℝ := if b then w.p else 1-w.p

def step (w : Walk) (b : Bool) : ℝ := if b then w.right else w.left

def weight (w : Walk) (s : List Bool) : ℝ := (s.map w.bitWeight).prod

@[simp] theorem weight_nil (w : Walk) : w.weight []=1 := rfl

@[simp] theorem weight_cons (w : Walk) (b : Bool) (s : List Bool) :
    w.weight (b::s)=w.bitWeight b*w.weight s := rfl

theorem weight_nonneg (w : Walk) (s : List Bool) : 0 ≤ w.weight s := by
  induction s with
  | nil => simp
  | cons b s ih =>
    apply mul_nonneg _ ih
    cases b
    · exact sub_nonneg.mpr w.p_le_one
    · exact w.p_nonneg

theorem weight_append (w : Walk) (s t : List Bool) :
    w.weight (s++t)=w.weight s*w.weight t := by
  simp [weight,List.prod_append]

theorem weight_reverse (w : Walk) (s : List Bool) : w.weight s.reverse=w.weight s := by
  simp [weight,List.prod_reverse]

theorem weight_reversedWalk (w : Walk) (s : List Bool) : w.reversed.weight s=w.weight s := rfl

theorem weight_count (w : Walk) (s : List Bool) :
    w.weight s=w.p^(s.count true)*(1-w.p)^(s.length-s.count true) := by
  induction s with
  | nil => simp
  | cons b s ih =>
    have bound : s.count true ≤ s.length := List.count_le_length
    cases b with
    | false =>
      have same : (false::s).count true=s.count true := by simp
      have plus : s.length+1-s.count true=(s.length-s.count true)+1 := by omega
      rw [weight_cons,ih,same,List.length_cons,plus,pow_succ]
      simp only [bitWeight,Bool.false_eq_true,ite_false]
      ring
    | true =>
      simp [weight_cons,bitWeight,ih,pow_succ,mul_assoc,mul_comm]

def displacement (w : Walk) (s : List Bool) : ℝ := (s.map w.step).sum

@[simp] theorem displacement_nil (w : Walk) : w.displacement []=0 := rfl

@[simp] theorem displacement_cons (w : Walk) (b : Bool) (s : List Bool) :
    w.displacement (b::s)=w.step b+w.displacement s := rfl

theorem displacement_append (w : Walk) (s t : List Bool) :
    w.displacement (s++t)=w.displacement s+w.displacement t := by
  simp [displacement,List.sum_append]

theorem displacement_reverse (w : Walk) (s : List Bool) :
    w.displacement s.reverse=w.displacement s := by
  simp [displacement,List.sum_reverse]

theorem displacement_reversedWalk (w : Walk) (s : List Bool) :
    w.reversed.displacement s=-w.displacement s := by
  induction s with
  | nil => simp
  | cons b s ih =>
    rw [displacement_cons,displacement_cons,ih]
    cases b <;> simp [step,reversed,neg_add_rev,add_comm]

theorem displacement_count (w : Walk) (s : List Bool) :
    w.displacement s=((s.length:ℝ)-s.count true)*w.left+(s.count true:ℝ)*w.right := by
  induction s with
  | nil => simp
  | cons b s ih =>
    cases b <;> simp [step,ih] <;> ring

def Good (w : Walk) (x : ℝ) : List Bool → Prop
  | [] => 0 ≤ x
  | b::s => 0 ≤ x ∧ w.Good (x+w.step b) s

theorem good_iff_take (w : Walk) (x : ℝ) (s : List Bool) :
    w.Good x s ↔ ∀ i ≤ s.length, 0 ≤ x+w.displacement (s.take i) := by
  induction s generalizing x with
  | nil => simp [Good]
  | cons b s ih =>
    rw [Good,ih]
    constructor
    · rintro ⟨start,tail⟩ i hi
      cases i with
      | zero => simpa using start
      | succ i =>
        have h := tail i (by simpa using hi)
        simpa [List.take_succ_cons,add_assoc] using h
    · intro h
      refine ⟨by simpa using h 0 (by omega),?_⟩
      intro i hi
      simpa [List.take_succ_cons,add_assoc] using h (i+1) (by simpa using hi)

theorem good_append (w : Walk) (x : ℝ) (s t : List Bool) :
    w.Good x (s++t) ↔ w.Good x s ∧ w.Good (x+w.displacement s) t := by
  induction s generalizing x with
  | nil =>
    simp only [List.nil_append,Good,displacement_nil,add_zero]
    exact ⟨fun h => ⟨by simpa using (w.good_iff_take x t).mp h 0 (by omega), h⟩, And.right⟩
  | cons b s ih =>
    simp only [List.cons_append,Good,ih,displacement_cons,add_assoc]
    tauto

theorem good_reverse (w : Walk) {x y : ℝ} {s : List Bool}
    (good : w.Good x s) (endpt : x+w.displacement s=y) : w.reversed.Good y s.reverse := by
  rw [good_iff_take]
  intro i hi
  have pref := (w.good_iff_take x s).mp good (s.length-i) (by omega)
  rw [List.take_reverse,displacement_reversedWalk,displacement_reverse]
  have plus := w.displacement_append (s.take (s.length-i)) (s.drop (s.length-i))
  rw [List.take_append_drop] at plus
  linarith

noncomputable def mass (w : Walk) (n : ℕ) (P : List Bool → Prop) : ℝ := by
  classical
  exact ∑ s ∈ words n, if P s then w.weight s else 0

@[simp] theorem mass_zero (w : Walk) (P : List Bool → Prop) [Decidable (P [])] :
    w.mass 0 P=(if P [] then 1 else 0) := by
  classical
  by_cases h : P [] <;> simp [mass,words,h]

theorem mass_mono (w : Walk) (n : ℕ) {P Q : List Bool → Prop}
    (h : ∀ s ∈ words n, P s → Q s) : w.mass n P ≤ w.mass n Q := by
  classical
  unfold mass
  apply Finset.sum_le_sum
  intro s hs
  by_cases hp : P s
  · simp [hp,h s hs hp]
  · by_cases hq : Q s
    · simp [hp,hq,w.weight_nonneg]
    · simp [hp,hq]

theorem mass_congr (w : Walk) (n : ℕ) {P Q : List Bool → Prop}
    (h : ∀ s ∈ words n, P s ↔ Q s) : w.mass n P=w.mass n Q :=
  le_antisymm (w.mass_mono n (fun s hs => (h s hs).mp)) (w.mass_mono n (fun s hs => (h s hs).mpr))

theorem mass_nonneg (w : Walk) (n : ℕ) (P : List Bool → Prop) : 0 ≤ w.mass n P := by
  classical
  apply Finset.sum_nonneg
  intro s _
  by_cases h : P s <;> simp [h,w.weight_nonneg]

theorem mass_succ (w : Walk) (n : ℕ) (P : List Bool → Prop) :
    w.mass (n+1) P=(1-w.p)*w.mass n (fun s => P (false::s))+
      w.p*w.mass n (fun s => P (true::s)) := by
  classical
  unfold mass
  rw [sum_words_succ,Finset.mul_sum,Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro s _ <;> split <;> simp_all [bitWeight]

@[simp] theorem mass_true (w : Walk) (n : ℕ) : w.mass n (fun _ => True)=1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [mass_succ,ih,mul_one,mul_one,sub_add_cancel]

@[simp] theorem mass_false (w : Walk) (n : ℕ) : w.mass n (fun _ => False)=0 := by
  classical
  simp [mass]

theorem mass_le_one (w : Walk) (n : ℕ) (P : List Bool → Prop) : w.mass n P ≤ 1 :=
  (w.mass_mono n (Q := fun _ => True) (fun _ _ _ => trivial)).trans (le_of_eq (w.mass_true n))

theorem mass_split (w : Walk) (m n : ℕ) (P : List Bool → Prop) :
    w.mass (m+n) P=∑ s ∈ words m, w.weight s*w.mass n (fun t => P (s++t)) := by
  induction m generalizing P with
  | zero => simp [words]
  | succ m ih =>
    rw [Nat.succ_add,mass_succ,ih,ih,sum_words_succ,Finset.mul_sum,Finset.mul_sum]
    simp only [weight_cons,bitWeight,Bool.false_eq_true,ite_false,ite_true,List.cons_append,mul_assoc]

theorem mass_reverse (w : Walk) (n : ℕ) (P : List Bool → Prop) :
    w.mass n (fun s => P s.reverse)=w.mass n P := by
  classical
  unfold mass
  refine Finset.sum_bij (fun s _ => s.reverse) ?_ ?_ ?_ ?_
  · intro s hs
    simpa using hs
  · intro s hs t ht h
    exact List.reverse_injective h
  · intro t ht
    exact ⟨t.reverse,by simpa using ht,by simp⟩
  · intro s hs
    rw [w.weight_reverse]

theorem mass_reversedWalk (w : Walk) (n : ℕ) (P : List Bool → Prop) :
    w.reversed.mass n P=w.mass n P := rfl

theorem mass_good (w : Walk) (n : ℕ) (x : ℝ) :
    w.mass n (w.Good x)=w.survive n x := by
  classical
  induction n generalizing x with
  | zero =>
    by_cases hx : x < 0
    · simp [Good,survive,hx,not_le.mpr hx]
    · simp [Good,survive,hx,le_of_not_gt hx]
  | succ n ih =>
    rw [mass_succ,survive]
    by_cases hx : x < 0
    · have bad (b : Bool) : w.mass n (fun s => w.Good x (b::s))=0 := by
        rw [←w.mass_false n]
        exact w.mass_congr n (fun s _ => by simp [Good,not_le.mpr hx])
      rw [bad,bad,ite_eq_left hx,mul_zero,mul_zero,add_zero]
    · have start (b : Bool) : w.mass n (fun s => w.Good x (b::s))=
          w.mass n (w.Good (x+w.step b)) :=
        w.mass_congr n (fun s _ => by simp [Good,le_of_not_gt hx])
      rw [start,start,ih,ih,ite_eq_right hx]
      rfl

theorem mass_count (w : Walk) (n k : ℕ) :
    w.mass n (fun s => s.count true=k)=(n.choose k:ℝ)*w.p^k*(1-w.p)^(n-k) := by
  classical
  calc
    _ = (∑ s ∈ words n, if s.count true=k then (1:ℝ) else 0)*(w.p^k*(1-w.p)^(n-k)) := by
      rw [Finset.sum_mul]
      unfold mass
      apply Finset.sum_congr rfl
      intro s hs
      by_cases h : s.count true=k
      · simp [h,w.weight_count,mem_words.mp hs]
      · simp [h]
    _ = _ := by
      rw [←Finset.sum_filter]
      simp [card_count_true,mul_assoc]

end Walk

#print axioms Walk.mass_split
#print axioms Walk.mass_good
#print axioms Walk.mass_count
#print axioms Walk.good_reverse

end CollatzConjecture.SparseBallot
