import Collatz.Community.Ledger.HV18Clock
import Collatz.Community.Ledger.HV18Cylinders

/-! Exact first-stop cylinders for the canonical joint shell.
No incidence, survival, or equidistribution estimate is assumed. -/
set_option maxHeartbeats 1000000
namespace CollatzConjecture.JointShellPartition
attribute [local instance] Classical.propDecidable
open RestrictedMinima RestrictedMinima.Letter
open HV18TwistPaths HV18Lift HV18Rectangle RestrictedMinimaRunBounds

def cost (c : Letter → ℕ) : List Letter → ℕ
  | [] => 0
  | l::W => c l + cost c W

@[simp] theorem cost_binary (W : List Letter) : cost bcost W = binaryCost W := by
  induction W with
  | nil => rfl
  | cons l W ih => simp [cost, binaryCost, ih]

@[simp] theorem cost_ternary (W : List Letter) : cost tcost W = ternaryCost W := by
  induction W with
  | nil => rfl
  | cons l W ih => simp [cost, ternaryCost, ih]

theorem cost_append (c : Letter → ℕ) (V W : List Letter) :
    cost c (V++W) = cost c V+cost c W := by
  induction V with
  | nil => simp [cost]
  | cons l V ih => simp [cost, ih, Nat.add_assoc]

theorem cost_reverse (c : Letter → ℕ) (W : List Letter) :
    cost c W.reverse = cost c W := by
  induction W with
  | nil => rfl
  | cons l W ih => simp [List.reverse_cons, cost_append, cost, ih, Nat.add_comm]

/-- Recursive FIRST crossing, with the empty word at target zero. -/
inductive Stopped (c : Letter → ℕ) : ℕ → List Letter → Prop
  | zero : Stopped c 0 []
  | cons {t l W} : 0 < t → Stopped c (t-c l) W → Stopped c t (l::W)

theorem stopped_zero {c : Letter → ℕ} {W : List Letter}
    (h : Stopped c 0 W) : W = [] := by
  cases h with
  | zero => rfl
  | cons ht _ => omega

theorem stopped_proper_prefix {c : Letter → ℕ} {t : ℕ} {W : List Letter}
    (h : Stopped c t W) : ∀ i < W.length, cost c (W.take i) < t := by
  induction h with
  | zero => simp
  | @cons t l W ht hs ih =>
    intro i hi
    cases i with
    | zero => simpa only [List.take_zero,cost] using ht
    | succ i =>
      have hp := ih i (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hi)
      have hlt : c l < t := by
        by_contra hh
        have hz : t-c l=0 := by omega
        rw [hz] at hs
        have he := stopped_zero hs
        subst W
        simp at hi
      simp only [List.take_succ_cons,cost]
      omega

theorem stopped_bounds {c : Letter → ℕ} {M t : ℕ} {W : List Letter}
    (hc : ∀ l, 1 ≤ c l ∧ c l ≤ M) (h : Stopped c t W) :
    t ≤ cost c W ∧ cost c W < t+M ∧ W.length ≤ t := by
  induction h with
  | zero =>
    have hM := hc A
    simp only [cost, List.length_nil]
    omega
  | @cons t l W ht hs ih =>
    have hl := hc l
    by_cases hsmall : t ≤ c l
    · have hz : t-c l = 0 := by omega
      rw [hz] at hs
      have he := stopped_zero hs
      subst W
      simp only [cost, Nat.add_zero, List.length_cons, List.length_nil]
      omega
    · simp only [cost, List.length_cons]
      omega

inductive Trace (R : Letter → ℕ → ℕ → Prop) : List Letter → ℕ → ℕ → Prop
  | nil (x) : Trace R [] x x
  | cons {l W x y z} : R l x y → Trace R W y z → Trace R (l::W) x z

theorem trace_append {R : Letter → ℕ → ℕ → Prop} {V W : List Letter} {x y z}
    (h : Trace R V x y) (g : Trace R W y z) : Trace R (V++W) x z := by
  induction h with
  | nil => exact g
  | cons hs _ ih => exact .cons hs (ih g)

theorem path_trace {W : List Letter} {x y} (h : Path W x y) :
    Trace StepOK W x y := by
  induction h with
  | nil => exact .nil _
  | cons hs _ ih => exact .cons hs ih

theorem trace_path {W : List Letter} {x y} (h : Trace StepOK W x y) :
    Path W x y := by
  induction h with
  | nil => exact .nil _
  | cons hs _ ih => exact .cons hs ih

def reverseStep (l : Letter) (x y : ℕ) : Prop := StepOK l y x

theorem path_reverse_trace {W : List Letter} {x y} (h : Path W x y) :
    Trace reverseStep W.reverse y x := by
  induction h with
  | nil => exact .nil _
  | @cons l W x y z hs _ ih =>
    simpa only [List.reverse_cons] using trace_append ih (.cons hs (.nil x))

theorem reverse_trace_path {W : List Letter} {x y} (h : Trace reverseStep W x y) :
    Path W.reverse y x := by
  induction h with
  | nil => exact .nil _
  | @cons l W x y z hs _ ih =>
    simpa only [List.reverse_cons] using path_append ih (.cons hs (.nil x))

theorem forward_deterministic {l l' : Letter} {x y z : ℕ}
    (h : StepOK l x y) (g : StepOK l' x z) : l=l' ∧ y=z := by
  cases l <;> cases l' <;> simp only [StepOK] at h g <;> constructor <;> first | rfl | omega

theorem backward_deterministic {l l' : Letter} {x y z : ℕ}
    (h : reverseStep l x y) (g : reverseStep l' x z) : l=l' ∧ y=z := by
  cases l <;> cases l' <;> simp only [reverseStep, StepOK] at h g <;>
    constructor <;> first | rfl | omega

theorem extract_stop {R : Letter → ℕ → ℕ → Prop} {c : Letter → ℕ}
    {W : List Letter} {x y t : ℕ} (h : Trace R W x y) (ht : t ≤ cost c W) :
    ∃ V U z, W=V++U ∧ Stopped c t V ∧ Trace R V x z ∧ Trace R U z y := by
  induction h generalizing t with
  | nil x =>
    have he : t=0 := by simpa [cost] using ht
    subst t
    exact ⟨[],[],x,rfl,.zero,.nil x,.nil x⟩
  | @cons l W x z y hs h ih =>
    by_cases hz : t=0
    · subst t
      exact ⟨[],l::W,x,rfl,.zero,.nil x,.cons hs h⟩
    · have hh : t-c l ≤ cost c W := by
        change t ≤ c l+cost c W at ht
        omega
      obtain ⟨V,U,a,he,hv,hp,hq⟩ := ih hh
      exact ⟨l::V,U,a,by simp only [List.cons_append,he],.cons (by omega) hv,.cons hs hp,hq⟩

theorem stopped_unique {R : Letter → ℕ → ℕ → Prop} {c : Letter → ℕ}
    (hd : ∀ {l l' x y z}, R l x y → R l' x z → l=l' ∧ y=z)
    {t : ℕ} {V W : List Letter} {x y z : ℕ}
    (hs : Stopped c t V) (ht : Stopped c t W)
    (hp : Trace R V x y) (hq : Trace R W x z) : V=W ∧ y=z := by
  induction hs generalizing W x y z with
  | zero =>
    have he := stopped_zero ht
    subst W
    cases hp
    cases hq
    exact ⟨rfl,rfl⟩
  | @cons t l V hpos hv ih =>
    cases ht with
    | zero => omega
    | @cons _ l' W _ hw =>
      cases hp with
      | cons ha hp =>
        cases hq with
        | cons hb hq =>
          obtain ⟨hl,hx⟩ := hd ha hb
          subst l'
          subst_vars
          obtain ⟨he,hz⟩ := ih hw hp hq
          exact ⟨congrArg (l::·) he,hz⟩

theorem target_exists (K : ℕ) : ∃ t, 2^(5*K) ≤ 3^(2*t) := by
  refine ⟨5*K,?_⟩
  calc
    2^(5*K) ≤ 9^(5*K) := Nat.pow_le_pow_left (by decide) _
    _ = 3^(2*(5*K)) := by rw [pow_mul 3 2]; norm_num

noncomputable def target (K : ℕ) : ℕ := Nat.find (target_exists K)

theorem target_iff (K t : ℕ) : target K ≤ t ↔ 2^(5*K) ≤ 3^(2*t) := by
  constructor
  · intro h
    change Nat.find (target_exists K) ≤ t at h
    exact (Nat.find_spec (target_exists K)).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  · exact Nat.find_min' (target_exists K)

theorem target_le (K : ℕ) : target K ≤ 5*K := by
  apply Nat.find_min'
  calc
    2^(5*K) ≤ 9^(5*K) := Nat.pow_le_pow_left (by decide) _
    _ = 3^(2*(5*K)) := by rw [pow_mul 3 2]; norm_num

theorem target_zero : target 0 = 0 := by
  apply Nat.le_zero.mp
  apply (target_iff 0 0).mpr
  decide

theorem below_target_iff (K t : ℕ) : t < target K ↔ 3^(2*t) < 2^(5*K) := by
  simpa only [not_le] using not_congr (target_iff K t)

/-- Backward key R is read from u BACKWARDS; the actual history is R.reverse. -/
def Key (K : ℕ) (R F : List Letter) : Prop :=
  Stopped tcost (target K) R ∧ Stopped bcost K F

theorem key_bounds {K : ℕ} {R F : List Letter} (h : Key K R F) :
    K ≤ binaryCost F ∧ binaryCost F < K+3 ∧ F.length ≤ K ∧
    target K ≤ ternaryCost R ∧ ternaryCost R < target K+2 ∧ R.length ≤ target K := by
  have hf := stopped_bounds (c:=bcost) (M:=3) (by intro l; cases l <;> decide) h.2
  have hr := stopped_bounds (c:=tcost) (M:=2) (by intro l; cases l <;> decide) h.1
  simpa only [cost_binary,cost_ternary] using And.intro hf.1 (And.intro hf.2.1 (And.intro hf.2.2 hr))

theorem jointShell_iff_stopped (K u : ℕ) :
    JointShell K u ↔ 2^K ≤ u ∧ u < 2^(K+1) ∧
      ∃ R F, Key K R F ∧ Bilateral R.reverse F u := by
  constructor
  · rintro ⟨hl,hh,⟨F,v,hf,hfc⟩,V,w,hw,hv,hvc⟩
    obtain ⟨F',U,z,_he,hstop,hpre,_hrest⟩ := extract_stop (c:=bcost) (t:=K) (path_trace hf)
      (by simpa using hfc)
    obtain ⟨R,Q,a,_he',hrstop,hrpre,hrrest⟩ :=
      extract_stop (c:=tcost) (t:=target K) (path_reverse_trace hv)
        (by simpa only [cost_reverse,cost_ternary] using (target_iff K _).mpr hvc)
    have ha : 0 < a := hw.trans_le (path_le (reverse_trace_path hrrest))
    exact ⟨hl,hh,R,F',⟨hrstop,hstop⟩,⟨a,ha,reverse_trace_path hrpre⟩,z,trace_path hpre⟩
  · rintro ⟨hl,hh,R,F,hkey,⟨⟨w,hw,hp⟩,v,hf⟩⟩
    have hb := key_bounds hkey
    exact ⟨hl,hh,⟨F,v,hf,hb.1⟩,R.reverse,w,hw,hp,
      (target_iff K _).mp (by simpa only [←cost_ternary,cost_reverse] using hb.2.2.2.1)⟩

theorem key_disjoint {K u : ℕ} {R F R' F' : List Letter}
    (h : Key K R F) (h' : Key K R' F')
    (p : Bilateral R.reverse F u) (p' : Bilateral R'.reverse F' u) : R=R' ∧ F=F' := by
  obtain ⟨⟨w,_hw,hp⟩,v,hf⟩ := p
  obtain ⟨⟨w',_hw',hp'⟩,v',hf'⟩ := p'
  constructor
  · exact (stopped_unique (R:=reverseStep) (fun ha hb => backward_deterministic ha hb) h.1 h'.1
      (by simpa only [List.reverse_reverse] using path_reverse_trace hp)
      (by simpa only [List.reverse_reverse] using path_reverse_trace hp')).1
  · exact (stopped_unique (R:=StepOK) (fun ha hb => forward_deterministic ha hb) h.2 h'.2 (path_trace hf) (path_trace hf')).1

noncomputable def words : ℕ → Finset (List Letter)
  | 0 => {[]}
  | n+1 => {[]} ∪ (words n).biUnion (fun W => {A::W,B::W})

@[simp] theorem mem_words (n : ℕ) (W : List Letter) : W ∈ words n ↔ W.length ≤ n := by
  classical
  induction n generalizing W with
  | zero => simp [words,List.length_eq_zero_iff]
  | succ n ih =>
    cases W with
    | nil => simp [words]
    | cons l W =>
      simp only [words,Finset.mem_union,Finset.mem_singleton,Finset.mem_biUnion,
        Finset.mem_insert,List.cons.injEq,List.length_cons]
      cases l <;> simp [ih]

noncomputable def keys (K : ℕ) : Finset (List Letter × List Letter) := by
  classical
  exact ((words (target K)) ×ˢ (words K)).filter (fun k => Key K k.1 k.2)

@[simp] theorem mem_keys (K : ℕ) (R F : List Letter) : (R,F) ∈ keys K ↔ Key K R F := by
  classical
  simp only [keys,Finset.mem_filter,Finset.mem_product,mem_words]
  exact ⟨fun h => h.2,fun h => ⟨⟨(key_bounds h).2.2.2.2.2,(key_bounds h).2.2.1⟩,h⟩⟩

noncomputable def cell (K : ℕ) (k : List Letter × List Letter) : Finset ℕ := by
  classical
  exact (Finset.Ico (2^K) (2^(K+1))).filter (Bilateral k.1.reverse k.2)

noncomputable def shell (K : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (2^(K+1))).filter (JointShell K)

theorem finite_partition (K : ℕ) : shell K = (keys K).biUnion (cell K) := by
  classical
  ext u
  simp only [shell,Finset.mem_filter,Finset.mem_range,Finset.mem_biUnion,
    cell,Finset.mem_Ico]
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨hl,hh,R,F,hk,hb⟩ := (jointShell_iff_stopped K u).mp h
    exact ⟨(R,F),(mem_keys K R F).mpr hk,⟨hl,hh⟩,hb⟩
  · rintro ⟨⟨R,F⟩,hk,⟨hl,hh⟩,hb⟩
    exact ⟨hh,(jointShell_iff_stopped K u).mpr ⟨hl,hh,R,F,(mem_keys K R F).mp hk,hb⟩⟩

theorem cells_pairwise_disjoint (K : ℕ) : (keys K : Set (List Letter × List Letter)).PairwiseDisjoint (cell K) := by
  classical
  intro a ha b hb hne
  apply Finset.disjoint_left.mpr
  intro u hu hv
  have ha' := (mem_keys K a.1 a.2).mp ha
  have hb' := (mem_keys K b.1 b.2).mp hb
  have he := key_disjoint ha' hb' (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
  exact hne (Prod.ext he.1 he.2)

theorem finite_partition_card (K : ℕ) :
    (shell K).card = ∑ k ∈ keys K, (cell K k).card := by
  rw [finite_partition,Finset.card_biUnion (cells_pairwise_disjoint K)]

theorem bilateral_exists (S F : List Letter) : ∃ r, Bilateral S F r := by
  obtain ⟨x,y,hx,hp⟩ := HV18Forward.exists_positive_path (S++F)
  obtain ⟨r,hs,hf⟩ := split_path S hp
  exact ⟨r,⟨x,hx,hs⟩,y,hf⟩

noncomputable def least (S F : List Letter) : ℕ := Nat.find (bilateral_exists S F)

def modulus (S F : List Letter) : ℕ := 2^binaryCost F * 3^ternaryCost S

theorem modulus_pos (S F : List Letter) : 0 < modulus S F := by
  unfold modulus
  positivity

theorem least_spec (S F : List Letter) : Bilateral S F (least S F) := Nat.find_spec (bilateral_exists S F)

theorem bilateral_iff_progression (S F : List Letter) (n : ℕ) :
    Bilateral S F n ↔ ∃ j, n=least S F+modulus S F*j := by
  let r := least S F
  have hr := least_spec S F
  have co : Nat.Coprime (2^binaryCost F) (3^ternaryCost S) :=
    ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  constructor
  · intro hn
    have hge : r ≤ n := Nat.find_min' (bilateral_exists S F) hn
    have hh := (bilateral_iff_modEq hr hge).mp hn
    have hmod := (Nat.modEq_and_modEq_iff_modEq_mul co).mp hh
    exact (Nat.modEq_iff_exists_eq_add hge).mp hmod.symm
  · rintro ⟨j,rfl⟩
    apply (bilateral_iff_modEq hr (by omega)).mpr
    apply (Nat.modEq_and_modEq_iff_modEq_mul co).mpr
    change (r+modulus S F*j) % modulus S F = r % modulus S F
    simp

/-- Number of nonnegative progression indices whose center is below N. -/
def cut (r Q N : ℕ) : ℕ := (N-r+Q-1)/Q

theorem cut_le_iff {r Q N j : ℕ} (hQ : 0 < Q) :
    cut r Q N ≤ j ↔ N ≤ r+Q*j := by
  unfold cut
  rw [Nat.div_le_iff_le_mul hQ]
  have hmul : j*Q=Q*j := Nat.mul_comm _ _
  omega

theorem lt_cut_iff {r Q N j : ℕ} (hQ : 0 < Q) :
    j < cut r Q N ↔ r+Q*j < N := by
  simpa only [not_le] using not_congr (cut_le_iff (r:=r) (Q:=Q) (N:=N) (j:=j) hQ)

theorem interval_progression (S F : List Letter) (L H : ℕ) :
    (Finset.Ico L H).filter (Bilateral S F) =
      (Finset.Ico (cut (least S F) (modulus S F) L)
        (cut (least S F) (modulus S F) H)).image (fun j => least S F+modulus S F*j) := by
  classical
  ext n
  simp only [Finset.mem_filter,Finset.mem_Ico,Finset.mem_image]
  constructor
  · rintro ⟨⟨hl,hh⟩,hn⟩
    obtain ⟨j,rfl⟩ := (bilateral_iff_progression S F n).mp hn
    exact ⟨j,⟨(cut_le_iff (modulus_pos S F)).mpr hl,(lt_cut_iff (modulus_pos S F)).mpr hh⟩,rfl⟩
  · rintro ⟨j,⟨hl,hh⟩,rfl⟩
    exact ⟨⟨(cut_le_iff (modulus_pos S F)).mp hl,(lt_cut_iff (modulus_pos S F)).mp hh⟩,
      (bilateral_iff_progression S F _).mpr ⟨j,rfl⟩⟩

theorem interval_count (S F : List Letter) (L H : ℕ) :
    ((Finset.Ico L H).filter (Bilateral S F)).card =
      cut (least S F) (modulus S F) H-cut (least S F) (modulus S F) L := by
  classical
  rw [interval_progression,Finset.card_image_of_injective,Nat.card_Ico]
  intro i j h
  have he : modulus S F*i=modulus S F*j := Nat.add_left_cancel h
  exact Nat.eq_of_mul_eq_mul_left (modulus_pos S F) he

theorem jointShell_exact_count (K : ℕ) :
    (shell K).card = ∑ k ∈ keys K,
      (cut (least k.1.reverse k.2) (modulus k.1.reverse k.2) (2^(K+1))-
       cut (least k.1.reverse k.2) (modulus k.1.reverse k.2) (2^K)) := by
  rw [finite_partition_card]
  apply Finset.sum_congr rfl
  intro k _hk
  exact interval_count k.1.reverse k.2 _ _

noncomputable def anchorSource (S F : List Letter) : ℕ := (least_spec S F).1.choose

theorem anchorSource_spec (S F : List Letter) :
    0 < anchorSource S F ∧ Path S (anchorSource S F) (least S F) :=
  (least_spec S F).1.choose_spec

def sourceStride (S F : List Letter) : ℕ := 2^(binaryCost S+binaryCost F)

theorem sourceStride_pos (S F : List Letter) : 0 < sourceStride S F := by
  unfold sourceStride
  positivity

theorem source_progression (S F : List Letter) (j : ℕ) :
    Path S (anchorSource S F+sourceStride S F*j) (least S F+modulus S F*j) := by
  have h := path_translate (anchorSource_spec S F).2 (2^binaryCost F*j)
  convert h using 1 <;> simp only [sourceStride,modulus,pow_add] <;> ring

theorem path_source_unique {S : List Letter} {a a' n : ℕ}
    (p : Path S a n) (q : Path S a' n) : a=a' := by
  have h := path_balance p q
  have he : 3^ternaryCost S*a'=3^ternaryCost S*a := Nat.add_left_cancel h
  exact (Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3^ternaryCost S) he).symm

/-- The cutoff applies to the source of THIS stopped backward word.
It is not a claim about a different, deeper history's original source. -/
def boundedBilateral (S F : List Letter) (C n : ℕ) : Prop :=
  (∃ a, 0 < a ∧ a < C ∧ Path S a n) ∧ ∃ b, Path F n b

theorem boundedBilateral_iff_progression (S F : List Letter) (C n : ℕ) :
    boundedBilateral S F C n ↔ ∃ j,
      n=least S F+modulus S F*j ∧ anchorSource S F+sourceStride S F*j < C := by
  constructor
  · rintro ⟨⟨a,ha,hC,hp⟩,b,hf⟩
    obtain ⟨j,rfl⟩ := (bilateral_iff_progression S F n).mp ⟨⟨a,ha,hp⟩,b,hf⟩
    exact ⟨j,rfl,(path_source_unique hp (source_progression S F j)) ▸ hC⟩
  · rintro ⟨j,rfl,hC⟩
    have hb := (bilateral_iff_progression S F _).mpr ⟨j,rfl⟩
    exact ⟨⟨_,(anchorSource_spec S F).1.trans_le (Nat.le_add_right _ _),hC,
      source_progression S F j⟩,hb.2⟩

theorem bounded_interval_progression (S F : List Letter) (L H C : ℕ) :
    (Finset.Ico L H).filter (boundedBilateral S F C) =
      (Finset.Ico (cut (least S F) (modulus S F) L)
        (min (cut (least S F) (modulus S F) H)
          (cut (anchorSource S F) (sourceStride S F) C))).image
        (fun j => least S F+modulus S F*j) := by
  classical
  ext n
  simp only [Finset.mem_filter,Finset.mem_Ico,Finset.mem_image,lt_min_iff]
  constructor
  · rintro ⟨⟨hl,hh⟩,hn⟩
    obtain ⟨j,rfl,hC⟩ := (boundedBilateral_iff_progression S F C n).mp hn
    exact ⟨j,⟨(cut_le_iff (modulus_pos S F)).mpr hl,
      (lt_cut_iff (modulus_pos S F)).mpr hh,
      (lt_cut_iff (sourceStride_pos S F)).mpr hC⟩,rfl⟩
  · rintro ⟨j,⟨hl,hh,hC⟩,rfl⟩
    exact ⟨⟨(cut_le_iff (modulus_pos S F)).mp hl,(lt_cut_iff (modulus_pos S F)).mp hh⟩,
      (boundedBilateral_iff_progression S F C _).mpr
        ⟨j,rfl,(lt_cut_iff (sourceStride_pos S F)).mp hC⟩⟩

theorem bounded_interval_count (S F : List Letter) (L H C : ℕ) :
    ((Finset.Ico L H).filter (boundedBilateral S F C)).card =
      min (cut (least S F) (modulus S F) H)
        (cut (anchorSource S F) (sourceStride S F) C)-
      cut (least S F) (modulus S F) L := by
  classical
  rw [bounded_interval_progression,Finset.card_image_of_injective,Nat.card_Ico]
  intro i j h
  exact Nat.eq_of_mul_eq_mul_left (modulus_pos S F) (Nat.add_left_cancel h)

theorem zero_shell (u : ℕ) : JointShell 0 u ↔ u=1 := by
  constructor
  · intro h
    have := h.1
    have := h.2.1
    norm_num at *
    omega
  · rintro rfl
    refine ⟨by decide,by decide,⟨[],1,.nil 1,by decide⟩,[],1,by decide,.nil 1,by decide⟩

theorem crossing_exact_B : Stopped bcost 3 [B] := .cons (by decide) .zero
theorem crossing_overshoot_B : Stopped bcost 1 [B] := .cons (by decide) .zero
theorem crossing_not_enough_B : ¬Stopped bcost 4 [B] := by
  intro h
  have hh := (stopped_bounds (M:=3) (by intro l; cases l <;> decide) h).1
  norm_num [cost,bcost] at hh

#print axioms jointShell_iff_stopped
#print axioms key_disjoint
#print axioms jointShell_exact_count
#print axioms bounded_interval_count
end CollatzConjecture.JointShellPartition
