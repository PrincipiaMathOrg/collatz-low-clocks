import Collatz.Community.Ledger.RealizedPeriodSpacing
import Mathlib

namespace CollatzConjecture.ValleyBlocks

open Function Finset

/-- An ascending run followed by one or more descending odd-to-odd steps. -/
structure Block where
  rise : ℕ
  fall : List ℕ
  rise_pos : 0 < rise
  fall_ne : fall ≠ []
  fall_heavy : ∀ a ∈ fall, 2 ≤ a

def Block.word (B : Block) : List ℕ := List.replicate B.rise 1 ++ B.fall

theorem split {u v : List ℕ} {x z : ℕ} (h : AffineWord (u ++ v) x z) :
    ∃ y, AffineWord u x y ∧ AffineWord v y z := by
  induction u generalizing x with
  | nil => exact ⟨x, .nil _, h⟩
  | cons a u ih =>
    cases h with
    | cons he ht =>
      obtain ⟨y, hy, hz⟩ := ih ht
      exact ⟨y, .cons he hy, hz⟩

theorem rise_identity (r : ℕ) {x y : ℕ} (h : AffineWord (List.replicate r 1) x y) :
    2 ^ r * (y+1) = 3 ^ r * (x+1) := by
  induction r generalizing x with
  | zero => simp only [List.replicate_zero] at h; cases h; simp
  | succ r ih =>
    rw [List.replicate_succ] at h
    cases h with
    | @cons _ _ _ t _ he ht =>
      norm_num at he
      have ht' := ih ht
      calc
        2^(r+1)*(y+1) = 2*(2^r*(y+1)) := by ring
        _ = 3^r*(2*(t+1)) := by rw [ht']; ring
        _ = 3^(r+1)*(x+1) := by rw [show 2*(t+1)=3*(x+1) by omega]; ring

theorem fall_contract {d : List ℕ} {y z : ℕ} (h : AffineWord d y z)
    (hd : ∀ a ∈ d, 2 ≤ a) : z ≤ y := by
  induction h with
  | nil => exact le_rfl
  | @cons a d y t z he ht ih =>
    have h4 : 4 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0 < 2) (hd a (by simp))
    have H := Nat.mul_le_mul_right t h4
    have ht' := ih (fun b hb => hd b (List.mem_cons_of_mem _ hb))
    omega

/-- The valley has an exact power of two dividing its shifted label, and bounds
the next valley even when its intervening descending block has arbitrary length. -/
theorem block_bounds (B : Block) {x z : ℕ} (h : AffineWord B.word x z) :
    2^(B.rise+1) ∣ x+1 ∧
      2^B.rise*(z+1) ≤ 3^B.rise*(x+1) := by
  obtain ⟨y, hr, hf⟩ := split h
  have hID := rise_identity B.rise hr
  have ho : Odd y := by
    cases heq : B.fall with
    | nil => exact (B.fall_ne heq).elim
    | cons b tail =>
      rw [heq] at hf
      have hb := B.fall_heavy b (by rw [heq]; simp)
      obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
      cases hf with
      | @cons _ _ _ t _ he _ =>
        rw [ha, pow_succ] at he
        have H : 2 * (2^a*t) = 3*y+1 := by rw [← he]; ring
        rw [Nat.odd_iff]
        omega
  have hy : 2 ∣ y+1 := by obtain ⟨j,hj⟩ := ho; omega
  have hh : 2^(B.rise+1) ∣ 3^B.rise*(x+1) := by
    rw [← hID, pow_succ]
    exact Nat.mul_dvd_mul_left _ hy
  have hcop : Nat.Coprime (2^(B.rise+1)) (3^B.rise) :=
    ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  exact ⟨hcop.dvd_of_dvd_mul_left hh,
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (fall_contract hf B.fall_heavy) 1)).trans_eq hID⟩

/-- Read the exact valley labels from the original concatenated affine path. -/
theorem valley_sequence (bs : List Block) {x z : ℕ}
    (h : AffineWord (bs.flatMap Block.word) x z) :
    ∃ X : ℕ → ℕ, X 0 = x ∧ X bs.length = z ∧
      ∀ i : Fin bs.length,
        2^(bs[i].rise+1) ∣ X i.val+1 ∧
        2^bs[i].rise*(X (i.val+1)+1) ≤ 3^bs[i].rise*(X i.val+1) := by
  induction bs generalizing x with
  | nil =>
    cases h
    exact ⟨fun _ => _, rfl, rfl, fun i => Fin.elim0 i⟩
  | cons b bs ih =>
    obtain ⟨y,hb,ht⟩ := split (u:=b.word) (v:=bs.flatMap Block.word) h
    obtain ⟨Y,hY,hZ,hI⟩ := ih ht
    let X : ℕ → ℕ := fun i => Nat.casesOn i x Y
    refine ⟨X, rfl, ?_, ?_⟩
    · exact hZ
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · change 2^(b.rise+1) ∣ x+1 ∧ 2^b.rise*(Y 0+1) ≤ 3^b.rise*(x+1)
        rw [hY]
        exact block_bounds b hb
      · exact hI j

end CollatzConjecture.ValleyBlocks

namespace CollatzConjecture.ValleyBlocks

/-- Words whose last edge is descending consist of a possibly empty initial
descending segment followed by complete maximal valleys. -/
theorem decompose_aux (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hl : ∀ u : List ℕ, w ≠ u ++ [1]) :
    ∃ d : List ℕ, ∃ bs : List Block, (∀ a ∈ d, 2 ≤ a) ∧
      w = d ++ bs.flatMap Block.word := by
  induction w with
  | nil => exact ⟨[], [], by simp, rfl⟩
  | cons a w ih =>
    have hw : ∀ b ∈ w, 0 < b := fun b hb => ha b (List.mem_cons_of_mem _ hb)
    have ht : ∀ u : List ℕ, w ≠ u ++ [1] := by
      intro u he
      apply hl (a :: u)
      simp [he]
    obtain ⟨d,bs,hd,he⟩ := ih hw ht
    by_cases hone : a = 1
    · subst a
      cases d with
      | nil =>
        cases bs with
        | nil =>
          have hnone := hl []
          simp_all
        | cons b bs =>
          let c : Block := ⟨b.rise+1, b.fall, by omega, b.fall_ne, b.fall_heavy⟩
          refine ⟨[], c :: bs, by simp, ?_⟩
          simp [he, Block.word, c, List.replicate_succ]
      | cons d ds =>
        let b : Block := ⟨1,d::ds,by decide,by simp,hd⟩
        exact ⟨[],b::bs,by simp,by simp [he, b, Block.word]⟩
    · refine ⟨a :: d, bs, ?_, by simp [he]⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · have hp := ha b (by simp)
        omega
      · exact hd b hb

theorem decompose_from_valley (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hfirst : w.head? = some 1) (hlast : ∀ u : List ℕ, w ≠ u ++ [1]) :
    ∃ bs : List Block, w = bs.flatMap Block.word := by
  obtain ⟨d,bs,hd,he⟩ := decompose_aux w ha hlast
  refine ⟨bs, ?_⟩
  cases d with
  | nil => simpa using he
  | cons b ds =>
    have H := hd b (by simp)
    rw [he] at hfirst
    simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hfirst
    omega

/-- The lengths of the ascending runs partition all exponent-one edges. -/
theorem count_one_blocks (bs : List Block) :
    (bs.flatMap Block.word).count 1 = (bs.map Block.rise).sum := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hf : 1 ∉ b.fall := fun h => by have := b.fall_heavy 1 h; omega
    simp [Block.word, List.count_eq_zero.mpr hf, ih]

/-- Track both endpoints and peaks of every maximal ascending run. -/
theorem actual_block_paths (bs : List Block) {x z : ℕ}
    (h : AffineWord (bs.flatMap Block.word) x z) :
    ∃ X Y : ℕ → ℕ, X 0 = x ∧ X bs.length = z ∧
      ∀ i : Fin bs.length,
        AffineWord (List.replicate bs[i].rise 1) (X i.val) (Y i.val) ∧
        AffineWord bs[i].fall (Y i.val) (X (i.val+1)) := by
  induction bs generalizing x with
  | nil =>
    cases h
    exact ⟨fun _ => _, fun _ => 0, rfl, rfl, fun i => Fin.elim0 i⟩
  | cons b bs ih =>
    obtain ⟨y,hb,ht⟩ := split (u:=b.word) (v:=bs.flatMap Block.word) h
    obtain ⟨p,hr,hf⟩ := split (u:=List.replicate b.rise 1) (v:=b.fall) hb
    obtain ⟨X,Y,hX,hZ,hI⟩ := ih ht
    refine ⟨fun i => Nat.casesOn i x X, fun i => Nat.casesOn i p Y, rfl, hZ, ?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change AffineWord (List.replicate b.rise 1) x p ∧ AffineWord b.fall p (X 0)
      exact ⟨hr, hX ▸ hf⟩
    · exact hI j

end CollatzConjecture.ValleyBlocks

namespace CollatzConjecture.ValleyBlocks

open Finset BinaryAlphabet PrimitiveCycleReduction

theorem head_edge (a : ℕ) (u : List ℕ) (hd : 0 < cycleDenominator (a :: u))
    (hi : (cycleRoot (a :: u)).den = 1) :
    2^a * cycleValue (u ++ [a]) = 3 * cycleValue (a :: u) + 1 := by
  have hw := affineWord_prefix_of_integral_root [a] u hd hi
  cases hw with
  | cons he ht => cases ht; exact he

private theorem min_word_ends (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hm : 1 < cycleValue w) (hmin : ∀ j, cycleValue w ≤ cycleValue (w.rotate j)) :
    w.head? = some 1 ∧ ∀ u : List ℕ, w ≠ u ++ [1] := by
  constructor
  · cases w with
    | nil => simp [cycleDenominator] at hd
    | cons a u =>
      have hh := hmin 1
      rw [rotate_one_cons] at hh
      have he := head_edge a u hd hi
      have hA := ha a (by simp)
      have heq : a = 1 := by
        by_contra! hn
        have h4 : 4 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ a by omega)
        have hm4 := Nat.mul_le_mul h4 hh
        omega
      simp [heq]
  · intro u he
    subst w
    have hh := hmin u.length
    rw [List.rotate_append_length_eq] at hh
    have hdr : 0 < cycleDenominator ([1] ++ u) := by rwa [cycleDenominator_rotate] at hd
    have hir : (cycleRoot ([1] ++ u)).den = 1 := by
      have hrr := cycleRoot_den_list_rotate (u ++ [1]) u.length hd
      rw [List.rotate_append_length_eq] at hrr
      exact hrr.trans hi
    have hedge := head_edge 1 u hdr hir
    norm_num only [pow_one] at hedge
    change cycleValue (u ++ [1]) ≤ cycleValue (1 :: u) at hh
    omega

/-- Every nontrivial integral cycle word, including a repetition, has a minimum
odd phase at which it splits exactly into ascending runs and nonempty descents. -/
theorem exists_minimum_decomposition (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hne : cycleRoot w ≠ 1) :
    ∃ i : Fin w.length, ∃ bs : List Block, bs ≠ [] ∧
      w.rotate i.val = bs.flatMap Block.word ∧
      (∀ j : Fin w.length, phaseHeight w i ≤ phaseHeight w j) ∧
      1 < phaseHeight w i ∧
      AffineWord (bs.flatMap Block.word) (phaseHeight w i) (phaseHeight w i) := by
  classical
  have hw : w ≠ [] := by rintro rfl; simp [cycleDenominator] at hd
  have hlen := List.length_pos_iff.mpr hw
  let i0 : Fin w.length := ⟨0,hlen⟩
  obtain ⟨i,_,hI⟩ := (univ : Finset (Fin w.length)).exists_min_image
    (phaseHeight w) ⟨i0,mem_univ _⟩
  have hlow (j : Fin w.length) : phaseHeight w i ≤ phaseHeight w j := hI j (mem_univ _)
  let v := w.rotate i.val
  have hphase : phaseHeight w i = cycleValue v := phaseHeight_eq_cycleValue_rotate w hd hi i
  have hmin (j : ℕ) : cycleValue v ≤ cycleValue (v.rotate j) := by
    let l : Fin w.length := ⟨(i.val+j) % w.length, Nat.mod_lt _ hlen⟩
    have hh := hlow l
    rw [hphase, phaseHeight_eq_cycleValue_rotate w hd hi l] at hh
    simpa only [v, List.rotate_rotate, l, List.rotate_mod] using hh
  have hnr := not_reachesOne_rotate w i.val i.isLt ha hd hi hne
  have hgt : 1 < phaseHeight w i := by
    have hh := phaseHeight_pos w hd i
    by_contra! hn
    have he : cycleValue (w.rotate i.val) = 1 := by rw [← hphase]; omega
    apply hnr
    exact ⟨0, by simpa using he⟩
  have hvd : 0 < cycleDenominator v := by simpa only [v, cycleDenominator_list_rotate] using hd
  have hvi : (cycleRoot v).den = 1 := (cycleRoot_den_list_rotate w i.val hd).trans hi
  have hva : ∀ a ∈ v, 0 < a := fun a hb => ha a (List.mem_rotate.mp hb)
  obtain ⟨hfirst,hlast⟩ := min_word_ends v hva hvd hvi (hphase ▸ hgt) hmin
  obtain ⟨bs,he⟩ := decompose_from_valley v hva hfirst hlast
  have hbs : bs ≠ [] := by
    intro hb
    have hvnil : v = [] := by simpa [hb] using he
    exact hw (List.rotate_eq_nil_iff.mp hvnil)
  have hpath := affineWord_of_integral_root hvd hvi
  rw [← hphase, he] at hpath
  exact ⟨i,bs,hbs,he,hlow,hgt,hpath⟩

end CollatzConjecture.ValleyBlocks

namespace CollatzConjecture.ValleyBlocks

/-- Number of transitions from an exponent different from one to an exponent one,
including the transition from the supplied previous exponent. -/
def transitions : ℕ → List ℕ → ℕ
  | _, [] => 0
  | prev, a :: w => (if prev ≠ 1 ∧ a = 1 then 1 else 0) + transitions a w

/-- The count of cyclic valleys of the original word. For a mixed word it is
the number of maximal nonempty runs of the exponent one. -/
def valleyCount (w : List ℕ) := transitions (w.getLastD 0) w

private theorem transitions_append (p : ℕ) (u v : List ℕ) :
    transitions p (u ++ v) = transitions p u + transitions (u.getLastD p) v := by
  induction u generalizing p with
  | nil => simp [transitions]
  | cons a u ih =>
    simp only [List.cons_append, transitions, ih, List.getLastD_cons, Nat.add_assoc]

private theorem lastD_append (a : ℕ) (u v : List ℕ) :
    (u ++ v).getLastD a = v.getLastD (u.getLastD a) := by
  induction u generalizing a with
  | nil => simp
  | cons h t ih => simpa only [List.cons_append, List.getLastD_cons] using ih h

private theorem lastD_indep {u : List ℕ} (hu : u ≠ []) (p q : ℕ) :
    u.getLastD p = u.getLastD q := by
  cases u with
  | nil => contradiction
  | cons h t => simp only [List.getLastD_cons]

theorem valleyCount_append_comm (u v : List ℕ) : valleyCount (u ++ v) = valleyCount (v ++ u) := by
  by_cases hu : u = []
  · simp [hu]
  by_cases hv : v = []
  · simp [hv]
  unfold valleyCount
  rw [lastD_append, lastD_append, lastD_indep hv _ 0, lastD_indep hu _ 0,
    transitions_append, transitions_append, lastD_indep hu _ 0, lastD_indep hv _ 0, Nat.add_comm]
  rw [lastD_indep hv (u.getLastD 0) 0]

theorem valleyCount_rotate (w : List ℕ) (j : ℕ) :
    valleyCount (w.rotate j) = valleyCount w := by
  rw [List.rotate_eq_drop_append_take_mod, valleyCount_append_comm, List.take_append_drop]

private theorem transitions_heavy (d : List ℕ) (h : ∀ a ∈ d, 2 ≤ a) (p : ℕ) :
    transitions p d = 0 := by
  induction d generalizing p with
  | nil => rfl
  | cons a d ih =>
    have ha := h a (by simp)
    have hh : a ≠ 1 := by omega
    simp [transitions, hh, ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

private theorem transitions_ones (r p : ℕ) : transitions p (List.replicate r 1) =
    if 0 < r ∧ p ≠ 1 then 1 else 0 := by
  cases r with
  | zero => simp [transitions]
  | succ r =>
    have hr : transitions 1 (List.replicate r 1) = 0 := by
      induction r with
      | zero => rfl
      | succ r ih => simp [List.replicate_succ, transitions, ih]
    simp [List.replicate_succ, transitions, hr]

private theorem lastD_heavy (d : List ℕ) (hd : d ≠ []) (ha : ∀ a ∈ d, 2 ≤ a) (p : ℕ) :
    d.getLastD p ≠ 1 := by
  have hm : d.getLastD p ∈ d := by simp [List.getLast?_eq_some_getLast hd]
  have hh := ha _ hm
  omega

private theorem block_last (b : Block) (p : ℕ) : b.word.getLastD p ≠ 1 := by
  unfold Block.word
  rw [lastD_append]
  exact lastD_heavy b.fall b.fall_ne b.fall_heavy _

private theorem block_transition (b : Block) (p : ℕ) (hp : p ≠ 1) : transitions p b.word = 1 := by
  unfold Block.word
  rw [transitions_append, transitions_ones, transitions_heavy b.fall b.fall_heavy]
  simp [b.rise_pos, hp]

private theorem blocks_transition (bs : List Block) (p : ℕ) (hp : p ≠ 1) :
    transitions p (bs.flatMap Block.word) = bs.length := by
  induction bs generalizing p with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.flatMap_cons, transitions_append, block_transition b p hp,
      ih _ (block_last b p), List.length_cons]
    omega

private theorem blocks_last (bs : List Block) (p : ℕ) (hp : p ≠ 1) :
    (bs.flatMap Block.word).getLastD p ≠ 1 := by
  induction bs generalizing p with
  | nil => exact hp
  | cons b bs ih =>
    rw [List.flatMap_cons, lastD_append]
    exact ih _ (block_last b p)

theorem valleyCount_blocks (bs : List Block) : valleyCount (bs.flatMap Block.word) = bs.length :=
  blocks_transition bs _ (blocks_last bs 0 (by decide))

theorem count_of_rotation_decomposition {w : List ℕ} {j : ℕ} {bs : List Block}
    (h : w.rotate j = bs.flatMap Block.word) : valleyCount w = bs.length := by
  rw [← valleyCount_rotate w j, h, valleyCount_blocks]

end CollatzConjecture.ValleyBlocks

namespace CollatzConjecture.ValleyBlocks

open Finset BinaryAlphabet

/-- The cyclic valley count, total ascent length, and logarithmic growth
constraints all belong to this same actual trajectory, rooted at its minimum. -/
theorem actual_minimum_valleys (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1) (hne : cycleRoot w ≠ 1) :
    ∃ i : Fin w.length, ∃ r X : ℕ → ℕ,
      (∀ j : Fin w.length, phaseHeight w i ≤ phaseHeight w j) ∧
      1 < phaseHeight w i ∧ X 0 = phaseHeight w i ∧ X (valleyCount w) = X 0 ∧
      0 < valleyCount w ∧
      w.count 1 = ∑ t ∈ range (valleyCount w), r t ∧
      (∀ t < valleyCount w, 2^(r t+1) ≤ X t+1) ∧
      (∀ t < valleyCount w, (X (t+1) : ℝ)+1 ≤ (3/2:ℝ)^(r t)*((X t : ℝ)+1)) := by
  classical
  obtain ⟨i,bs,hbs,he,hmin,hgt,hpath⟩ := exists_minimum_decomposition w ha hd hi hne
  obtain ⟨X,hX,hZ,hI⟩ := valley_sequence bs hpath
  let r (k : ℕ) := if h : k < bs.length then bs[k].rise else 0
  have hm := count_of_rotation_decomposition he
  have hr (k : Fin bs.length) : r k.val = bs[k].rise := by simp [r,k.isLt]
  have hS : (∑ t ∈ range bs.length, r t) = (bs.map Block.rise).sum := by
    rw [← Fin.sum_univ_eq_sum_range, ← List.ofFn_getElem_eq_map bs Block.rise, List.sum_ofFn]
    exact sum_congr rfl (fun k _ => hr k)
  have hC : w.count 1 = (bs.map Block.rise).sum := by
    have hrot := (List.rotate_perm w i.val).count_eq 1
    rw [he,count_one_blocks] at hrot
    exact hrot.symm
  refine ⟨i,r,X,hmin,hgt,hX,?_,?_,?_,?_,?_⟩
  · rw [hm,hX,hZ]
  · rw [hm]; exact List.length_pos_iff.mpr hbs
  · rw [hm,hS,hC]
  · intro t ht
    rw [hm] at ht
    let j : Fin bs.length := ⟨t,ht⟩
    rw [show r t = bs[j].rise from hr j]
    exact Nat.le_of_dvd (by omega) (hI j).1
  · intro t ht
    rw [hm] at ht
    let j : Fin bs.length := ⟨t,ht⟩
    rw [show r t = bs[j].rise from hr j]
    have hnat := (hI j).2
    have hreal : (2:ℝ)^bs[j].rise * ((X (t+1):ℝ)+1) ≤
        (3:ℝ)^bs[j].rise * ((X t:ℝ)+1) := by exact_mod_cast hnat
    rw [div_pow,div_mul_eq_mul_div]
    apply (le_div_iff₀ (by positivity)).mpr
    rwa [mul_comm]

end CollatzConjecture.ValleyBlocks

namespace CollatzConjecture.ValleyBlocks

open BinaryAlphabet PrimitiveCycleReduction

/-- An affine word fixes the endpoint once its start is known. -/
theorem endpoint_unique {d : List ℕ} {u x y : ℕ} (hx : AffineWord d u x) (hy : AffineWord d u y) :
    x = y := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2:ℕ)^d.sum)
      ((affineWord_formula hx).trans (affineWord_formula hy).symm)

theorem append {a b : List ℕ} {x y z : ℕ} (hu : AffineWord a x y) (hv : AffineWord b y z) :
    AffineWord (a++b) x z := by
  induction hu with
  | nil => exact hv
  | cons h _ ih => exact .cons h (ih hv)

theorem prefix_floor {w : List ℕ} {i : Fin w.length}
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hmin : ∀ j, phaseHeight w i ≤ phaseHeight w j)
    {u v : List ℕ} (he : w.rotate i.val = u ++ v)
    {y : ℕ} (hw : AffineWord u (phaseHeight w i) y) :
    phaseHeight w i ≤ y := by
  have hdr : 0 < cycleDenominator (u++v) := by rw [← he,cycleDenominator_list_rotate]; exact hd
  have hir : (cycleRoot (u++v)).den = 1 := by rw [← he,cycleRoot_den_list_rotate w i.val hd]; exact hi
  have hstart : cycleValue (u++v) = phaseHeight w i := by
    rw [← he,phaseHeight_eq_cycleValue_rotate w hd hi]
  have hprefix := affineWord_prefix_of_integral_root u v hdr hir
  rw [hstart] at hprefix
  have hterminal := endpoint_unique hw hprefix
  let j : Fin w.length := ⟨(i.val+u.length)%w.length, Nat.mod_lt _ i.pos⟩
  have hlow := hmin j
  rw [phaseHeight_eq_cycleValue_rotate w hd hi j] at hlow
  change phaseHeight w i ≤ cycleValue (w.rotate ((i.val+u.length)%w.length)) at hlow
  rw [List.rotate_mod, ← List.rotate_rotate, he, List.rotate_append_length_eq, ← hterminal] at hlow
  exact hlow

/-- All intermediate block labels are genuine endpoints of prefixes of the same path. -/
theorem actual_block_paths_with_prefixes (bs : List Block) {x z : ℕ}
    (h : AffineWord (bs.flatMap Block.word) x z) :
    ∃ X Y : ℕ → ℕ, X 0 = x ∧ X bs.length = z ∧
      (∀ n ≤ bs.length, AffineWord ((bs.take n).flatMap Block.word) x (X n)) ∧
      ∀ i : Fin bs.length,
        AffineWord (List.replicate bs[i].rise 1) (X i.val) (Y i.val) ∧
        AffineWord bs[i].fall (Y i.val) (X (i.val+1)) := by
  obtain ⟨X,Y,hX,hZ,hlocal⟩ := actual_block_paths bs h
  refine ⟨X,Y,hX,hZ,?_,hlocal⟩
  intro n
  induction n with
  | zero => intro _; simpa [hX] using AffineWord.nil x
  | succ n ih =>
    intro hn
    let j : Fin bs.length := ⟨n,by omega⟩
    have hb : AffineWord (bs[j].word) (X n) (X (n+1)) :=
      append (hlocal j).1 (hlocal j).2
    have ht := append (ih (by omega)) hb
    rw [List.take_succ_eq_append_getElem (by omega : n < bs.length)]
    simpa only [Fin.getElem_fin, j, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] using ht

/-- A global minimum bounds every valley label in the extracted closed path,
including the repeated closing endpoint. -/
theorem minimum_block_paths {w : List ℕ} {i : Fin w.length}
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hmin : ∀ j, phaseHeight w i ≤ phaseHeight w j) (bs : List Block)
    (he : w.rotate i.val = bs.flatMap Block.word)
    (h : AffineWord (bs.flatMap Block.word) (phaseHeight w i) (phaseHeight w i)) :
    ∃ X Y : ℕ → ℕ, X 0 = phaseHeight w i ∧ X bs.length = phaseHeight w i ∧
      (∀ n ≤ bs.length, phaseHeight w i ≤ X n) ∧
      ∀ j : Fin bs.length,
        AffineWord (List.replicate bs[j].rise 1) (X j.val) (Y j.val) ∧
        AffineWord bs[j].fall (Y j.val) (X (j.val+1)) := by
  obtain ⟨X,Y,hX,hZ,hp,hlocal⟩ := actual_block_paths_with_prefixes bs h
  refine ⟨X,Y,hX,hZ,?_,hlocal⟩
  intro n hn
  exact prefix_floor hd hi hmin (v:=(bs.drop n).flatMap Block.word)
    (by rw [he,← List.flatMap_append,List.take_append_drop]) (hp n hn)

end CollatzConjecture.ValleyBlocks

namespace CollatzConjecture.ValleyBlocks

/-- The first descending edge makes the peak equal to one modulo four.
The shifted valley has exact dyadic valuation r+1. Its odd quotient reappears
at the next state multiplied by the full ternary factor 3^(r+1). -/
theorem exact_valley_clock {r a x y z : ℕ} (hr : AffineWord (List.replicate r 1) x y)
    (ha : 2 ≤ a) (he : 2^a*z = 3*y+1) :
    y % 4 = 1 ∧ ∃ t : ℕ, Odd t ∧ x+1 = 2^(r+1)*t ∧
      y+1 = 2*3^r*t ∧ 2^(a-1)*z+1 = 3^(r+1)*t ∧ ¬2^(r+2) ∣ x+1 := by
  have hdvd : 4 ∣ 3*y+1 := by
    rw [← he]
    apply dvd_mul_of_dvd_left
    exact Nat.pow_dvd_pow 2 ha
  have hym : y % 4 = 1 := by omega
  have hId := rise_identity r hr
  have hy : 2 ∣ y+1 := by omega
  have hh : 2^(r+1) ∣ 3^r*(x+1) := by
    rw [← hId, pow_succ]
    exact Nat.mul_dvd_mul_left _ hy
  have hcop : Nat.Coprime (2^(r+1)) (3^r) :=
    ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  obtain ⟨t,ht⟩ := hcop.dvd_of_dvd_mul_left hh
  have hy' : y+1 = 2*3^r*t := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2:ℕ)^r)
    calc
      _ = 3^r*(x+1) := hId
      _ = 2^r*(2*3^r*t) := by rw [ht,pow_succ]; ring
  have hot : Odd t := by
    apply Nat.not_even_iff_odd.mp
    rintro ⟨s,hs⟩
    have hh : y+1 = 4*(3^r*s) := by rw [hy',hs]; ring
    omega
  have ha' : (a-1)+1 = a := by omega
  have hz : 2^(a-1)*z+1 = 3^(r+1)*t := by
    have hpow : 2*(2^(a-1)*z) = 2^a*z := by
      rw [show (2:ℕ)^a = 2^(a-1)*2 by rw [← pow_succ,ha']]
      ring
    have hpow3 : 3*(2*3^r*t)=2*(3^(r+1)*t) := by ring
    rw [← hy'] at hpow3
    omega
  refine ⟨hym,t,hot,ht,hy',hz,?_⟩
  rintro ⟨s,hs⟩
  have hh : 2^(r+1)*t = 2^(r+1)*(2*s) := by
    rw [← ht,hs]
    ring
  have hh' := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2:ℕ)^(r+1)) hh
  exact Nat.not_even_iff_odd.mpr hot (by rw [hh']; exact even_two_mul s)

end CollatzConjecture.ValleyBlocks

namespace CollatzConjecture.ValleyBlocks

open Finset BinaryAlphabet

/-- Each exponent at least two contracts the label after subtracting one.
The estimate remains exact on a run consisting entirely of twos. -/
theorem shifted_fall {d : List ℕ} {x z : ℕ} (h : AffineWord d x z)
    (hd : ∀ a ∈ d, 2 ≤ a) :
    (2:ℝ)^d.sum * ((z:ℝ)-1) ≤ (3:ℝ)^d.length * ((x:ℝ)-1) := by
  induction h with
  | nil => simp
  | @cons a d x y z he _ ih =>
    have ht := ih (fun b hb => hd b (List.mem_cons_of_mem _ hb))
    have h4 : (4:ℝ) ≤ (2:ℝ)^a := by
      exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) (hd a (by simp)))
    have hedge : (2:ℝ)^a*y = 3*(x:ℝ)+1 := by exact_mod_cast he
    have hs : (2:ℝ)^a*((y:ℝ)-1) ≤ 3*((x:ℝ)-1) := by nlinarith
    simp only [List.length_cons, List.sum_cons, pow_add, pow_succ]
    calc
      _ = 2^a * (2^d.sum * ((z:ℝ)-1)) := by ring
      _ ≤ 2^a * (3^d.length * ((y:ℝ)-1)) := mul_le_mul_of_nonneg_left ht (by positivity)
      _ = 3^d.length*(2^a*((y:ℝ)-1)) := by ring
      _ ≤ 3^d.length*(3*((x:ℝ)-1)) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by ring

private theorem block_shift_bound (b : Block) {x y z : ℕ}
    (hr : AffineWord (List.replicate b.rise 1) x y)
    (hf : AffineWord b.fall y z) :
    (2:ℝ)^b.word.sum * ((z:ℝ)-1) < (3:ℝ)^b.word.length * ((x:ℝ)+1) := by
  have h := shifted_fall hf b.fall_heavy
  have h' : (2:ℝ)^b.rise*((y:ℝ)+1) = (3:ℝ)^b.rise*((x:ℝ)+1) := by
    exact_mod_cast rise_identity b.rise hr
  have hlt : (3:ℝ)^b.fall.length * ((y:ℝ)-1) < 3^b.fall.length * ((y:ℝ)+1) :=
    mul_lt_mul_of_pos_left (by linarith) (by positivity)
  have hs : b.word.sum = b.rise + b.fall.sum := by simp [Block.word]
  have hl : b.word.length = b.rise + b.fall.length := by simp [Block.word]
  rw [hs,hl,pow_add,pow_add]
  calc
    _ = 2^b.rise * (2^b.fall.sum*((z:ℝ)-1)) := by ring
    _ < 2^b.rise * (3^b.fall.length*((y:ℝ)+1)) :=
      mul_lt_mul_of_pos_left (h.trans_lt hlt) (by positivity)
    _ = 3^b.fall.length * (2^b.rise*((y:ℝ)+1)) := by ring
    _ = _ := by rw [h']; ring

theorem block_log_defect (b : Block) {x y z : ℕ} (hz : 1 < z)
    (hr : AffineWord (List.replicate b.rise 1) x y)
    (hf : AffineWord b.fall y z) :
    (b.word.sum : ℝ) * Real.log 2 - (b.word.length : ℝ) * Real.log 3 <
      Real.log ((x:ℝ)+1) - Real.log ((z:ℝ)-1) := by
  have hzR : (0:ℝ)<(z:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hz)
  have hl := Real.log_lt_log (by positivity) (block_shift_bound b hr hf)
  rw [Real.log_mul (by positivity) hzR.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow] at hl
  linarith

private theorem telescoping_blocks (bs : List Block) (X Y : ℕ → ℕ)
    (hfloor : ∀ t ≤ bs.length, 1 < X t)
    (hlocal : ∀ i : Fin bs.length, AffineWord (List.replicate bs[i].rise 1) (X i.val) (Y i.val) ∧
      AffineWord bs[i].fall (Y i.val) (X (i.val+1))) :
    ((bs.flatMap Block.word).sum : ℝ) * Real.log 2 -
      ((bs.flatMap Block.word).length : ℝ)*Real.log 3 ≤
      (∑ t ∈ range bs.length, (Real.log ((X t:ℝ)+1) - Real.log ((X t:ℝ)-1))) +
      Real.log ((X 0:ℝ)-1) - Real.log ((X bs.length:ℝ)-1) := by
  induction bs generalizing X Y with
  | nil => simp
  | cons b bs ih =>
    have hb := block_log_defect b (hfloor 1 (by simp)) (hlocal ⟨0,by simp⟩).1
      (hlocal ⟨0,by simp⟩).2
    have ht := ih (fun t => X (t+1)) (fun t => Y (t+1))
      (fun t ht => hfloor (t+1) (by simpa using ht))
      (fun i => hlocal i.succ)
    simp only [List.flatMap_cons,List.sum_append,List.length_append,Nat.cast_add,
      List.length_cons, sum_range_succ'] at *
    linarith only [hb,ht]

/-- The defect of the whole actual orbit is controlled by its valleys alone. -/
theorem actual_valley_defect (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1) (hne : cycleRoot w ≠ 1) :
    ∃ i : Fin w.length, (∀ j, phaseHeight w i ≤ phaseHeight w j) ∧
      1 < phaseHeight w i ∧
      (w.sum : ℝ)*Real.log 2 - (w.length : ℝ)*Real.log 3 ≤
        (valleyCount w : ℝ) * (2 / ((phaseHeight w i : ℝ)-1)) := by
  obtain ⟨i,bs,_,he,hmin,hM,hpath⟩ := exists_minimum_decomposition w ha hd hi hne
  obtain ⟨X,Y,hX,hZ,hfloor,hlocal⟩ := minimum_block_paths hd hi hmin bs he hpath
  refine ⟨i,hmin,hM,?_⟩
  have ht := telescoping_blocks bs X Y (fun t ht => hM.trans_le (hfloor t ht)) hlocal
  rw [hX,hZ] at ht
  have hM' : (0:ℝ) < (phaseHeight w i : ℝ)-1 := sub_pos.mpr (by exact_mod_cast hM)
  have hb (t : ℕ) (hm : t ∈ range bs.length) :
      Real.log ((X t:ℝ)+1) - Real.log ((X t:ℝ)-1) ≤ 2 / ((phaseHeight w i:ℝ)-1) := by
    have hl : (phaseHeight w i:ℝ) ≤ X t := by exact_mod_cast hfloor t (mem_range.mp hm).le
    have hpos : (0:ℝ) < (X t:ℝ)-1 := by linarith
    rw [← Real.log_div (by positivity) hpos.ne']
    apply (Real.log_le_sub_one_of_pos (by positivity)).trans
    calc
      _ = 2 / ((X t:ℝ)-1) := by field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) hM' (by linarith)
  have hs := sum_le_sum hb
  rw [sum_const,card_range,nsmul_eq_mul] at hs
  rw [← he, List.length_rotate,(List.rotate_perm w i.val).sum_eq] at ht
  rw [count_of_rotation_decomposition he]
  linarith

end CollatzConjecture.ValleyBlocks

namespace CollatzConjecture.ValleyAnalytic

open Finset

/-- The logarithmic height available to a run whose initial and peak phases are odd. -/
noncomputable def budget (x : ℕ) : ℝ := Real.log (((x : ℝ) + 1) / 2)

noncomputable def slope : ℝ := Real.log 3 / Real.log 2

theorem slope_pos : 0 < slope := div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

private theorem run_le_budget {r x : ℕ} (hr : 2 ^ (r + 1) ≤ x + 1) :
    (r : ℝ) * Real.log 2 ≤ budget x := by
  have h2 : (2 : ℝ) ^ (r+1) ≤ (x : ℝ) + 1 := by exact_mod_cast hr
  rw [pow_succ] at h2
  have h := Real.log_le_log (by positivity : 0 < (2:ℝ)^r)
    (show (2 : ℝ)^r ≤ ((x : ℝ) + 1) / 2 by linarith)
  simpa [budget, Real.log_pow] using h

private theorem budget_step {r x y : ℕ} (hr : 2 ^ (r + 1) ≤ x + 1)
    (hxy : (y : ℝ) + 1 ≤ (3/2 : ℝ)^r * ((x : ℝ) + 1)) :
    budget y ≤ slope * budget x := by
  have h := Real.log_le_log (by positivity : 0 < ((y : ℝ)+1)/2)
    (show ((y : ℝ)+1)/2 ≤ (3/2 : ℝ)^r * (((x : ℝ)+1)/2) by linarith)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h32 : 0 ≤ Real.log (3/2 : ℝ) := Real.log_nonneg (by norm_num)
  have hru := run_le_budget hr
  have ht := mul_le_mul_of_nonneg_right hru h32
  rw [Real.log_div (by norm_num : (3:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0)] at h ht
  change budget y ≤ (Real.log 3 / Real.log 2) * budget x
  rw [div_mul_eq_mul_div, le_div_iff₀ h2]
  change budget y ≤ (r:ℝ) * (Real.log 3 - Real.log 2) + budget x at h
  have hmul := mul_le_mul_of_nonneg_right h h2.le
  linarith only [hmul, ht]

/-- All one-edges of a chain of valleys are paid for by the logarithmic height
of its first valley, amplified over the number of valleys. -/
theorem sum_ascents_le (m : ℕ) (r x : ℕ → ℕ)
    (hdiv : ∀ i < m, 2 ^ (r i + 1) ≤ x i + 1)
    (hstep : ∀ i < m, (x (i+1) : ℝ) + 1 ≤ (3/2 : ℝ)^(r i) * ((x i : ℝ) + 1)) :
    (∑ i ∈ range m, (r i : ℝ)) * Real.log 2 ≤
      (∑ i ∈ range m, slope ^ i) * budget (x 0) := by
  have hpoint (i : ℕ) (hi : i ≤ m) : budget (x i) ≤ slope^i * budget (x 0) := by
    induction i with
    | zero => simp
    | succ i ih =>
      calc
        _ ≤ slope * budget (x i) := budget_step (hdiv i (by omega)) (hstep i (by omega))
        _ ≤ slope * (slope ^ i * budget (x 0)) :=
          mul_le_mul_of_nonneg_left (ih (by omega)) slope_pos.le
        _ = _ := by rw [pow_succ]; ring
  rw [sum_mul, sum_mul]
  apply sum_le_sum
  intro i hi
  exact (run_le_budget (hdiv i (mem_range.mp hi))).trans (hpoint i (mem_range.mp hi).le)

theorem three_halves_le_slope : 3 / 2 ≤ slope := by
  have h := Real.log_le_log (by norm_num : (0:ℝ)<2^3) (by norm_num : (2:ℝ)^3 ≤ 3^2)
  rw [Real.log_pow, Real.log_pow] at h
  change _ ≤ Real.log 3 / Real.log 2
  apply (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr
  push_cast at h
  linarith

/-- Convenient form for combining one-edge density with a height-dependent
bound for the cycle's positive logarithmic defect. -/
theorem period_le_log_min {k M m : ℕ} (hM : 0 < M) (r x : ℕ → ℕ) (hx : x 0 = M)
    (hdiv : ∀ i < m, 2 ^ (r i + 1) ≤ x i + 1)
    (hstep : ∀ i < m, (x (i+1) : ℝ) + 1 ≤ (3/2 : ℝ)^(r i) * ((x i : ℝ) + 1))
    (hcount : k ≤ 3 * ∑ i ∈ range m, r i) :
    (k : ℝ) ≤ 12 * slope^m * Real.log M := by
  have hb := sum_ascents_le m r x hdiv hstep
  rw [hx] at hb
  have hMR : 1 ≤ (M:ℝ) := by exact_mod_cast hM
  have hlog : budget M ≤ Real.log M :=
    Real.log_le_log (by positivity) (by linarith)
  have hsum0 : 0 ≤ ∑ i ∈ range m, slope^i :=
    sum_nonneg (fun i _ => pow_nonneg slope_pos.le i)
  have hg := geom_sum_mul slope m
  have hg' : ∑ i ∈ range m, slope^i ≤ 2 * slope^m := by
    nlinarith [mul_nonneg hsum0 (sub_nonneg.mpr three_halves_le_slope)]
  have hb' := hb.trans (mul_le_mul_of_nonneg_left hlog hsum0)
  have hb'' := hb'.trans (mul_le_mul_of_nonneg_right hg' (Real.log_nonneg hMR))
  have hc : (k : ℝ) ≤ 3 * ∑ i ∈ range m, (r i : ℝ) := by exact_mod_cast hcount
  have ha : 0 ≤ ∑ i ∈ range m, (r i : ℝ) := sum_nonneg (fun i _ => Nat.cast_nonneg _)
  nlinarith only [hc, hb'', mul_nonneg ha (show 0 ≤ Real.log 2 - 1/2 by
    linarith [Real.log_two_gt_d9])]

noncomputable def logCost (k : ℝ) : ℝ :=
  10^12 * (Real.log k / Real.log 2 + 1)^5

/-- The explicit two-log estimate forces logarithmic growth in the number of
valleys, when combined with the trajectory and height restrictions above. -/
theorem eventually_many_valleys_fraction {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ (m M : ℕ), 0 < M →
      (k : ℝ) ≤ 12 * slope^m * Real.log M →
      Real.exp (-logCost k) ≤ (k : ℝ) / M →
      (1-ε) * Real.log k ≤ (m : ℝ) * Real.log slope := by
  let D : ℝ := 12 * (1 + 243 * 10^12)
  have hD : 0 < D := by norm_num [D]
  have hdec := (isLittleO_log_rpow_rpow_atTop (5:ℝ) hε).bound (inv_pos.mpr hD)
  have hlog := Real.tendsto_log_atTop.eventually_ge_atTop 1
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hdec,
    tendsto_natCast_atTop_atTop.eventually hlog, Filter.eventually_ge_atTop 1]
    with k hk hL hk1
  intro m M hM hperiod hsmall
  have hkR : 0 < (k:ℝ) := by exact_mod_cast hk1
  have hMR : 0 < (M:ℝ) := by exact_mod_cast hM
  have hlog0 : 0 ≤ Real.log k := by linarith
  change ‖Real.log (k:ℝ) ^ (5:ℝ)‖ ≤ D⁻¹ * ‖(k:ℝ) ^ ε‖ at hk
  rw [show (5:ℝ) = ((5:ℕ):ℝ) by norm_num, Real.rpow_natCast,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    ← div_eq_inv_mul] at hk
  have hDk := (le_div_iff₀ hD).mp hk
  have ht := Real.log_le_log (Real.exp_pos _) hsmall
  rw [Real.log_exp, Real.log_div hkR.ne' hMR.ne'] at ht
  have hlin : Real.log k / Real.log 2 ≤ 2 * Real.log k := by
    apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr
    nlinarith [mul_nonneg hlog0 (show 0 ≤ Real.log 2 - 1/2 by linarith [Real.log_two_gt_d9])]
  have hp5 := pow_le_pow_left₀ (by positivity : 0 ≤ Real.log k / Real.log 2 + 1)
    (show Real.log k / Real.log 2 + 1 ≤ 3 * Real.log k by linarith) 5
  have hg5 : Real.log k ≤ Real.log k ^ 5 :=
    by simpa only [pow_one] using pow_le_pow_right₀ hL (show 1 ≤ 5 by decide)
  have hreg : 12 * Real.log M ≤ (k:ℝ)^ε := by
    unfold logCost at ht
    dsimp [D] at hDk
    nlinarith only [ht, hDk, hp5, hg5]
  have hprod := mul_le_mul_of_nonneg_left hreg (pow_nonneg slope_pos.le m)
  have ha : (k:ℝ) ≤ slope^m * (k:ℝ)^ε := by
    linarith only [hperiod, hprod]
  have hl := Real.log_le_log hkR ha
  rw [Real.log_mul (pow_pos slope_pos _).ne' (Real.rpow_pos_of_pos hkR _).ne',
    Real.log_pow, Real.log_rpow hkR] at hl
  linarith

theorem eventually_many_valleys :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ (m M : ℕ), 0 < M →
      (k : ℝ) ≤ 12 * slope^m * Real.log M →
      Real.exp (-logCost k) ≤ (k : ℝ) / M →
      Real.log k ≤ 2 * (m : ℝ) * Real.log slope := by
  filter_upwards [eventually_many_valleys_fraction (by norm_num : (0:ℝ) < 1/2)] with k hk
  intro m M hM hp hd
  linarith only [hk m M hM hp hd]

end CollatzConjecture.ValleyAnalytic
