import Mathlib.Data.Nat.Bits
import Collatz.Community.Ledger.HeightOneInverseWordPrefix
import Collatz.Community.Ledger.HeightOneInverseWordPrefix24Data

namespace CollatzConjecture.HeightOneInverseWordEnumeration

def eligible : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => [0]
  | n+1, x, K =>
    (eligible n (2*x-1) K).map (Nat.bit false) ++
      (if x%3=0 ∧ K>0 then (eligible n (2*(x/3)) (K-1)).map (Nat.bit true) else [])

end CollatzConjecture.HeightOneInverseWordEnumeration

namespace CollatzConjecture.HeightOneInverseWordEnumeration

def position (t : Array ℕ) (value : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => t.size
  | fuel+1, lo, hi =>
    let mid := (lo+hi)/2
    if h : mid < t.size then
      if h₁ : t[mid] = value then mid else if t[mid] < value then
        position t value fuel (mid+1) hi else position t value fuel lo mid
    else t.size

def present (t : Array ℕ) (value : ℕ) : Bool :=
  t[position t value 14 0 t.size]? == some value

theorem present_mem (t : Array ℕ) (z : ℕ) (ok : present t z) : z ∈ t.toList := by
  have found : t[position t z 14 0 t.size]? = some z := beq_iff_eq.mp ok
  exact List.mem_of_getElem? (by simpa using found)

end CollatzConjecture.HeightOneInverseWordEnumeration

namespace CollatzConjecture.HeightOneInverseWordEnumeration

def testLeaves (pred : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, value, _ => pred value
  | n+1, x, K, value, unit =>
    testLeaves pred n (2*x-1) K value (2*unit) &&
     (if x%3=0 ∧ K>0 then testLeaves pred n (2*(x/3)) (K-1) (value+unit) (2*unit) else true)

theorem leaves_accept (pred : ℕ → Bool) (n x K value unit c : ℕ)
    (cert : testLeaves pred n x K value unit) (mem : c ∈ eligible n x K) :
    pred (value+unit*c)=true := by
  induction n generalizing x K value unit c with
  | zero =>
    simp [eligible] at mem
    subst c
    simpa [testLeaves] using cert
  | succ n ih =>
    simp only [testLeaves, Bool.and_eq_true] at cert
    simp only [eligible,List.mem_append] at mem
    rcases mem with mem | mem
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
      have ok := ih _ _ _ _ a cert.1 ha
      simpa [Nat.bit_val,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using ok
    · split at mem
      next hp =>
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
        have ok := ih _ _ _ _ a (by simpa [hp] using cert.2) ha
        have eq : value+unit*Nat.bit true a=value+unit+(2*unit)*a := by
          simp [Nat.bit_val,Nat.mul_add,Nat.mul_left_comm,Nat.mul_comm,Nat.add_assoc,Nat.add_comm]
        rw [eq];exact ok
      next => simp at mem


end CollatzConjecture.HeightOneInverseWordEnumeration

namespace CollatzConjecture.HeightOneInverseWordEnumeration

@[irreducible] def Includes (back : Array ℕ) (pick : ℕ → Array ℕ) : Prop :=
  ∀ z, z∈(pick z).toList → z∈back.toList

theorem pick_leaf (page : Array ℕ) : Includes page (fun _=>page) := by
  unfold Includes
  exact fun _ h=>h

theorem pick_append (a b : Array ℕ) (f g : ℕ → Array ℕ) (cut : ℕ)
    (left : Includes a f) (right : Includes b g) :
    Includes (a++b) (fun z=>if z≤cut then f z else g z) := by
  unfold Includes at *
  intro z h
  rw [Array.toList_append]
  by_cases hc : z≤cut
  · exact List.mem_append_left _ (left z (by simpa [hc] using h))
  · exact List.mem_append_right _ (right z (by simpa [hc] using h))

theorem includes_transport (a b : Array ℕ) (f : ℕ → Array ℕ)
    (eq : a=b) (incl : Includes a f) : Includes b f := eq ▸ incl

theorem use_page (a:Array ℕ) (f:ℕ→Array ℕ) (inc:Includes a f) (z:ℕ)
    (ok: present (f z) z) : z∈a.toList := by
  unfold Includes at inc
  exact inc z (present_mem _ _ ok)

end CollatzConjecture.HeightOneInverseWordEnumeration

namespace CollatzConjecture.HeightOneInverseWordEnumeration

theorem join_even (pred : ℕ → Bool) (n x K v u : ℕ)
    (skip: ¬(x%3=0 ∧ K>0))
    (a:testLeaves pred n (2*x-1) K v (2*u)) :
    testLeaves pred (n+1) x K v u := by simp only [testLeaves, if_neg skip, Bool.and_true];exact a

theorem join_pair (pred : ℕ → Bool) (n x K v u : ℕ)
    (take: x%3=0 ∧ K>0)
    (a:testLeaves pred n (2*x-1) K v (2*u))
    (b:testLeaves pred n (2*(x/3)) (K-1) (v+u) (2*u)) :
    testLeaves pred (n+1) x K v u := by
  simp only [testLeaves, if_pos take, Bool.and_eq_true];exact ⟨a,b⟩

end CollatzConjecture.HeightOneInverseWordEnumeration

namespace CollatzConjecture.HeightOneInverseWordListedSources

open HeightOneInverseWordPrefix HeightOneInverseWordTail HeightOneInverseWordPrefix24Data

def wordCode : List Bool → ℕ
  | [] => 0
  | b::w => Nat.bit b (wordCode w)

private theorem bit_at {w : List Bool} (i : ℕ) (hi : i<w.length) :
    (wordCode w).testBit i = w[i] := by
  induction w generalizing i with
  | nil => simp at hi
  | cons b w ih =>
    cases i with
    | zero => simp [wordCode,Nat.testBit_bit_zero]
    | succ i =>
      simp only [wordCode, Nat.testBit_bit_succ, List.getElem_cons_succ]
      exact ih i (by simpa using hi)

theorem decode_code (w : List Bool) (hw : w.length=24) :
    decode (wordCode w) = w := by
  apply List.ext_getElem (by simp [decode,hw])
  intro i h₁ h₂
  simp only [decode, List.getElem_map, List.getElem_range, bit_at i h₂]

def eligible : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => [0]
  | n+1, x, K =>
    (eligible n (2*x-1) K).map (Nat.bit false) ++
      (if x%3=0 ∧ K>0 then (eligible n (2*(x/3)) (K-1)).map (Nat.bit true) else [])

theorem native_mem (w : List Bool) {x v K : ℕ} (hx : x>0) (hv : K<v) (s : ℕ)
    (leg : Legal (x+3^v*s) w) (cost : odds w≤K) :
    wordCode w ∈ eligible w.length x K := by
  induction w generalizing x v K s with
  | nil => simp [eligible,wordCode]
  | cons b w ih =>
    cases b
    · change Legal (2*(x+3^v*s)-1) w at leg
      have st : 2*(x+3^v*s)-1=(2*x-1)+3^v*(2*s) := by
        rw [Nat.mul_add];have hc : 2*(3^v*s)=3^v*(2*s) := by ring
        omega
      rw [st] at leg
      simp only [odds_cons_false] at cost
      have mem := ih (by omega : 0<2*x-1) hv (2*s) leg cost
      simp only [wordCode,List.length_cons,eligible,List.mem_append,List.mem_map]
      exact Or.inl ⟨wordCode w,mem,rfl⟩
    · obtain ⟨div,leg⟩ := leg
      obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : v≠0)
      have factor : 3^(v+1)*s=3*(3^v*s) := by rw [pow_succ];ring
      rw [factor] at div leg
      have divx : 3 ∣ x := by omega
      have hmod := Nat.mod_eq_zero_of_dvd divx
      have st : 2*((x+3*(3^v*s))/3)=2*(x/3)+3^v*(2*s) := by
        rw [Nat.add_mul_div_left _ _ (by decide : 0<3)];ring
      rw [st] at leg
      simp only [odds_cons_true] at cost
      have mem := ih (by omega : 0<2*(x/3)) (by omega : K-1<v) (2*s) leg (by omega : odds w≤K-1)
      simp only [wordCode,List.length_cons,eligible,List.mem_append]
      right
      rw [if_pos ⟨hmod,by omega⟩]
      exact List.mem_map.mpr ⟨wordCode w,mem,rfl⟩


end CollatzConjecture.HeightOneInverseWordListedSources

namespace CollatzConjecture.HeightOneInverseWordListBridge

open HeightOneInverseWordPrefix HeightOneInverseWordTail HeightOneInverseWordPrefix24Data
open HeightOneInverseWordEnumeration
open HeightOneInverseWordListedSources (wordCode native_mem decode_code)

theorem enumeration_agrees (n x K : ℕ) :
  HeightOneInverseWordListedSources.eligible n x K = eligible n x K := by
  induction n generalizing x K with
  | zero => rfl
  | succ n ih =>
    simp only [HeightOneInverseWordListedSources.eligible, eligible, ih]

theorem lower {x K:ℕ} (pos:0<x) (table:Array ℕ) (pick:ℕ→Array ℕ)
    (included:Includes table pick)
    (cert:testLeaves (fun z=>present (pick z) z) 23 (2*x-1) K 0 2)
    (s:ℕ) (w:List Bool) (hw:w.length=23)
    (legal:Legal (x+3^(K+1)*s) (false::w)) (cap:odds (false::w)≤K) :
    ∃ c ∈ table.toList, decode c=false::w := by
  have shift : 2*(x+3^(K+1)*s)-1=(2*x-1)+3^(K+1)*(2*s) := by
    rw [Nat.mul_add, Nat.mul_left_comm 2 (3^(K+1)) s];omega
  change Legal (2*(x+3^(K+1)*s)-1) w at legal
  rw [shift] at legal
  have mem := native_mem w (by omega : 0<2*x-1) (Nat.lt_succ_self K) (2*s) legal (by simpa [odds] using cap)
  rw [hw,enumeration_agrees] at mem
  have selected := leaves_accept _ _ _ _ _ _ _ cert mem
  refine ⟨wordCode (false::w), ?_, decode_code _ (by simp [hw])⟩
  apply use_page table pick included
  simpa [wordCode, Nat.bit_val] using selected

theorem upper {x K:ℕ} (pos:0<x) (table:Array ℕ) (pick:ℕ→Array ℕ)
    (included:Includes table pick)
    (cert:testLeaves (fun z=>present (pick z) z) 24 x K 0 1)
    (s:ℕ) (w:List Bool) (hw:w.length=24)
    (legal:Legal (x+3^(K+1)*s) w) (cap:odds w≤K) :
    ∃ c ∈ table.toList, decode c=w := by
  have mem := native_mem w pos (Nat.lt_succ_self K) s legal cap
  rw [hw,enumeration_agrees] at mem
  have selected := leaves_accept _ _ _ _ _ _ _ cert mem
  refine ⟨wordCode w,?_,decode_code _ hw⟩
  apply use_page table pick included
  simpa using selected

end CollatzConjecture.HeightOneInverseWordListBridge

namespace CollatzConjecture.HeightOneInverseWordTableAt
open HeightOneInverseWordPrefix24Data
set_option maxRecDepth 20000

theorem same0 (a b c d e f : Array ℕ) :
    (match (0:Fin 6).val with
      | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => f) = a := rfl
theorem same1 (a b c d e f : Array ℕ) :
    (match (1:Fin 6).val with
      | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => f) = b := rfl
theorem same2 (a b c d e f : Array ℕ) :
    (match (2:Fin 6).val with
      | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => f) = c := rfl
theorem same3 (a b c d e f : Array ℕ) :
    (match (3:Fin 6).val with
      | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => f) = d := rfl
theorem same4 (a b c d e f : Array ℕ) :
    (match (4:Fin 6).val with
      | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => f) = e := rfl
theorem same5 (a b c d e f : Array ℕ) :
    (match (5:Fin 6).val with
      | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => f) = f := rfl
attribute [local irreducible] codes0 codes1 codes2 codes3 codes4 codes5
theorem id0 : codes (0:Fin 6) = codes0 := by
  unfold codes
  exact same0 codes0 codes1 codes2 codes3 codes4 codes5

theorem id1 : codes (1:Fin 6) = codes1 := by
  unfold codes
  exact same1 codes0 codes1 codes2 codes3 codes4 codes5

theorem id2 : codes (2:Fin 6) = codes2 := by
  unfold codes
  exact same2 codes0 codes1 codes2 codes3 codes4 codes5

theorem id3 : codes (3:Fin 6) = codes3 := by
  unfold codes
  exact same3 codes0 codes1 codes2 codes3 codes4 codes5

theorem id4 : codes (4:Fin 6) = codes4 := by
  unfold codes
  exact same4 codes0 codes1 codes2 codes3 codes4 codes5

theorem id5 : codes (5:Fin 6) = codes5 := by
  unfold codes
  exact same5 codes0 codes1 codes2 codes3 codes4 codes5

end CollatzConjecture.HeightOneInverseWordTableAt

#print axioms CollatzConjecture.HeightOneInverseWordListBridge.lower
#print axioms CollatzConjecture.HeightOneInverseWordListBridge.upper
