import Collatz.Community.Ledger.ParityCylinder
import Collatz.Community.Routes.MarkedWindowDeviation

noncomputable section
open Finset Function
namespace CollatzConjecture.MarkedDeviation

abbrev Bit := Fin 2
abbrev State := Fin 8
abbrev Word (N : ℕ) := Fin N → Bit

def tilt : ℝ := 10001/10000
def weight : State → ℝ := ![1001923,1001902,1000021,1003761,1000021,1000000,1000624,1006878]
def next (s : State) (b : Bit) : State := ⟨(2*s.val+b.val)%8,Nat.mod_lt _ (by decide)⟩
def increment (s : State) (b : Bit) : ℤ :=
  50*(if 6 ≤ s.val ∧ (s.val%2=1 ∨ b.val=1) then 1 else 0)-19*(if 4 ≤ s.val then 1 else 0)

theorem tilt_pos : 0 < tilt := by norm_num [tilt]
theorem tilt_ge_one : 1 ≤ tilt := by norm_num [tilt]
theorem weight_bounds (s : State) : 1000000 ≤ weight s ∧ weight s ≤ 2000000 := by
  fin_cases s <;> norm_num [weight]

/-- Eight exact rational inequalities; the search that found the integers
is not a premise of the certificate. -/
theorem certificate (s : State) :
    tilt^(increment s 0)*weight (next s 0)+tilt^(increment s 1)*weight (next s 1) ≤ 2*weight s := by
  fin_cases s <;> norm_num [tilt,increment,next,weight]

def runScore : (N : ℕ) → State → Word N → ℤ
  | 0,_,_ => 0
  | N+1,s,w => increment s (w 0)+runScore N (next s (w 0)) (Fin.tail w)
def runEnd : (N : ℕ) → State → Word N → State
  | 0,s,_ => s
  | N+1,s,w => runEnd N (next s (w 0)) (Fin.tail w)
def pathWeight (N : ℕ) (s : State) (w : Word N) : ℝ :=
  tilt^(runScore N s w)*weight (runEnd N s w)

theorem pathWeight_nonneg (N : ℕ) (s : State) (w : Word N) : 0 ≤ pathWeight N s w :=
  mul_nonneg (zpow_nonneg tilt_pos.le _) (le_trans (by norm_num) (weight_bounds _).1)

theorem pathWeight_succ (N : ℕ) (s : State) (w : Word (N+1)) :
    pathWeight (N+1) s w = tilt^(increment s (w 0))*pathWeight N (next s (w 0)) (Fin.tail w) := by
  unfold pathWeight
  rw [runScore,runEnd,zpow_add₀ tilt_pos.ne']
  ring

theorem sum_words_succ (N : ℕ) (F : Word (N+1) → ℝ) :
    (∑ w : Word (N+1),F w)=∑ b : Bit,∑ u : Word N,F (Fin.cons b u) := by
  calc
    _ = ∑ p : Bit × Word N,F (Fin.cons p.1 p.2) :=
      (Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (N+1) => Bit)) F).symm
    _ = _ := Fintype.sum_prod_type _

theorem pathWeight_sum_le (N : ℕ) (s : State) :
    (∑ w : Word N,pathWeight N s w) ≤ (2:ℝ)^N*weight s := by
  induction N generalizing s with
  | zero => simp [pathWeight,runScore,runEnd]
  | succ N ih =>
    rw [sum_words_succ]
    simp_rw [pathWeight_succ,Fin.cons_zero,Fin.tail_cons]
    calc
      _ = ∑ b : Bit,tilt^(increment s b)*(∑ u : Word N,pathWeight N (next s b) u) := by
        simp_rw [Finset.mul_sum]
      _ ≤ ∑ b : Bit,tilt^(increment s b)*((2:ℝ)^N*weight (next s b)) :=
        sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left (ih _) (zpow_nonneg tilt_pos.le _))
      _ = (2:ℝ)^N*(tilt^(increment s 0)*weight (next s 0)+tilt^(increment s 1)*weight (next s 1)) := by
        rw [Fin.sum_univ_two]; ring
      _ ≤ (2:ℝ)^N*(2*weight s) := mul_le_mul_of_nonneg_left (certificate s) (by positivity)
      _ = _ := by rw [pow_succ]; ring

theorem score_moment_le (N : ℕ) (s : State) :
    (∑ w : Word N,tilt^(runScore N s w)) ≤ 2*(2:ℝ)^N := by
  have hlow : 1000000*(∑ w : Word N,tilt^(runScore N s w)) ≤
      ∑ w : Word N,pathWeight N s w := by
    rw [mul_sum]
    apply sum_le_sum
    intro w _
    unfold pathWeight
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left (weight_bounds (runEnd N s w)).1
      (zpow_nonneg tilt_pos.le (runScore N s w))
  have hhigh := (pathWeight_sum_le N s).trans
    (mul_le_mul_of_nonneg_left (weight_bounds s).2 (by positivity : 0 ≤ (2:ℝ)^N))
  linarith

def pack (w : Word 3) : State := ⟨4*(w 0).val+2*(w 1).val+(w 2).val,by
  have h0 := (w 0).isLt; have h1 := (w 1).isLt; have h2 := (w 2).isLt; omega⟩

theorem pack_bijective : Bijective pack := by decide

def splitEquiv (K P : ℕ) : Word (K+P) ≃ Word K × Word P where
  toFun w := (fun i =>w (Fin.castAdd P i),fun i =>w (Fin.natAdd K i))
  invFun w := Fin.append w.1 w.2
  left_inv w := Fin.append_castAdd_natAdd
  right_inv w := by
    rcases w with ⟨u,v⟩
    simp only [Fin.append_left,Fin.append_right]

def wordScore (N : ℕ) (w : Word (N+3)) : ℤ :=
  runScore N (pack (fun i =>w ⟨i.val,by omega⟩)) (fun i =>w ⟨3+i.val,by omega⟩)

theorem word_score_moment (N : ℕ) :
    (∑ w : Word (N+3),tilt^(wordScore N w)) ≤ 2*(2:ℝ)^(N+3) := by
  let e : Word (N+3) ≃ Word 3 × Word N :=
    ((Equiv.arrowCongr (finCongr (by omega : N+3=3+N)) (Equiv.refl Bit))).trans (splitEquiv 3 N)
  have heq : (∑ w : Word (N+3),tilt^(wordScore N w)) =
      ∑ u : Word 3,∑ v : Word N,tilt^(runScore N (pack u) v) := by
    calc
      _ = ∑ q : Word 3 × Word N,tilt^(runScore N (pack q.1) q.2) := by
        apply Fintype.sum_equiv e
        intro w
        rfl
      _ = _ := Fintype.sum_prod_type _
  rw [heq]
  calc
    _ ≤ ∑ _u : Word 3,2*(2:ℝ)^N := sum_le_sum (fun u _ => score_moment_le N (pack u))
    _ = _ := by simp [Fintype.card_pi,pow_add]; ring

/-- Free prefix and suffix bits do not bias a selected observation window. -/
theorem sum_word_window (c K P : ℕ) (F : Word K → ℝ) :
    (∑ w : Word (c+K+P),F (fun i =>w ⟨c+i.val,by omega⟩)) =
      (2:ℝ)^(c+P)*(∑ w : Word K,F w) := by
  let e : Word (c+K+P) ≃ Word c × (Word K × Word P) :=
    (Equiv.arrowCongr (finCongr (by omega : c+K+P=c+(K+P))) (Equiv.refl Bit)).trans
      ((splitEquiv c (K+P)).trans (Equiv.prodCongr (Equiv.refl _) (splitEquiv K P)))
  have heq : (∑ w : Word (c+K+P),F (fun i =>w ⟨c+i.val,by omega⟩)) =
      ∑ u : Word c,∑ v : Word K,∑ _z : Word P,F v := by
    calc
      _ = ∑ q : Word c × (Word K × Word P),F q.2.1 := by
        apply Fintype.sum_equiv e
        intro w
        rfl
      _ = _ := by simp only [Fintype.sum_prod_type]
  rw [heq]
  simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [←mul_sum]
  rw [pow_add]
  ring

def windowWord (H c N : ℕ) (w : Word (H+3)) : Word (N+3) :=
  fun i =>w ⟨(c+i.val)%(H+3),Nat.mod_lt _ (by omega)⟩
def windowScore (H c N : ℕ) (w : Word (H+3)) : ℤ := wordScore N (windowWord H c N w)

theorem window_moment (H c N : ℕ) (h : c+N ≤ H) :
    (∑ w : Word (H+3),tilt^(windowScore H c N w)) ≤ 2*(2:ℝ)^(H+3) := by
  let P := H-c-N
  have hs : H+3=c+(N+3)+P := by dsimp [P]; omega
  let e : Word (H+3) ≃ Word (c+(N+3)+P) :=
    Equiv.arrowCongr (finCongr hs) (Equiv.refl Bit)
  have heq : (∑ w : Word (H+3),tilt^(windowScore H c N w)) =
      ∑ w : Word (c+(N+3)+P),tilt^(wordScore N (fun i =>w ⟨c+i.val,by omega⟩)) := by
    apply Fintype.sum_equiv e
    intro w
    congr 1
    unfold windowScore windowWord
    congr 1
    funext i
    congr 1
    apply Fin.ext
    exact Nat.mod_eq_of_lt (by omega)
  rw [heq,sum_word_window c (N+3) P (fun w =>tilt^(wordScore N w))]
  calc
    _ ≤ (2:ℝ)^(c+P)*(2*(2:ℝ)^(N+3)) :=
      mul_le_mul_of_nonneg_left (word_score_moment N) (by positivity)
    _ = _ := by
      have hx : c+P+(N+3)=H+3 := by omega
      rw [show (2:ℝ)^(c+P)*(2*(2:ℝ)^(N+3))=2*((2:ℝ)^(c+P)*(2:ℝ)^(N+3)) by ring,
        ←pow_add,hx]

def codeBad (H L : ℕ) (w : Word (H+3)) : Prop :=
  ∃ c N : ℕ,c+N ≤ H ∧ (L:ℤ) ≤ windowScore H c N w

def badWords (H L : ℕ) : Finset (Word (H+3)) := by
  classical
  exact univ.filter (codeBad H L)

theorem one_window_card (H L c N : ℕ) (h : c+N ≤ H) :
    (((univ : Finset (Word (H+3))).filter (fun w => (L:ℤ) ≤ windowScore H c N w)).card : ℝ) ≤
      2*(2:ℝ)^(H+3)*(10000/10001:ℝ)^L := by
  classical
  let A := (univ : Finset (Word (H+3))).filter (fun w => (L:ℤ) ≤ windowScore H c N w)
  have hm : (A.card:ℝ)*tilt^L ≤ ∑ w : Word (H+3),tilt^(windowScore H c N w) := by
    calc
      _ = ∑ _w ∈ A,tilt^L := by simp
      _ ≤ ∑ w ∈ A,tilt^(windowScore H c N w) := by
        apply sum_le_sum
        intro w hw
        simpa only [zpow_natCast] using zpow_le_zpow_right₀ tilt_ge_one (mem_filter.mp hw).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun w _ _ =>(zpow_pos tilt_pos _).le)
  have ht := mul_le_mul_of_nonneg_right (hm.trans (window_moment H c N h))
    (show 0 ≤ (10000/10001:ℝ)^L by positivity)
  have hi : tilt^L*(10000/10001:ℝ)^L=1 := by
    rw [←mul_pow,show tilt*(10000/10001:ℝ)=1 by norm_num [tilt],one_pow]
  simpa only [mul_assoc,hi,mul_one] using ht

theorem all_window_word_card (H L : ℕ) :
    ((badWords H L).card : ℝ) ≤
      2*((H:ℝ)+1)^2*(2:ℝ)^(H+3)*(10000/10001:ℝ)^L := by
  classical
  let S := Fin (H+1) × Fin (H+1)
  let A : S → Finset (Word (H+3)) := fun p =>
    if p.1.val+p.2.val ≤ H then
      univ.filter (fun w => (L:ℤ) ≤ windowScore H p.1.val p.2.val w) else ∅
  have hsub : (univ.filter (codeBad H L)) ⊆ (univ : Finset S).biUnion A := by
    intro w hw
    obtain ⟨c,N,h,hz⟩ := (mem_filter.mp hw).2
    let p : S := (⟨c,by omega⟩,⟨N,by omega⟩)
    apply mem_biUnion.mpr
    refine ⟨p,mem_univ _,?_⟩
    change w ∈ if c+N ≤ H then _ else _
    rw [ite_eq_left h]
    exact mem_filter.mpr ⟨mem_univ _,hz⟩
  have hc (p : S) : ((A p).card:ℝ) ≤ 2*(2:ℝ)^(H+3)*(10000/10001:ℝ)^L := by
    dsimp only [A]
    split_ifs with h
    · exact one_window_card H L p.1.val p.2.val h
    · simp only [card_empty,Nat.cast_zero]
      positivity
  have hcard := (card_le_card hsub).trans (card_biUnion_le)
  calc
    _ ≤ ∑ p : S,((A p).card:ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ _p : S,2*(2:ℝ)^(H+3)*(10000/10001:ℝ)^L := sum_le_sum (fun p _ =>hc p)
    _ = _ := by
      simp only [sum_const,card_univ,nsmul_eq_mul]
      dsimp only [S]
      simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      ring

end CollatzConjecture.MarkedDeviation

noncomputable section
open Finset Function Filter
open scoped Topology
namespace CollatzConjecture.MarkedDeviation
open ParityCylinder Routes.MarkedWindowDeviation

def orbitBit (n j : ℕ) : Bit := ⟨shortcutStep^[j] n%2,Nat.mod_lt _ (by decide)⟩
def memory (n : ℕ) : State := pack ![orbitBit n 0,orbitBit n 1,orbitBit n 2]

theorem pack_shift (b0 b1 b2 b3 : Bit) :
    next (pack ![b0,b1,b2]) b3=pack ![b1,b2,b3] := by
  fin_cases b0 <;> fin_cases b1 <;> fin_cases b2 <;> fin_cases b3 <;> decide

theorem orbitBit_step (n j : ℕ) : orbitBit (shortcutStep n) j=orbitBit n (j+1) := by
  apply Fin.ext
  simp only [orbitBit,iterate_succ_apply]

theorem memory_next (n : ℕ) : next (memory n) (orbitBit n 3)=memory (shortcutStep n) := by
  rw [memory,pack_shift]
  simp only [memory,orbitBit_step]

theorem increment_actual (n : ℕ) :
    increment (memory n) (orbitBit n 3)=50*(mark n:ℤ)-19*((n%2:ℕ):ℤ) := by
  let r := n%16
  have hcode : parityCode 4 n=parityCode 4 r := by
    simpa only [show (2:ℕ)^4=16 by decide] using (parityCode_mod_pow 4 n).symm
  have hb (j : ℕ) (hj : j < 4) : orbitBit n j=orbitBit r j :=
    congrArg (fun w : Word 4 =>w ⟨j,hj⟩) hcode
  have hm : mark n=mark r := by simp only [mark_formula,r,Nat.mod_mod]
  have hp : n%2=r%2 := by dsimp [r]; omega
  unfold memory
  rw [hb 0 (by decide),hb 1 (by decide),hb 2 (by decide),hb 3 (by decide),hm,hp]
  have hr : r < 16 := Nat.mod_lt _ (by decide)
  interval_cases r <;> norm_num [pack,orbitBit,increment,mark_formula,shortcutStep]

theorem oddCount_succ (N n : ℕ) :
    shortcutOddCount (N+1) n=shortcutOddCount N (shortcutStep n)+n%2 := by
  change shortcutOddCount N (shortcutStep n)+(if Even n then 0 else 1)=_
  congr 1
  by_cases he : Even n
  · rw [ite_eq_left he]
    exact (Nat.even_iff.mp he).symm
  · rw [ite_eq_right he]
    have hn : n%2 ≠ 0 := fun h =>he (Nat.even_iff.mpr h)
    omega

theorem markedCount_succ (N n : ℕ) :
    markedCount (N+1) n=mark n+markedCount N (shortcutStep n) := by
  rw [markedCount_formula,sum_range_succ']
  simp_rw [iterate_succ_apply]
  rw [←markedCount_formula,iterate_zero_apply]
  ring

theorem runScore_actual (N n : ℕ) :
    runScore N (memory n) (fun i =>orbitBit n (3+i.val))=
      50*(markedCount N n:ℤ)-19*(shortcutOddCount N n:ℤ) := by
  induction N generalizing n with
  | zero => simp only [runScore,markedCount_formula,sum_range_zero,Nat.cast_zero,shortcutOddCount,
      mul_zero,sub_zero]
  | succ N ih =>
    have ht : Fin.tail (fun i : Fin (N+1) =>orbitBit n (3+i.val))=
        (fun i : Fin N =>orbitBit (shortcutStep n) (3+i.val)) := by
      funext i
      simp only [Fin.tail,orbitBit_step,Fin.val_succ,Nat.add_assoc]
    rw [runScore]
    simp only [Fin.val_zero,add_zero]
    rw [increment_actual,memory_next,ht,ih,markedCount_succ,oddCount_succ]
    push_cast
    ring

theorem wordScore_actual (N n : ℕ) : wordScore N (parityCode (N+3) n)=
    50*(markedCount N n:ℤ)-19*(shortcutOddCount N n:ℤ) := by
  have heq : wordScore N (parityCode (N+3) n)=runScore N (memory n) (fun i =>orbitBit n (3+i.val)) := by
    unfold wordScore memory
    congr 1
  rw [heq,runScore_actual]

theorem windowWord_actual (H c N n : ℕ) (h : c+N ≤ H) :
    windowWord H c N (parityCode (H+3) n)=parityCode (N+3) (shortcutStep^[c] n) := by
  funext i
  apply Fin.ext
  change shortcutStep^[(c+i.val)%(H+3)] n%2=shortcutStep^[i.val] (shortcutStep^[c] n)%2
  rw [show (c+i.val)%(H+3)=c+i.val from Nat.mod_eq_of_lt (by omega),←iterate_add_apply,Nat.add_comm c i.val]

theorem windowScore_actual (H c N n : ℕ) (h : c+N ≤ H) :
    windowScore H c N (parityCode (H+3) n)=
      50*(markedCount N (shortcutStep^[c] n):ℤ)-19*(shortcutOddCount N (shortcutStep^[c] n):ℤ) := by
  unfold windowScore
  rw [windowWord_actual H c N n h,wordScore_actual]

theorem badSource_codeBad {H L B n : ℕ} (hn : n ∈ badSources H L B) :
    codeBad H L (parityCode (H+3) n) := by
  obtain ⟨_,c,N,h,hodd,hmark⟩ := (badSources_mem H L B n).mp hn
  refine ⟨c,N,h,?_⟩
  rw [windowScore_actual H c N n h]
  omega

def codedSources (H L B : ℕ) : Finset ℕ := by
  classical
  exact (range B).filter (fun n =>codeBad H L (parityCode (H+3) n))

theorem complete_coded_source_block (H L : ℕ) :
    ((codedSources H L (2^(H+3))).card:ℝ) ≤
      2*((H:ℝ)+1)^2*(2:ℝ)^(H+3)*(10000/10001:ℝ)^L := by
  classical
  let A := (range (2^(H+3))).filter (fun n =>codeBad H L (parityCode (H+3) n))
  have hinj : Set.InjOn (parityCode (H+3)) ↑A := by
    intro n hn m hm he
    have hnb : n < 2^(H+3) := mem_range.mp (mem_filter.mp hn).1
    have hmb : m < 2^(H+3) := mem_range.mp (mem_filter.mp hm).1
    exact congrArg Fin.val ((parityCode_residue_injective (H+3))
      (show parityCode (H+3) (⟨n,hnb⟩:Fin (2^(H+3))).val=
        parityCode (H+3) (⟨m,hmb⟩:Fin (2^(H+3))).val from he))
  have hs : A.image (parityCode (H+3)) ⊆ badWords H L := by
    intro w hw
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hw
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hn).2⟩
  have hc : A.card ≤ (badWords H L).card := by
    rw [←card_image_of_injOn hinj]
    exact card_le_card hs
  exact (show (A.card:ℝ) ≤ ((badWords H L).card:ℝ) by exact_mod_cast hc).trans
    (all_window_word_card H L)

theorem periodic_source_count (P : ℕ → Prop) [DecidablePred P] (Q B : ℕ) (hQ : 0 < Q)
    (hper : ∀ n,P n ↔ P (n%Q)) :
    ((range B).filter P).card ≤ ((range Q).filter P).card*(B/Q+1) := by
  let A := (range B).filter P
  let C := ((range Q).filter P) ×ˢ range (B/Q+1)
  let f : ℕ → ℕ × ℕ := fun n =>(n%Q,n/Q)
  have hi : Set.InjOn f ↑A := by
    intro n hn m hm he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    dsimp [f] at h1 h2
    have hnq := Nat.mod_add_div n Q
    have hmq := Nat.mod_add_div m Q
    rw [h1,h2] at hnq
    omega
  have hs : A.image f ⊆ C := by
    intro p hp
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hp
    obtain ⟨hnB,hnP⟩ := mem_filter.mp hn
    have hlt : n < B := mem_range.mp hnB
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt n hQ),(hper n).mp hnP⟩,
      mem_range.mpr (by
        change n/Q < B/Q+1
        have hd : n/Q ≤ B/Q := Nat.div_le_div_right (le_of_lt hlt)
        omega)⟩
  calc
    A.card=(A.image f).card := (card_image_of_injOn hi).symm
    _ ≤ C.card := card_le_card hs
    _ = _ := by simp only [C,card_product,card_range]

theorem all_alignment_source_bound (H L B : ℕ) :
    ((badSources H L B).card:ℝ) ≤
      2*((H:ℝ)+1)^2*((B:ℝ)+(2:ℝ)^(H+3))*(10000/10001:ℝ)^L := by
  classical
  let Q := (2:ℕ)^(H+3)
  let P := fun n =>codeBad H L (parityCode (H+3) n)
  have hper : ∀ n,P n ↔ P (n%Q) := by
    intro n
    dsimp only [P,Q]
    rw [parityCode_mod_pow]
  have hs : badSources H L B ⊆ (range B).filter P := by
    intro n hn
    exact mem_filter.mpr ⟨mem_range.mpr ((badSources_mem H L B n).mp hn).1,badSource_codeBad hn⟩
  have hc := (card_le_card hs).trans (periodic_source_count P Q B (by dsimp [Q]; positivity) hper)
  have hr : ((badSources H L B).card:ℝ) ≤ (((range Q).filter P).card:ℝ)*(B/Q+1:ℕ) := by
    exact_mod_cast hc
  have hblock : (((range Q).filter P).card:ℝ) ≤
      2*((H:ℝ)+1)^2*(Q:ℝ)*(10000/10001:ℝ)^L := by
    simpa only [Q,codedSources,Nat.cast_pow,Nat.cast_ofNat] using complete_coded_source_block H L
  have hquot : (Q:ℝ)*((B/Q+1:ℕ):ℝ) ≤ (B:ℝ)+(Q:ℝ) := by
    have hd := Nat.mul_div_le B Q
    have hh : Q*(B/Q+1) ≤ B+Q := by
      simpa only [Nat.mul_add,Nat.mul_one] using Nat.add_le_add_right hd Q
    exact_mod_cast hh
  have hscale : 0 ≤ 2*((H:ℝ)+1)^2*(10000/10001:ℝ)^L := by positivity
  calc
    _ ≤ _ := hr
    _ ≤ (2*((H:ℝ)+1)^2*(Q:ℝ)*(10000/10001:ℝ)^L)*((B/Q+1:ℕ):ℝ) :=
      mul_le_mul_of_nonneg_right hblock (by positivity)
    _ = (2*((H:ℝ)+1)^2*(10000/10001:ℝ)^L)*((Q:ℝ)*((B/Q+1:ℕ):ℝ)) := by ring
    _ ≤ (2*((H:ℝ)+1)^2*(10000/10001:ℝ)^L)*((B:ℝ)+(Q:ℝ)) :=
      mul_le_mul_of_nonneg_left hquot hscale
    _ = _ := by simp only [Q,Nat.cast_pow,Nat.cast_ofNat]; ring

theorem adaptive_bad_mass (H L B : ℕ) (mass : ℕ → ℝ) {D η : ℝ} (hB : 0 < B) (hD : 0 ≤ D)
    (hdom : ∀ E : Finset ℕ,E ⊆ range B → (∑ n ∈ E,mass n) ≤ D/(B:ℝ)*(E.card:ℝ)+η) :
    (∑ n ∈ badSources H L B,mass n) ≤
      2*D*((H:ℝ)+1)^2*(1+(2:ℝ)^(H+3)/(B:ℝ))*(10000/10001:ℝ)^L+η := by
  have hs : badSources H L B ⊆ range B := by
    intro n hn
    exact mem_range.mpr ((badSources_mem H L B n).mp hn).1
  have hc := all_alignment_source_bound H L B
  have hmul := mul_le_mul_of_nonneg_left hc (div_nonneg hD (Nat.cast_nonneg B))
  have hbound := (hdom _ hs).trans (add_le_add hmul (le_refl η))
  convert hbound using 1
  congr 1
  have hz : (B:ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  field_simp

theorem mark_le_odd (n : ℕ) : mark n ≤ n%2 := by
  rw [mark_formula]
  split_ifs with h
  · have hp : n%2=1 := by omega
    rw [hp]
  · exact Nat.zero_le _

theorem markedCount_le_oddCount (N n : ℕ) : markedCount N n ≤ shortcutOddCount N n := by
  induction N generalizing n with
  | zero => rfl
  | succ N ih =>
    rw [markedCount_succ,oddCount_succ]
    simpa only [add_comm] using add_le_add (mark_le_odd n) (ih (shortcutStep n))

def markRate (N n : ℕ) : ℝ := (markedCount N n:ℝ)/(shortcutOddCount N n:ℝ)

theorem markRate_bounds (N n : ℕ) : 0 ≤ markRate N n ∧ markRate N n ≤ 1 := by
  constructor
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · have hc := markedCount_le_oddCount N n
    by_cases hz : shortcutOddCount N n=0
    · have hm : markedCount N n=0 := by omega
      simp only [markRate,hz,hm,Nat.cast_zero,div_zero]
      norm_num
    · have hp : (0:ℝ) < shortcutOddCount N n := by exact_mod_cast Nat.pos_of_ne_zero hz
      apply (div_le_iff₀ hp).mpr
      simpa only [one_mul] using (show (markedCount N n:ℝ) ≤ shortcutOddCount N n by exact_mod_cast hc)

/-- The clock selectors may depend arbitrarily on the landing label.
Only a marginal upper bound on endpoint-set mass is used. -/
theorem adaptive_mark_mean (H L B : ℕ) (mass : ℕ → ℝ) (c N : ℕ → ℕ) {D η : ℝ}
    (hB : 0 < B) (hD : 0 ≤ D) (hnonneg : ∀ n,0 ≤ mass n) (hmass : (∑ n ∈ range B,mass n) ≤ 1)
    (hdom : ∀ E : Finset ℕ,E ⊆ range B → (∑ n ∈ E,mass n) ≤ D/(B:ℝ)*(E.card:ℝ)+η)
    (hclock : ∀ n ∈ range B,0 < mass n → c n+N n ≤ H ∧
      2*L ≤ shortcutOddCount (N n) (shortcutStep^[c n] n)) :
    (∑ n ∈ range B,mass n*markRate (N n) (shortcutStep^[c n] n)) ≤ 39/100+
      2*D*((H:ℝ)+1)^2*(1+(2:ℝ)^(H+3)/(B:ℝ))*(10000/10001:ℝ)^L+η := by
  classical
  have hpoint (n : ℕ) (hn : n ∈ range B) :
      mass n*markRate (N n) (shortcutStep^[c n] n) ≤ (39/100:ℝ)*mass n+
        (if n ∈ badSources H L B then mass n else 0) := by
    by_cases hz : mass n=0
    · simp only [hz,zero_mul,mul_zero,ite_self,add_zero,le_refl]
    · have hp : 0 < mass n := lt_of_le_of_ne (hnonneg n) (Ne.symm hz)
      obtain ⟨hcn,ho⟩ := hclock n hn hp
      by_cases hb : n ∈ badSources H L B
      · rw [ite_eq_left hb]
        have hr := mul_le_mul_of_nonneg_left (markRate_bounds (N n) (shortcutStep^[c n] n)).2 (hnonneg n)
        nlinarith
      · rw [ite_eq_right hb,add_zero]
        have hmk : 100*markedCount (N n) (shortcutStep^[c n] n) <
            39*shortcutOddCount (N n) (shortcutStep^[c n] n) := by
          by_contra! hh
          exact hb ((badSources_mem H L B n).mpr ⟨mem_range.mp hn,c n,N n,hcn,ho,hh⟩)
        have hop : (0:ℝ) < shortcutOddCount (N n) (shortcutStep^[c n] n) := by
          exact_mod_cast (show 0 < shortcutOddCount (N n) (shortcutStep^[c n] n) by omega)
        have hr : markRate (N n) (shortcutStep^[c n] n) ≤ 39/100 := by
          apply (div_le_iff₀ hop).mpr
          have hh : (100:ℝ)*(markedCount (N n) (shortcutStep^[c n] n):ℝ) <
              39*(shortcutOddCount (N n) (shortcutStep^[c n] n):ℝ) := by exact_mod_cast hmk
          linarith
        simpa only [mul_comm] using mul_le_mul_of_nonneg_left hr (hnonneg n)
  have hset : (range B).filter (fun n =>n ∈ badSources H L B)=badSources H L B := by
    ext n
    simp only [mem_filter]
    constructor
    · exact fun hn =>hn.2
    · exact fun hn =>⟨mem_range.mpr ((badSources_mem H L B n).mp hn).1,hn⟩
  have hsum : (∑ n ∈ range B,mass n*markRate (N n) (shortcutStep^[c n] n)) ≤
      39/100+(∑ n ∈ badSources H L B,mass n) := by
    calc
      _ ≤ ∑ n ∈ range B,((39/100:ℝ)*mass n+(if n ∈ badSources H L B then mass n else 0)) :=
        sum_le_sum hpoint
      _ = (39/100:ℝ)*(∑ n ∈ range B,mass n)+(∑ n ∈ badSources H L B,mass n) := by
        rw [sum_add_distrib,←mul_sum,←sum_filter,hset]
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hmass (by norm_num : (0:ℝ) ≤ 39/100)]
  exact hsum.trans (by linarith [adaptive_bad_mass H L B mass hB hD hdom])

theorem rate_le_cap_plus_bad (H L B n c N : ℕ) (hn : n < B) (hc : c+N ≤ H)
    (ho : 2*L ≤ shortcutOddCount N (shortcutStep^[c] n)) :
    markRate N (shortcutStep^[c] n) ≤ 39/100+(if n ∈ badSources H L B then 1 else 0) := by
  classical
  by_cases hb : n ∈ badSources H L B
  · rw [ite_eq_left hb]
    linarith [(markRate_bounds N (shortcutStep^[c] n)).2]
  · rw [ite_eq_right hb,add_zero]
    have hmk : 100*markedCount N (shortcutStep^[c] n) < 39*shortcutOddCount N (shortcutStep^[c] n) := by
      by_contra! hh
      exact hb ((badSources_mem H L B n).mpr ⟨hn,c,N,hc,ho,hh⟩)
    have hop : (0:ℝ) < shortcutOddCount N (shortcutStep^[c] n) := by
      exact_mod_cast (show 0 < shortcutOddCount N (shortcutStep^[c] n) by omega)
    apply (div_le_iff₀ hop).mpr
    have hh : (100:ℝ)*(markedCount N (shortcutStep^[c] n):ℝ) <
        39*(shortcutOddCount N (shortcutStep^[c] n):ℝ) := by exact_mod_cast hmk
    linarith

/-- Several original sources can have the SAME landing label and DIFFERENT
clock choices. Only their marginal landing-set masses enter the bound. -/
theorem joint_landing_mark_mean {ι : Type*} [Fintype ι] (H L B : ℕ)
    (mass : ι → ℝ) (label c N : ι → ℕ) {D η : ℝ}
    (hB : 0 < B) (hD : 0 ≤ D) (hnonneg : ∀ i,0 ≤ mass i) (hmass : (∑ i,mass i) ≤ 1)
    (hdom : ∀ E : Finset ℕ,E ⊆ range B →
      (∑ i,if label i ∈ E then mass i else 0) ≤ D/(B:ℝ)*(E.card:ℝ)+η)
    (hclock : ∀ i,0 < mass i → label i < B ∧ c i+N i ≤ H ∧
      2*L ≤ shortcutOddCount (N i) (shortcutStep^[c i] (label i))) :
    (∑ i,mass i*markRate (N i) (shortcutStep^[c i] (label i))) ≤ 39/100+
      2*D*((H:ℝ)+1)^2*(1+(2:ℝ)^(H+3)/(B:ℝ))*(10000/10001:ℝ)^L+η := by
  classical
  have hpoint (i : ι) : mass i*markRate (N i) (shortcutStep^[c i] (label i)) ≤
      (39/100:ℝ)*mass i+(if label i ∈ badSources H L B then mass i else 0) := by
    by_cases hz : mass i=0
    · simp only [hz,zero_mul,mul_zero,ite_self,add_zero,le_refl]
    · have hp : 0 < mass i := lt_of_le_of_ne (hnonneg i) (Ne.symm hz)
      obtain ⟨hl,hc,ho⟩ := hclock i hp
      have hr := mul_le_mul_of_nonneg_left (rate_le_cap_plus_bad H L B (label i) (c i) (N i) hl hc ho)
        (hnonneg i)
      convert hr using 1
      split_ifs <;> ring
  have hsum : (∑ i,mass i*markRate (N i) (shortcutStep^[c i] (label i))) ≤ 39/100+
      ∑ i,if label i ∈ badSources H L B then mass i else 0 := by
    calc
      _ ≤ ∑ i,((39/100:ℝ)*mass i+(if label i ∈ badSources H L B then mass i else 0)) :=
        sum_le_sum (fun i _ =>hpoint i)
      _ = (39/100:ℝ)*(∑ i,mass i)+(∑ i,if label i ∈ badSources H L B then mass i else 0) := by
        rw [sum_add_distrib,←mul_sum]
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hmass (by norm_num : (0:ℝ) ≤ 39/100)]
  have hs : badSources H L B ⊆ range B := by
    intro n hn
    exact mem_range.mpr ((badSources_mem H L B n).mp hn).1
  have hbad := hdom (badSources H L B) hs
  have hcount := mul_le_mul_of_nonneg_left (all_alignment_source_bound H L B)
    (div_nonneg hD (Nat.cast_nonneg B))
  have hscale : D/(B:ℝ)*(2*((H:ℝ)+1)^2*((B:ℝ)+(2:ℝ)^(H+3))*(10000/10001:ℝ)^L)=
      2*D*((H:ℝ)+1)^2*(1+(2:ℝ)^(H+3)/(B:ℝ))*(10000/10001:ℝ)^L := by
    have hz : (B:ℝ) ≠ 0 := by exact_mod_cast hB.ne'
    field_simp
  rw [hscale] at hcount
  linarith

def resolvedEnvelope (K : ℕ) (D : ℝ) (L : ℕ) : ℝ :=
  4*D*(((K:ℝ)+1)*((L:ℝ)+1))^2*(10000/10001:ℝ)^L

theorem resolvedEnvelope_tendsto (K : ℕ) (D : ℝ) :
    Tendsto (resolvedEnvelope K D) atTop (𝓝 0) := by
  have h2 := tendsto_pow_const_mul_const_pow_of_lt_one 2
    (by norm_num : (0:ℝ) ≤ 10000/10001) (by norm_num : (10000/10001:ℝ) < 1)
  have h1 : Tendsto (fun L : ℕ =>(L:ℝ)*(10000/10001:ℝ)^L) atTop (𝓝 0) := by
    simpa only [pow_one] using tendsto_pow_const_mul_const_pow_of_lt_one 1
      (by norm_num : (0:ℝ) ≤ 10000/10001) (by norm_num : (10000/10001:ℝ) < 1)
  have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 10000/10001) (by norm_num : (10000/10001:ℝ) < 1)
  have hdouble : Tendsto (fun L : ℕ =>(2:ℝ)*((L:ℝ)*(10000/10001:ℝ)^L)) atTop (𝓝 (2*0)) :=
    tendsto_const_nhds.mul h1
  have ht := (h2.add hdouble).add h0
  have hlim : Tendsto (fun L : ℕ =>(4*D*((K:ℝ)+1)^2)*
      ((L:ℝ)^2*(10000/10001:ℝ)^L+2*((L:ℝ)*(10000/10001:ℝ)^L)+(10000/10001:ℝ)^L))
      atTop (𝓝 ((4*D*((K:ℝ)+1)^2)*((0+2*0)+0))) := tendsto_const_nhds.mul ht
  convert (hlim : Tendsto (fun L : ℕ =>(4*D*((K:ℝ)+1)^2)*
      ((L:ℝ)^2*(10000/10001:ℝ)^L+2*((L:ℝ)*(10000/10001:ℝ)^L)+(10000/10001:ℝ)^L))
      atTop (𝓝 ((4*D*((K:ℝ)+1)^2)*((0+2*0)+0)))) using 1
  · funext L
    unfold resolvedEnvelope
    ring
  · ring

theorem error_le_resolvedEnvelope (H L B K : ℕ) {D : ℝ} (hD : 0 ≤ D)
    (hB : 0 < B) (hH : H ≤ K*(L+1)) (hsize : (2:ℕ)^(H+3) ≤ B) :
    2*D*((H:ℝ)+1)^2*(1+(2:ℝ)^(H+3)/(B:ℝ))*(10000/10001:ℝ)^L ≤
      resolvedEnvelope K D L := by
  have hBr : (0:ℝ) < B := by exact_mod_cast hB
  have hsizeR : (2:ℝ)^(H+3) ≤ B := by exact_mod_cast hsize
  have hhR : (H:ℝ) ≤ (K:ℝ)*((L:ℝ)+1) := by exact_mod_cast hH
  have hpoly : ((H:ℝ)+1)^2 ≤ (((K:ℝ)+1)*((L:ℝ)+1))^2 := by
    apply pow_le_pow_left₀ (by positivity)
    nlinarith [show (0:ℝ) ≤ L from Nat.cast_nonneg L]
  have hfactor : 1+(2:ℝ)^(H+3)/(B:ℝ) ≤ 2 := by
    have hh := (div_le_one hBr).mpr hsizeR
    linarith
  have hpoly' := mul_le_mul_of_nonneg_left hpoly (show 0 ≤ 2*D by positivity)
  have hmul := mul_le_mul hpoly' hfactor (show 0 ≤ 1+(2:ℝ)^(H+3)/(B:ℝ) by positivity)
    (show 0 ≤ 2*D*(((K:ℝ)+1)*((L:ℝ)+1))^2 by positivity)
  have hfinal := mul_le_mul_of_nonneg_right hmul (show 0 ≤ (10000/10001:ℝ)^L by positivity)
  calc
    _ ≤ (2*D*(((K:ℝ)+1)*((L:ℝ)+1))^2*2)*(10000/10001:ℝ)^L := hfinal
    _ = _ := by unfold resolvedEnvelope; ring

theorem uniform_resolved_cutoff (K : ℕ) {D ε : ℝ} (hD : 0 ≤ D) (hε : 0 < ε) :
    ∃ L0 : ℕ,∀ L : ℕ,L0 ≤ L → ∀ H B : ℕ,H ≤ K*(L+1) → (2:ℕ)^(H+3) ≤ B →
      2*D*((H:ℝ)+1)^2*(1+(2:ℝ)^(H+3)/(B:ℝ))*(10000/10001:ℝ)^L < ε := by
  have he := (resolvedEnvelope_tendsto K D).eventually (Iio_mem_nhds hε)
  obtain ⟨L0,hL0⟩ := eventually_atTop.mp he
  refine ⟨L0,?_⟩
  intro L hL H B hH hsize
  have hB : 0 < B := lt_of_lt_of_le (by positivity : 0 < (2:ℕ)^(H+3)) hsize
  exact (error_le_resolvedEnvelope H L B K hD hB hH hsize).trans_lt (hL0 L hL)

end CollatzConjecture.MarkedDeviation
