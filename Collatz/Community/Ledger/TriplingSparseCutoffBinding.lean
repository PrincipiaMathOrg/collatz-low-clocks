import Collatz.Community.Ledger.TriplingSparseForwardCutoff
import Collatz.Community.Ledger.TriplingSparseBackDistinct

namespace CollatzConjecture.TriplingSparseCutoffBinding
open TriplingSparseInverseWords

def Integral (x : ℚ) : Prop := ∃ a : ℤ, (a : ℚ) = x

/-- Rational numbers integral at 3, expressed by a denominator coprime to 3. -/
def AtThree (x : ℚ) : Prop := ∃ b : ℤ, IsCoprime b 3 ∧ Integral ((b : ℚ)*x)

theorem atThree_of_den {x : ℚ} (h : ¬3 ∣ x.den) : AtThree x := by
  have cop : Nat.Coprime 3 x.den := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).2 h
  refine ⟨x.den,by exact_mod_cast cop.symm.isCoprime,x.num,?_⟩
  have eq := (div_eq_iff (show (x.den:ℚ) ≠ 0 by exact_mod_cast x.den_ne_zero)).mp x.num_div_den
  simpa [mul_comm] using eq

private theorem bezout {b d : ℤ} {x : ℚ} (h : IsCoprime b d)
    (hb : Integral ((b : ℚ)*x)) (hd : Integral ((d : ℚ)*x)) : Integral x := by
  obtain ⟨u,v,eq⟩ := h
  obtain ⟨m,hm⟩ := hb
  obtain ⟨n,hn⟩ := hd
  refine ⟨u*m+v*n,?_⟩
  have e : (u:ℚ)*b+v*d=1 := by exact_mod_cast eq
  push_cast
  rw [hm,hn]
  linear_combination x*e

private theorem scale3 {x : ℚ} (h : AtThree x) (m : ℤ) : AtThree ((m:ℚ)*x) := by
  obtain ⟨b,hb,a,ha⟩ := h
  exact ⟨b,hb,m*a,by push_cast; rw [ha]; ring⟩

private theorem clear3 {x : ℚ} (h : AtThree x) (p : Integral (3*x)) : Integral x := by
  obtain ⟨b,hb,hx⟩ := h
  exact bezout hb hx (by simpa using p)

def word (b : ℕ → Bool) : ℕ → List Bool
  | 0 => []
  | n+1 => b n :: word b n

@[simp] theorem word_length (b : ℕ → Bool) (n : ℕ) : (word b n).length = n := by
  induction n with | zero => rfl | succ n ih => simp [word,ih]

def top (l e : ℕ) : ℚ := -1+(3:ℚ)^l/2^e

theorem ternary_clearance (b : ℕ → Bool) (l e n : ℕ)
    (legal : ∀ i ≤ n, AtThree (inverse (word b i) (top l e))) :
    Integral (2^(e-n)*inverse (word b n) (top l e)) := by
  induction n with
  | zero =>
    refine ⟨-(2:ℤ)^e+3^l,?_⟩
    simp only [Nat.sub_zero,word,inverse,top,Int.cast_add,Int.cast_neg,Int.cast_pow,Int.cast_ofNat]; field_simp
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih (fun i hi => legal i (by omega))
    let g : ℕ := e-(n+1)
    let k : ℤ := if n < e then 1 else 2
    have mul : (k:ℚ)*2^(e-n)=2*2^g := by
      by_cases h : n < e
      · rw [show e-n=g+1 by dsimp [g]; omega,pow_succ]; simp [k,h,mul_comm]
      · simp [k,h,show e-n=0 by omega,show g=0 by dsimp [g]; omega]
    have twice : (k*a:ℤ) = (2:ℚ)*2^g*inverse (word b n) (top l e) := by
      push_cast; rw [ha,←mul]; ring
    change Integral (2^g * inverse (b n :: word b n) (top l e))
    cases bit : b n with
    | false =>
      exact ⟨k*a,by rw [twice]; simp only [inverse]; ring⟩
    | true =>
      apply clear3
      · have h := scale3 (legal (n+1) (by omega)) ((2:ℤ)^g)
        simpa [word,bit] using h
      · refine ⟨k*a-(2:ℤ)^g,?_⟩
        rw [Int.cast_sub,twice,Int.cast_pow]; simp only [inverse]; push_cast; ring

theorem signed_numerator (w : List Bool) : Integral (3^(odds w)*inverse w (-1)) := by
  induction w with
  | nil => exact ⟨-1,by norm_num [odds,inverse]⟩
  | cons b w ih =>
    obtain ⟨a,ha⟩ := ih
    cases b with
    | false => exact ⟨2*a,by simp [odds,inverse,ha]; ring⟩
    | true => exact ⟨2*a-(3:ℤ)^(odds w),by simp [odds,inverse,pow_succ,ha]; ring⟩

theorem gap (b : ℕ → Bool) (l e n : ℕ) (hn : n ≤ e) (hk : odds (word b n) ≤ l) :
    (2:ℚ)^(e-n)*(inverse (word b n) (top l e)-inverse (word b n) (-1)) =
      3^(l-odds (word b n)) := by
  let k := odds (word b n)
  have eq := displacement (word b n) (top l e) (-1)
  have topgap : top l e - (-1)=(3:ℚ)^l/2^e := by unfold top; ring
  rw [word_length,topgap] at eq
  let d := inverse (word b n) (top l e)-inverse (word b n) (-1)
  change 3^k*d=2^n*((3:ℚ)^l/2^e) at eq
  change 2^(e-n)*d=3^(l-k)
  have e2 : (2:ℚ)^e=2^n*2^(e-n) := by rw [←pow_add]; congr 1; omega
  have e3 : (3:ℚ)^l=3^k*3^(l-k) := by rw [←pow_add]; congr 1; dsimp [k]; omega
  rw [e2,e3] at eq
  field_simp at eq
  simpa only [mul_comm d] using eq

theorem signed_integral (b : ℕ → Bool) (l e n : ℕ) (hn : n ≤ e)
    (hk : odds (word b n) ≤ l)
    (legal : ∀ i ≤ n, AtThree (inverse (word b i) (top l e))) :
    Integral (inverse (word b n) (-1)) := by
  obtain ⟨a,ha⟩ := ternary_clearance b l e n legal
  have dd := gap b l e n hn hk
  have cop : IsCoprime ((2:ℤ)^(e-n)) (3^(odds (word b n))) :=
    (show IsCoprime (2:ℤ) 3 from ⟨-1,1,by decide⟩).pow
  apply bezout cop
  · refine ⟨a-(3:ℤ)^(l-odds (word b n)),?_⟩
    push_cast; rw [ha]; linarith
  · simpa using signed_numerator (word b n)

end CollatzConjecture.TriplingSparseCutoffBinding

namespace CollatzConjecture.TriplingSparseCutoffBinding
open TriplingSparseInverseWords TriplingSparseForwardCutoff TriplingSparseBackDistinct

private def inds (b : ℕ → Bool) : ℕ → List ℕ
  | 0 => []
  | n+1 => if b n then n :: inds b n else inds b n

private theorem index_mem (b : ℕ → Bool) (n i : ℕ) (h : i ∈ inds b n) : i < n ∧ b i=true := by
  induction n with
  | zero => simp [inds] at h
  | succ n ih =>
    cases bit : b n <;> simp [inds,bit] at h
    · exact ⟨by have := (ih h).1; omega,(ih h).2⟩
    · rcases h with rfl | h
      · exact ⟨by omega,bit⟩
      · exact ⟨by have := (ih h).1; omega,(ih h).2⟩

private theorem nodup_inds (b : ℕ → Bool) (n : ℕ) : (inds b n).Nodup := by
  induction n with
  | zero => simp [inds]
  | succ n ih =>
    have h : n ∉ inds b n := fun h => (Nat.lt_irrefl n) (index_mem b n n h).1
    cases bit : b n <;> simp [inds,bit,ih,h]

private theorem ins_indices (b : ℕ → Bool) (n : ℕ) :
    ins (word b n) (-1) = (inds b n).map (fun i => -inverse (word b i) (-1)) := by
  induction n with
  | zero => rfl
  | succ n ih => cases bit : b n <;> simp [word,inds,bit,ins,ih]

theorem path_inputs (b : ℕ → Bool) (first : b 0=false) (n : ℕ)
    (int : ∀ i ≤ n, Integral (inverse (word b i) (-1))) :
    ∃ L : List ℕ, ins (word b n) (-1)=L.map (fun a : ℕ => (a:ℚ)) ∧ L.Nodup ∧
      ∀ a ∈ L, 4 ≤ a ∧ a%3=1 := by
  let x (i : ℕ) := inverse (word b i) (-1)
  let v (i : ℕ) : ℤ := ⌊x i⌋
  have vcast (i : ℕ) (hi : i ≤ n) : (v i : ℚ) = x i := by
    obtain ⟨a,ha⟩ := int i hi
    change (⌊x i⌋ : ℚ) = x i
    change (a:ℚ)=x i at ha
    rw [←ha]; simp
  have v0 : v 0 = -1 := by norm_num [v,x,word,inverse]
  have v1 : v 1 = -2 := by norm_num [v,x,word,first,inverse]
  have bound (i : ℕ) (hi : i ≤ n) : v i ≤ -1 := by
    have h := (signed_bounds (word b i)).2
    change x i ≤ -1 at h
    rw [←vcast i hi] at h
    exact_mod_cast h
  have formula (i : ℕ) (hi : i < n) :
      if b i then 3*v (i+1)=2*v i-1 else v (i+1)=2*v i := by
    have hv := vcast (i+1) (by omega)
    have hu := vcast i (by omega)
    cases bit : b i
    · simp
      have h : (v (i+1):ℚ)=2*(v i:ℚ) := by rw [hv,hu]; simp [x,word,bit,inverse]
      exact_mod_cast h
    · simp
      have h : (v (i+1):ℚ)=(2*(v i:ℚ)-1)/3 := by
        rw [hv,hu]; simp [x,word,bit,inverse]
      have hh : 3*(v (i+1):ℚ)=2*(v i:ℚ)-1 := by linarith
      exact_mod_cast hh
  have back (i : ℕ) (hi : i < n) : T (v (i+1))=v i := by
    have h := formula i hi
    cases bit : b i <;> simp [bit] at h
    · rw [h,T_double]
    · exact T_inv_odd _ _ h
  have dist := back_distinct T v n back (by rw [v0,T_neg_one]) (by rw [v0,v1]; decide)
  let mag (i : ℕ) := (-v i).toNat
  have im (i : ℕ) (hi : i ∈ inds b n) : 1 ≤ i ∧ i < n ∧ b i=true := by
    have h := index_mem b n i hi
    refine ⟨?_,h⟩
    by_contra! h0
    have : i=0 := by omega
    simpa [this,first] using h.2
  have magZ (i : ℕ) (hi : i ≤ n) : (mag i : ℤ) = -v i := by
    apply Int.toNat_of_nonneg
    have := bound i hi; omega
  refine ⟨(inds b n).map mag,?_,?_,?_⟩
  · rw [ins_indices,List.map_map]
    apply List.map_congr_left
    intro i hi
    have h := (im i hi).2.1.le
    have eq : ((mag i:ℤ):ℚ) = -(v i:ℚ) := by exact_mod_cast magZ i h
    simpa [Function.comp_def,vcast i h,x] using eq.symm
  · apply (nodup_inds b n).map_on
    intro i hi j hj eq
    obtain ⟨pi,li,_⟩ := im i hi
    obtain ⟨pj,lj,_⟩ := im j hj
    have e : v i=v j := by
      have q := congrArg (fun a : ℕ => (a:ℤ)) eq
      rw [magZ i li.le,magZ j lj.le] at q; omega
    rcases lt_trichotomy i j with ij|ij|ji
    · exact False.elim (dist.2 i j pi ij lj.le e)
    · exact ij
    · exact False.elim (dist.2 j i pj ji li.le e.symm)
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    obtain ⟨pi,li,bit⟩ := im i hi
    have away := dist.1 i pi li.le
    rw [v0] at away
    have le := bound i li.le
    have f := formula i li
    simp [bit] at f
    have good := input_good (-v i) (by omega) (v (i+1)) (by simpa using f)
    have eq := magZ i li.le
    omega

end CollatzConjecture.TriplingSparseCutoffBinding

namespace CollatzConjecture.TriplingSparseCutoffBinding
open TriplingSparseInverseWords TriplingSparseForwardCutoff

private theorem odds_step (b : ℕ → Bool) (n : ℕ) :
    odds (word b n) ≤ odds (word b (n+1)) ∧ odds (word b (n+1)) ≤ odds (word b n)+1 := by
  cases h : b n <;> simp [word,h,odds]

private theorem odds_mono (b : ℕ → Bool) : Monotone (fun i => odds (word b i)) :=
  monotone_nat_of_le_succ (fun i => (odds_step b i).1)

private theorem delta_eq (j l : ℕ) (hj : j ≤ 1) :
    (2:ℚ)^j*(3/2)^l/2^127=3^l/2^(l+127-j) := by
  have equ : (2:ℚ)^l*2^127=2^(l+127-j)*2^j := by
    rw [←pow_add,←pow_add]; congr 1; omega
  rw [div_pow]; field_simp; linear_combination -equ

private theorem early (b : ℕ → Bool) (first : b 0=false) (j l i : ℕ)
    (hj : j ≤ 1) (hl : 220 ≤ l+j) (hi : i ≤ l+127-j) (hk : odds (word b i) ≤ l)
    (legal : ∀ a ≤ i, AtThree (inverse (word b a) (top l (l+127-j)))) :
    odds (word b i) < l ∧ Integral (inverse (word b i) (-1)) ∧
      0 < inverse (word b i) (top l (l+127-j)) := by
  let e := l+127-j
  have ints (a : ℕ) (ha : a ≤ i) : Integral (inverse (word b a) (-1)) :=
    signed_integral b l e a (le_trans ha hi) (le_trans (odds_mono b ha) hk)
      (fun r hr => legal r (le_trans hr ha))
  obtain ⟨L,eq,nd,good⟩ := path_inputs b first i ints
  have kl := length_sum (word b i)
  rw [word_length] at kl
  have ke : odds (word b i) ≤ e := by dsimp [e]; omega
  have cut := cutoff_rat j l hj hl
  rw [delta_eq j l hj] at cut
  have kq : (odds (word b i):ℚ) ≤ e := by exact_mod_cast ke
  have posD : 0 < (3:ℚ)^l/2^e := by positivity
  have yx : (-1:ℚ) < top l e := by unfold top; linarith
  have big : 3*(odds (word b i):ℚ)+1 < ((top l e-(-1))/(-(-1)))^6 := by
    have rr : (top l e-(-1))/(-(-1))=(3:ℚ)^l/2^e := by unfold top; ring
    rw [rr]; change 3*(e:ℚ)+1 < ((3:ℚ)^l/2^e)^6 at cut; linarith
  have pos := (end_positive _ _ _ (by norm_num) yx L eq nd good big).2
  refine ⟨?_,ints i (le_refl _),pos⟩
  by_contra! contra
  have eqk : odds (word b i)=l := by omega
  have g := gap b l e i hi hk
  rw [eqk,Nat.sub_self,pow_zero] at g
  have se := (signed_bounds (word b i)).2
  have one : (1:ℚ) ≤ 2^(e-i) := one_le_pow₀ (by norm_num)
  have diff : (1:ℚ) < inverse (word b i) (top l e)-inverse (word b i) (-1) := by linarith
  have h := mul_lt_mul_of_pos_left diff (lt_of_lt_of_le zero_lt_one one)
  linarith

theorem cutoff_physical (b : ℕ → Bool) (first : b 0=false) (j l n : ℕ)
    (hj : j ≤ 1) (hl : 220 ≤ l+j)
    (legal : ∀ a ≤ n, AtThree (inverse (word b a) (top l (l+127-j)))) :
    (∀ i ≤ n, i ≤ l+127-j → Integral (inverse (word b i) (-1))) ∧
    (∀ i ≤ n, 0 < inverse (word b i) (top l (l+127-j))) ∧
    (∀ i ≤ n, l+127-j ≤ i → Integral (inverse (word b i) (top l (l+127-j)))) := by
  let e := l+127-j
  have pre (i : ℕ) (hi : i ≤ n) (he : i ≤ e) :
      odds (word b i) < l ∧ Integral (inverse (word b i) (-1)) ∧
      0 < inverse (word b i) (top l e) := by
    induction i with
    | zero => exact early b first j l 0 hj hl he (by simp [word,odds]) (fun a ha => legal a (le_trans ha hi))
    | succ i ih =>
      have prev := (ih (by omega) (by omega)).1
      have step := (odds_step b i).2
      exact early b first j l (i+1) hj hl he (by omega) (fun a ha => legal a (le_trans ha hi))
  have clearY (i : ℕ) (hi : i ≤ n) (he : e ≤ i) : Integral (inverse (word b i) (top l e)) := by
    have h := ternary_clearance b l e i (fun r hr => legal r (le_trans hr hi))
    simpa [Nat.sub_eq_zero_of_le he] using h
  refine ⟨fun i hi he => (pre i hi he).2.1,?_,clearY⟩
  intro i hi
  induction i with
  | zero => exact (pre 0 hi (Nat.zero_le _)).2.2
  | succ i ih =>
    by_cases small : i+1 ≤ e
    · exact (pre (i+1) hi small).2.2
    · have hp := ih (by omega)
      obtain ⟨z,hz⟩ := clearY i (by omega) (by omega)
      change 0 < inverse (word b i) (top l e) at hp
      rw [←hz] at hp
      have pz : 0 < z := by exact_mod_cast hp
      have le : (1:ℚ) ≤ z := by exact_mod_cast (show (1:ℤ) ≤ z by omega)
      change 0 < inverse (b i :: word b i) (top l e)
      cases bit : b i <;> simp only [inverse,←hz] <;> linarith

theorem excludes_affordable (b : ℕ → Bool) (first : b 0=false) (j l n : ℕ)
    (hj : j ≤ 1) (hl : 220 ≤ l+j)
    (legal : ∀ a ≤ n, AtThree (inverse (word b a) (top l (l+127-j)))) :
    9 < (27/4:ℚ)*2^j*(3/2)^l*2^n/3^(odds (word b n)) := by
  let w := word b n
  let e := l+127-j
  let y := inverse w (top l e)
  let x := inverse w (-1)
  have py : 0 < y := (cutoff_physical b first j l n hj hl legal).2.1 n (le_refl _)
  have mx : x ≤ -1 := (signed_bounds w).2
  have dd := displacement w (top l e) (-1)
  change 3^(odds w)*(y-x)=2^w.length*(top l e-(-1)) at dd
  have de : top l e-(-1)=(2:ℚ)^j*(3/2)^l/2^127 := by rw [delta_eq j l hj]; unfold top; ring
  have len : w.length=n := word_length b n
  rw [de,len] at dd
  have d3 : (0:ℚ) < 3^(odds w) := by positivity
  change 9 < (27/4:ℚ)*2^j*(3/2)^l*2^n/3^(odds w)
  rw [lt_div_iff₀ d3]
  have major : 3^(odds w) < 3^(odds w)*(y-x) := by
    have h : (1:ℚ) < y-x := by linarith
    simpa using mul_lt_mul_of_pos_left h d3
  rw [dd] at major
  nlinarith

/-- Physical ternary legality is tested on each reduced rational denominator. -/
theorem actual_point (b : ℕ → Bool) (first : b 0=false) (j l n : ℕ)
    (hj : j ≤ 1) (hl : 220 ≤ l+j)
    (legal : ∀ a ≤ n, ¬3 ∣ (inverse (word b a) (top l (l+127-j))).den) :
    (∀ i ≤ n, i ≤ l+127-j → Integral (inverse (word b i) (-1))) ∧
    (∀ i ≤ n, 0 < inverse (word b i) (top l (l+127-j))) ∧
    (∀ i ≤ n, l+127-j ≤ i → Integral (inverse (word b i) (top l (l+127-j)))) ∧
    9 < (27/4:ℚ)*2^j*(3/2)^l*2^n/3^(odds (word b n)) := by
  have ok := fun i hi => atThree_of_den (legal i hi)
  obtain ⟨signed,positive,integral⟩ := cutoff_physical b first j l n hj hl ok
  exact ⟨signed,positive,integral,excludes_affordable b first j l n hj hl ok⟩

end CollatzConjecture.TriplingSparseCutoffBinding
