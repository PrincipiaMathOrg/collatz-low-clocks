import Collatz.Community.Ledger.HV18Survival
import Collatz.Community.Ledger.HV18Cylinders
import Collatz.Community.Ledger.HV18RunCarry

/-!
# A positive HV18 exclusion for nonidentical blocks with a long common tail

The two equal-grade halves need not be the same word. Their carry difference
contains the entire ternary grade of their common suffix. A perturbed
centered identity therefore forces a large terminal integer. This excludes
the indicated words as actual deep backward witnesses, uniformly in run
count. It does not prove all joint shells empty.

More precisely, the histories are R ++ (P ++ S) ++ (Q ++ S), where P,Q
have equal binary and ternary costs and
  5 * ternaryCost R + 10 * ternaryCost P <= 2 * ternaryCost S.
Every positive legal path has 2^binaryCost <= (w+1)^15. None meets the
native backward-depth condition at shell K>=24. This is a positive family
exclusion, not the uniform cubic SurvivalBound required for all words.

The path, grade, affine-upper and path-balance APIs are imported unchanged
and credited to their original authors. The exact repeated-block consumer
HV18RepeatedWitness belongs to its separate author and is not reproduced.
-/

namespace CollatzConjecture.HV18NearRepeat

open RestrictedMinima RestrictedMinima.Letter RestrictedMinimaRunBounds

def nearWord (P Q S : List Letter) : List Letter := (P++S)++(Q++S)

private theorem word_pow_lt {W : List Letter} (hW : W ≠ []) :
    2^binaryCost W < 3^ternaryCost W := by
  cases W with
  | nil => exact (hW rfl).elim
  | cons l W =>
    have hle := HV18RunCarry.word_binary_le_ternary_power W
    have hp : 0 < (3:ℕ)^ternaryCost W := by positivity
    cases l <;> simp only [binaryCost,ternaryCost,bcost,tcost,pow_add]
    · norm_num
      nlinarith
    · norm_num
      nlinarith

/-- Two equal-grade affine blocks, with a ternarily divisible carry change,
must pay that precision from the terminal height. The blocks may differ. -/
theorem perturbed_pair_endpoint {D t s w y u : ℕ} (N₁ N₂ : ℤ)
    (hu : 0<u) (hs : s ≤ t)
    (hpq : (2:ℤ)^D < 3^t)
    (h₁ : (2:ℤ)^D*y=3^t*w+N₁)
    (h₂ : (2:ℤ)^D*u=3^t*y+N₂)
    (hN₀ : 0 ≤ N₂) (hN : (2:ℤ)^D+N₂ ≤ 3^t)
    (hchange : (3:ℤ)^s ∣ N₂-N₁) : (3:ℕ)^s ≤ u := by
  let p : ℤ := 3^t
  let q : ℤ := 2^D
  let d : ℤ := p-q
  let L : ℤ := d*u+N₂
  have hp : 0<p := by dsimp [p]; positivity
  have hq : 0<q := by dsimp [q]; positivity
  have hd : 0<d := by exact sub_pos.mpr hpq
  have huZ : (0:ℤ)<u := by exact_mod_cast hu
  have hL : 0<L := by dsimp [L]; positivity
  have hcenter : q^2*L = p^2*(d*w+N₁)+p*q*(N₂-N₁) := by
    dsimp [L,d,p,q]
    linear_combination (2:ℤ)^D*(3^t-2^D)*h₂ + 3^t*(3^t-2^D)*h₁
  have hfirst : (3:ℤ)^(t+s) ∣ p^2 := by
    dsimp [p]
    rw [← pow_mul]
    exact pow_dvd_pow 3 (by omega)
  have hsecond : (3:ℤ)^(t+s) ∣ p*q*(N₂-N₁) := by
    obtain ⟨z,hz⟩ := hchange
    refine ⟨q*z,?_⟩
    rw [hz,pow_add]
    dsimp [p]
    ring
  have hdiv : (3:ℤ)^(t+s) ∣ q^2*L := by
    rw [hcenter]
    exact dvd_add (dvd_mul_of_dvd_left hfirst _) hsecond
  have hcop : IsCoprime ((3:ℤ)^(t+s)) (q^2) := by
    dsimp [q]
    rw [← pow_mul]
    exact (show IsCoprime (3:ℤ) 2 from ⟨1,-1,by norm_num⟩).pow_left.pow_right
  have hsize : (3:ℤ)^(t+s) ≤ L :=
    Int.le_of_dvd hL (hcop.dvd_of_dvd_mul_left hdiv)
  have hN' : N₂ ≤ d := by dsimp [d,p,q]; linarith
  have hsmall : L < p*((u:ℤ)+1) := by
    calc
      _ ≤ d*((u:ℤ)+1) := by dsimp [L]; nlinarith only [hN']
      _ < _ := mul_lt_mul_of_pos_right (by dsimp [d]; linarith) (by positivity)
  have hprod : (3:ℤ)^t*3^s < (3:ℤ)^t*((u:ℤ)+1) := by
    rw [← pow_add]
    exact hsize.trans_lt hsmall
  have hlast : (3:ℤ)^s < (u:ℤ)+1 := (mul_lt_mul_iff_of_pos_left hp).mp hprod
  have hle : (3:ℤ)^s ≤ u := by omega
  exact_mod_cast hle

/-- The common suffix, rather than identical halves, supplies the ternary
divisibility. Both prefixes may have arbitrary internal run structure. -/
theorem common_suffix_endpoint {P Q S : List Letter} {w u : ℕ}
    (hb : binaryCost P=binaryCost Q) (ht : ternaryCost P=ternaryCost Q)
    (hw : 0<w) (h : Path (nearWord P Q S) w u) :
    3^ternaryCost S ≤ u := by
  have hu : 0<u := hw.trans_le (path_le h)
  by_cases hX : P++S=[]
  · have hS : S=[] := (List.append_eq_nil_iff.mp hX).2
    simp only [hS,ternaryCost,pow_zero]
    omega
  obtain ⟨y,h₁,h₂⟩ := path_append_split h
  obtain ⟨a,hP,hS₁⟩ := path_append_split h₁
  obtain ⟨b,hQ,hS₂⟩ := path_append_split h₂
  let D := binaryCost (P++S)
  let t := ternaryCost (P++S)
  let p : ℤ := 3^t
  let q : ℤ := 2^D
  let N₁ : ℤ := q*y-p*w
  let N₂ : ℤ := q*u-p*y
  have hD : binaryCost (Q++S)=D := by
    dsimp [D]
    rw [HV18Survival.binaryCost_append,HV18Survival.binaryCost_append,hb]
  have ht' : ternaryCost (Q++S)=t := by
    dsimp [t]
    rw [ternaryCost_append,ternaryCost_append,ht]
  have hlow : 0 ≤ N₂ := by
    have hh := path_pow_le h₂
    rw [hD,ht'] at hh
    have hz : (3:ℤ)^t*y ≤ (2:ℤ)^D*u := by exact_mod_cast hh
    dsimp [N₂,p,q]
    linarith
  have hupper : q+N₂ ≤ p := by
    have hh := HV18Survival.path_succ_pow_le h₂
    rw [hD,ht'] at hh
    have hz : (2:ℤ)^D*((u:ℤ)+1) ≤ (3:ℤ)^t*((y:ℤ)+1) := by exact_mod_cast hh
    dsimp [N₂,p,q]
    nlinarith only [hz]
  have hchange : (3:ℤ)^ternaryCost S ∣ N₂-N₁ := by
    have hbal := HV18Rectangle.path_balance hS₂ hS₁
    have hbalZ : (2:ℤ)^binaryCost S*u+3^ternaryCost S*a =
        (2:ℤ)^binaryCost S*y+3^ternaryCost S*b := by exact_mod_cast hbal
    refine ⟨(2:ℤ)^binaryCost P*((b:ℤ)-a)-3^ternaryCost P*((y:ℤ)-w),?_⟩
    dsimp [N₂,N₁,p,q,D,t]
    rw [HV18Survival.binaryCost_append,ternaryCost_append]
    simp only [pow_add]
    linear_combination (2:ℤ)^binaryCost P*hbalZ
  apply perturbed_pair_endpoint (D:=D) (t:=t) (s:=ternaryCost S)
    (w:=w) (y:=y) (u:=u) N₁ N₂ hu
  · dsimp [t]
    rw [ternaryCost_append]
    omega
  · exact_mod_cast word_pow_lt hX
  · dsimp [N₁,p,q]
    ring
  · dsimp [N₂,p,q]
    ring
  · exact hlow
  · exact hupper
  · exact hchange

private theorem fifteenth_of_pow_budget {D t w : ℕ}
    (h : 2^D ≤ 3^t*(w+1)) (hbudget : 12*t ≤ 7*D) :
    2^D ≤ (w+1)^15 := by
  have hthree : (3:ℕ)^(15*t) ≤ 2^(24*t) := by
    have hh := Nat.pow_le_pow_left (by decide : (3:ℕ)^5 ≤ 2^8) (3*t)
    simpa only [← pow_mul,show 5*(3*t)=15*t by ring,
      show 8*(3*t)=24*t by ring] using hh
  have hpow : (2:ℕ)^(15*D) ≤ 2^(14*D)*(w+1)^15 := by
    calc
      _ = (2^D)^15 := by rw [← pow_mul]; congr 1; ring
      _ ≤ (3^t*(w+1))^15 := Nat.pow_le_pow_left h 15
      _ = 3^(15*t)*(w+1)^15 := by rw [mul_pow,← pow_mul]; congr 2; ring
      _ ≤ 2^(24*t)*(w+1)^15 := Nat.mul_le_mul_right _ hthree
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  have hc : (2:ℕ)^(14*D)*2^D ≤ 2^(14*D)*(w+1)^15 := by
    simpa only [← pow_add,show 14*D+D=15*D by ring] using hpow
  exact Nat.le_of_mul_le_mul_left hc (by positivity)

/-- A uniform effective survival bound, allowing an arbitrary initial
prefix R. Its cost and the two edit-prefix costs must be paid by the common
suffix. The exponent and constant do not depend on the number of runs. -/
theorem prefixed_source_bound {R P Q S : List Letter} {w u : ℕ}
    (hb : binaryCost P=binaryCost Q) (ht : ternaryCost P=ternaryCost Q)
    (hbudget : 5*ternaryCost R+10*ternaryCost P ≤ 2*ternaryCost S)
    (hw : 0<w) (h : Path (R++nearWord P Q S) w u) :
    2^binaryCost (R++nearWord P Q S) ≤ (w+1)^15 := by
  obtain ⟨v,hR,hN⟩ := path_append_split h
  have hv : 0<v := hw.trans_le (path_le hR)
  have hend := common_suffix_endpoint hb ht hv hN
  have hupper := HV18Survival.path_succ_pow_le h
  have htotal : ternaryCost (R++nearWord P Q S) =
      ternaryCost S+(ternaryCost R+2*ternaryCost P+ternaryCost S) := by
    simp only [nearWord,ternaryCost_append,ht]
    omega
  have hpow : 2^binaryCost (R++nearWord P Q S) ≤
      3^(ternaryCost R+2*ternaryCost P+ternaryCost S)*(w+1) := by
    have hmul : 3^ternaryCost S*2^binaryCost (R++nearWord P Q S) ≤
        3^ternaryCost S*(3^(ternaryCost R+2*ternaryCost P+ternaryCost S)*(w+1)) := by
      calc
        _ ≤ 2^binaryCost (R++nearWord P Q S)*(u+1) := by
          simpa only [Nat.mul_comm] using
            Nat.mul_le_mul_left (2^binaryCost (R++nearWord P Q S))
              (hend.trans (Nat.le_succ u))
        _ ≤ 3^ternaryCost (R++nearWord P Q S)*(w+1) := hupper
        _ = _ := by rw [htotal,pow_add]; ring
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)
  apply fifteenth_of_pow_budget hpow
  have htD := HV18RunCarry.ternaryCost_le_binaryCost (R++nearWord P Q S)
  simp only [nearWord,ternaryCost_append,HV18RunCarry.binaryCost_append,← hb,← ht] at htD ⊢
  omega

/-- Hence near-repeated histories of unbounded precision cannot all start
at one positive integer. This is an actual positive-path exclusion. -/
theorem no_unbounded_prefixed_histories (w : ℕ) (hw : 0<w) :
    ¬∀ N : ℕ, ∃ R P Q S u, binaryCost P=binaryCost Q ∧
      ternaryCost P=ternaryCost Q ∧
      5*ternaryCost R+10*ternaryCost P ≤ 2*ternaryCost S ∧
      Path (R++nearWord P Q S) w u ∧ N ≤ binaryCost (R++nearWord P Q S) := by
  intro he
  obtain ⟨R,P,Q,S,u,hb,ht,hbudget,hpath,hcost⟩ := he ((w+1)^15)
  have hp := prefixed_source_bound hb ht hbudget hw hpath
  have hh := Nat.lt_two_pow_self (n:=binaryCost (R++nearWord P Q S))
  omega

/-- An actual near-repeated history cannot meet the native backward-depth
threshold at any shell K>=24 under the stated ternary budget. With R
empty this asks that the common suffix have at least five times either
edit prefix's ternary cost. No run-count bound is assumed. -/
theorem no_deep_prefixed_common_suffix {R P Q S : List Letter} {w u K : ℕ}
    (hb : binaryCost P=binaryCost Q) (ht : ternaryCost P=ternaryCost Q)
    (hbudget : 5*ternaryCost R+10*ternaryCost P ≤ 2*ternaryCost S)
    (hw : 0<w) (h : Path (R++nearWord P Q S) w u)
    (hu : u<2^(K+1)) (hK : 24 ≤ K)
    (hdeep : 2^(5*K) ≤ 3^(2*ternaryCost (R++nearWord P Q S))) : False := by
  obtain ⟨v,hR,hN⟩ := path_append_split h
  have hv : 0<v := hw.trans_le (path_le hR)
  have hend := common_suffix_endpoint hb ht hv hN
  have hcost : 5*ternaryCost (R++nearWord P Q S) ≤ 12*ternaryCost S := by
    simp only [nearWord,ternaryCost_append,ht]
    omega
  have hdeep5 : (2:ℕ)^(25*K) ≤ 3^(10*ternaryCost (R++nearWord P Q S)) := by
    have hh := Nat.pow_le_pow_left hdeep 5
    convert hh using 1 <;> rw [← pow_mul] <;> congr 1 <;> ring
  have hpow : (2:ℕ)^(25*K) < 2^(24*K+24) := by
    calc
      _ ≤ 3^(10*ternaryCost (R++nearWord P Q S)) := hdeep5
      _ ≤ 3^(24*ternaryCost S) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (3^ternaryCost S)^24 := by rw [← pow_mul]; congr 1; ring
      _ ≤ u^24 := Nat.pow_le_pow_left hend 24
      _ < (2^(K+1))^24 := Nat.pow_lt_pow_left hu (by decide)
      _ = _ := by rw [← pow_mul]; congr 1; ring
  have hh := (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp hpow
  omega

/-- Word property used by the actual shell-witness consumer. -/
def LongCommonSuffix (V : List Letter) : Prop :=
  ∃ R P Q S, V=R++nearWord P Q S ∧ binaryCost P=binaryCost Q ∧
    ternaryCost P=ternaryCost Q ∧
    5*ternaryCost R+10*ternaryCost P ≤ 2*ternaryCost S

theorem no_deep_longCommonSuffix {V : List Letter} {w u K : ℕ}
    (hw : 0<w) (h : Path V w u) (hu : u<2^(K+1)) (hK : 24≤K)
    (hdeep : 2^(5*K) ≤ 3^(2*ternaryCost V)) : ¬LongCommonSuffix V := by
  rintro ⟨R,P,Q,S,rfl,hb,ht,hbudget⟩
  exact no_deep_prefixed_common_suffix hb ht hbudget hw h hu hK hdeep

/-- Directly consumes the backward witness of the native JointShell. -/
theorem jointShell_witness_not_longCommonSuffix {K u : ℕ}
    (hJ : JointShell K u) (hK : 24≤K) :
    ∃ V w, 0<w ∧ Path V w u ∧ 2^(5*K) ≤ 3^(2*ternaryCost V) ∧
      ¬LongCommonSuffix V := by
  obtain ⟨_hlo,hhi,_hf,V,w,hw,hV,hdeep⟩ := hJ
  exact ⟨V,w,hw,hV,hdeep,no_deep_longCommonSuffix hw hV hhi hK hdeep⟩

private def alternating : ℕ → List Letter
  | 0 => []
  | n+1 => A::B::alternating n

private theorem alternating_grades (n : ℕ) :
    binaryCost (alternating n)=4*n ∧ ternaryCost (alternating n)=3*n := by
  induction n with
  | zero => simp [alternating,binaryCost,ternaryCost]
  | succ n ih =>
    simp only [alternating,binaryCost,ternaryCost,bcost,tcost,ih.1,ih.2]
    constructor <;> omega

private theorem alternating_runs (n : ℕ) : HV18RunCarry.runs (alternating n)=n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      change 1+HV18RunCarry.runs (alternating (n+1))=n+1+1
      rw [ih]
      omega

private theorem alternating_before_B_runs (n : ℕ) (Z : List Letter) :
    HV18RunCarry.runs (alternating (n+1)++B::Z)=n+HV18RunCarry.runs (B::Z) := by
  induction n with
  | zero => simp [alternating,HV18RunCarry.runs]
  | succ n ih =>
    change 1+HV18RunCarry.runs (alternating (n+1)++B::Z)=n+1+HV18RunCarry.runs (B::Z)
    rw [ih]
    omega

/-- Formal nonvacuity in unbounded run count. These words are
(AB)^(n+1) BA (AB)^n with n=N+5, and their two halves differ. The
positive starting values may and necessarily do grow with the words. -/
theorem unbounded_run_positive_members (N : ℕ) :
    ∃ V w u, LongCommonSuffix V ∧ 0<w ∧ Path V w u ∧ N ≤ HV18RunCarry.runs V := by
  let n := N+5
  let V := nearWord [A,B] [B,A] (alternating n)
  have hclass : LongCommonSuffix V := by
    refine ⟨[],[A,B],[B,A],alternating n,rfl,?_,?_,?_⟩
    · decide
    · decide
    · simp only [ternaryCost,tcost]
      rw [(alternating_grades n).2]
      dsimp [n]
      omega
  obtain ⟨w,u,hw,hpath⟩ := HV18Forward.exists_positive_path V
  refine ⟨V,w,u,hclass,hw,hpath,?_⟩
  change N ≤ HV18RunCarry.runs (alternating (n+1)++B::A::alternating n)
  rw [alternating_before_B_runs]
  simp only [HV18RunCarry.runs]
  rw [alternating_runs]
  dsimp [n]
  omega

#print axioms common_suffix_endpoint
#print axioms prefixed_source_bound
#print axioms no_unbounded_prefixed_histories
#print axioms no_deep_prefixed_common_suffix
#print axioms jointShell_witness_not_longCommonSuffix
#print axioms unbounded_run_positive_members

end CollatzConjecture.HV18NearRepeat
