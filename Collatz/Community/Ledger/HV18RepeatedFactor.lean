import Collatz.Community.Ledger.HV18Cylinders
import Collatz.Community.Ledger.HV18Survival
import Collatz.Community.Ledger.HV18RunCarry

/-!
# Repeated factors exclude actual deep restricted-G witnesses

The cylinder/divisibility and positive-path infrastructure is imported
unchanged from its original authors. HV18NearRepeat supplied an earlier
equal-grade, common-suffix family exclusion. Here neither matching grades,
nonoverlap, nor a large-shell cutoff is needed. A repeated factor with
5*t(factor) >= 2*t(full history)+4 cannot occur in a deep actual witness.
This is a restricted witness-family exclusion, not eventual shell emptiness,
the N18 shell-count target, N19, or either global Collatz obligation.
-/
set_option maxHeartbeats 2000000
namespace CollatzConjecture.HV18RepeatedFactor
open RestrictedMinima RestrictedMinima.Letter RestrictedMinimaRunBounds

/-- Two distinct occurrences on one word; overlap is allowed. -/
def RepeatedFactor (W S : List Letter) : Prop :=
  ∃ P Q R T : List Letter,
    W = (P ++ S) ++ R ∧ W = (Q ++ S) ++ T ∧ P.length < Q.length

theorem path_strict {W : List Letter} {x y : ℕ}
    (p : Path W x y) (hx : 0 < x) (hW : W ≠ []) : x < y := by
  cases p with
  | nil => exact (hW rfl).elim
  | @cons l W x z y hs pt =>
    have hxz : x < z := by
      cases l <;> simp only [StepOK] at hs <;> omega
    exact hxz.trans_le (path_le pt)

theorem path_unique_endpoint {W : List Letter} {x y z : ℕ}
    (p : Path W x y) (q : Path W x z) : y = z := by
  have he := HV18Rectangle.path_balance p q
  have hp : 0 < 2 ^ binaryCost W := by positivity
  nlinarith

/-- Positive increasing outputs of the same factor occupy one ternary
residue class, so their gap pays the entire ternary precision. -/
theorem factor_output_separation {S : List Letter} {a b y z : ℕ}
    (p : Path S a y) (q : Path S b z) (hyz : y < z) :
    3 ^ ternaryCost S ≤ z - y := by
  have hm := (HV18Rectangle.path_modEq p q).2
  exact Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' hyz.le).mp hm)

/-- No equality of clocks or grades of the prefixes is required. -/
theorem repeated_factor_endpoint {W S : List Letter} {w u : ℕ}
    (p : Path W w u) (hw : 0 < w) (hr : RepeatedFactor W S) :
    3 ^ ternaryCost S < u := by
  obtain ⟨P,Q,R,T,hW₁,hW₂,hlen⟩ := hr
  obtain ⟨y,pPS,pyu⟩ := path_append_split (hW₁ ▸ p)
  obtain ⟨z,pQS,pzu⟩ := path_append_split (hW₂ ▸ p)
  obtain ⟨a,pP,pS⟩ := path_append_split pPS
  obtain ⟨b,pQ,qS⟩ := path_append_split pQS
  have hpre₁ : (P ++ S).IsPrefix W := ⟨R,hW₁.symm⟩
  have hpre₂ : (Q ++ S).IsPrefix W := ⟨T,hW₂.symm⟩
  have hlen' : (P ++ S).length < (Q ++ S).length := by
    simpa only [List.length_append] using Nat.add_lt_add_right hlen S.length
  have hpq : (P ++ S).IsPrefix (Q ++ S) :=
    List.prefix_of_prefix_length_le hpre₁ hpre₂ hlen'.le
  obtain ⟨V,hV⟩ := hpq
  have hVne : V ≠ [] := by
    intro hz
    rw [hz,List.append_nil] at hV
    have := congrArg List.length hV
    omega
  obtain ⟨v,pp,pvz⟩ := path_append_split (hV ▸ pQS)
  have he : v = y := path_unique_endpoint pp pPS
  subst v
  have hwy : 0 < y := hw.trans_le (path_le pPS)
  have hyz := path_strict pvz hwy hVne
  have hs := factor_output_separation pS qS hyz
  have hzu := path_le pzu
  omega

/-- Cancel the repeated factor's full ternary precision from the actual
path upper bound. All other word structure is unrestricted. -/
theorem repeated_factor_source_inequality {W S : List Letter} {w u : ℕ}
    (p : Path W w u) (hw : 0 < w) (hr : RepeatedFactor W S) :
    2 ^ binaryCost W ≤ 3 ^ (ternaryCost W - ternaryCost S) * (w+1) := by
  have hend := repeated_factor_endpoint p hw hr
  have hupper := HV18Survival.path_succ_pow_le p
  have hs : ternaryCost S ≤ ternaryCost W := by
    obtain ⟨P,Q,R,T,hW,hW',hlen⟩ := hr
    rw [hW,ternaryCost_append,ternaryCost_append]
    omega
  have hmul : 3^ternaryCost S * 2^binaryCost W ≤
      3^ternaryCost S * (3^(ternaryCost W-ternaryCost S)*(w+1)) := by
    calc
      _ ≤ 2^binaryCost W * (u+1) := by
        simpa only [Nat.mul_comm] using Nat.mul_le_mul_left (2^binaryCost W) (by omega : 3^ternaryCost S ≤ u+1)
      _ ≤ 3^ternaryCost W * (w+1) := hupper
      _ = _ := by rw [←Nat.mul_assoc,←pow_add,Nat.add_sub_cancel' hs]
  exact Nat.le_of_mul_le_mul_left hmul (by positivity)

/-- An effective cubic source bound, uniform in the number of maximal
B-runs. The hypothesis is a linear grade budget on a repeated factor,
not an assumed survival estimate or an external Diophantine theorem. -/
theorem repeated_factor_cubic {W S : List Letter} {w u : ℕ}
    (p : Path W w u) (hw : 0 < w) (hr : RepeatedFactor W S)
    (hbudget : 5*(ternaryCost W-ternaryCost S) ≤ 2*binaryCost W) :
    2^binaryCost W ≤ (w+1)^3 := by
  let r := ternaryCost W-ternaryCost S
  let D := binaryCost W
  have hs : 2^D ≤ 3^r*(w+1) := repeated_factor_source_inequality p hw hr
  have hthree : (3:ℕ)^(3*r) ≤ 2^(5*r) := by
    simpa only [pow_mul] using Nat.pow_le_pow_left (by decide : (3:ℕ)^3 ≤ 2^5) r
  have hh : (2:ℕ)^(2*D)*2^D ≤ 2^(2*D)*(w+1)^3 := by
    calc
      _ = (2^D)^3 := by rw [←pow_add,←pow_mul];congr 1;ring
      _ ≤ (3^r*(w+1))^3 := Nat.pow_le_pow_left hs 3
      _ = 3^(3*r)*(w+1)^3 := by rw [mul_pow,←pow_mul];congr 2;ring
      _ ≤ 2^(5*r)*(w+1)^3 := Nat.mul_le_mul_right _ hthree
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hbudget)
  exact Nat.le_of_mul_le_mul_left hh (by positivity)

/-- A finite arithmetic condition excludes repeated factors from every
native deep witness, uniformly over shells and all intervening word shapes. -/
theorem no_deep_repeated_factor {W S : List Letter} {w u K : ℕ}
    (p : Path W w u) (hw : 0 < w) (hu : u < 2 ^ (K+1))
    (hdeep : 2 ^ (5*K) ≤ 3 ^ (2*ternaryCost W))
    (hr : RepeatedFactor W S)
    (hbudget : 2*ternaryCost W+4 ≤ 5*ternaryCost S) : False := by
  have hend := repeated_factor_endpoint p hw hr
  have hsmall : (3:ℕ)^(5*ternaryCost S) < 2^(5*K+5) := by
    calc
      _ = (3^ternaryCost S)^5 := by rw [←pow_mul]; congr 1; ring
      _ < u^5 := Nat.pow_lt_pow_left hend (by decide)
      _ < (2^(K+1))^5 := Nat.pow_lt_pow_left hu (by decide)
      _ = _ := by rw [←pow_mul]; congr 1; ring
  have hlarge : (2:ℕ)^(5*K+5) ≤ 3^(5*ternaryCost S) := by
    calc
      _ = 32*2^(5*K) := by rw [pow_add]; ring
      _ ≤ 81*3^(2*ternaryCost W) := by
        exact (Nat.mul_le_mul_left 32 hdeep).trans
          (Nat.mul_le_mul_right _ (by decide : 32 ≤ 81))
      _ = 3^(2*ternaryCost W+4) := by rw [pow_add]; ring
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hbudget
  omega

def LongRepeat (W : List Letter) : Prop :=
  ∃ S, RepeatedFactor W S ∧ 2*ternaryCost W+4 ≤ 5*ternaryCost S

/-- Every actual deep backward witness avoids the new family. -/
theorem actual_deep_avoids_longRepeat {W : List Letter} {w u K : ℕ}
    (p : Path W w u) (hw : 0 < w) (hu : u < 2^(K+1))
    (hdeep : 2^(5*K) ≤ 3^(2*ternaryCost W)) : ¬LongRepeat W := by
  rintro ⟨S,hr,hbudget⟩
  exact no_deep_repeated_factor p hw hu hdeep hr hbudget

/-- Retains both native forward and backward qualifications of JointShell;
the exclusion applies to EVERY actual deep backward witness, not just a
chosen convenient witness. -/
theorem jointShell_all_witnesses_avoid {K u : ℕ}
    (hJ : JointShell K u) :
    ∀ W w, 0 < w → Path W w u → 2^(5*K) ≤ 3^(2*ternaryCost W) → ¬LongRepeat W := by
  obtain ⟨hlo,hhi,hf,hb⟩ := hJ
  intro W w hw hp hd
  exact actual_deep_avoids_longRepeat hp hw hhi hd

/-- In particular, the canonical native shell witness can always be
selected outside the enlarged repeated-factor family. -/
theorem jointShell_witness_avoids {K u : ℕ}
    (hJ : JointShell K u) :
    ∃ W w, 0 < w ∧ Path W w u ∧ 2^(5*K) ≤ 3^(2*ternaryCost W) ∧ ¬LongRepeat W := by
  obtain ⟨hlo,hhi,hf,W,w,hw,hp,hd⟩ := hJ
  exact ⟨W,w,hw,hp,hd,actual_deep_avoids_longRepeat hp hw hhi hd⟩

def alternating : ℕ → List Letter
  | 0 => []
  | n+1 => A :: B :: alternating n

def asymmetric (n : ℕ) : List Letter :=
  [A] ++ alternating n ++ [B] ++ alternating n

theorem alternating_cost (n : ℕ) : ternaryCost (alternating n) = 3*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [alternating,ternaryCost,tcost,ih]; omega

theorem asymmetric_cost (n : ℕ) : ternaryCost (asymmetric n) = 6*n+3 := by
  simp only [asymmetric,ternaryCost_append,ternaryCost,tcost,alternating_cost]
  omega

theorem alternating_binaryCost (n : ℕ) : binaryCost (alternating n) = 4*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [alternating,binaryCost,bcost,ih];omega

theorem asymmetric_binaryCost (n : ℕ) : binaryCost (asymmetric n) = 8*n+4 := by
  simp only [asymmetric,HV18Survival.binaryCost_append,binaryCost,bcost,alternating_binaryCost]
  omega

theorem asymmetric_repeated (n : ℕ) :
    RepeatedFactor (asymmetric n) (alternating n) := by
  refine ⟨[A],[A]++alternating n++[B],[B]++alternating n,[],?_,?_,?_⟩
  · simp [asymmetric,List.append_assoc]
  · simp [asymmetric,List.append_assoc]
  · simp only [List.length_append,List.length_singleton]
    omega

theorem asymmetric_longRepeat {n : ℕ} (hn : 4 ≤ n) : LongRepeat (asymmetric n) := by
  refine ⟨alternating n,asymmetric_repeated n,?_⟩
  rw [asymmetric_cost,alternating_cost]
  omega

/-- Every member of the asymmetric family beyond n=3 is excluded as an
actual deep backward witness, with no shell cutoff. -/
theorem asymmetric_no_deep {n w u K : ℕ} (hn : 4 ≤ n) (hw : 0 < w)
    (p : Path (asymmetric n) w u) (hu : u < 2^(K+1))
    (hdeep : 2^(5*K) ≤ 3^(2*ternaryCost (asymmetric n))) : False :=
  actual_deep_avoids_longRepeat p hw hu hdeep (asymmetric_longRepeat hn)

/-- A genuinely uniform survival estimate for the whole asymmetric family,
including arbitrarily many separated B-runs. -/
theorem asymmetric_cubic {n w u : ℕ} (hn : 7 ≤ n) (hw : 0 < w)
    (p : Path (asymmetric n) w u) : 2^(8*n+4) ≤ (w+1)^3 := by
  have hh := repeated_factor_cubic p hw (asymmetric_repeated n) (by
    rw [asymmetric_cost,alternating_cost,asymmetric_binaryCost];omega)
  simpa only [asymmetric_binaryCost] using hh

theorem alternating_runs (n : ℕ) : HV18RunCarry.runs (alternating n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      change 1+HV18RunCarry.runs (alternating (n+1)) = n+1+1
      rw [ih]
      omega

theorem alternating_append_B_runs (n : ℕ) (T : List Letter) :
    HV18RunCarry.runs (alternating n ++ B :: T) =
      n + HV18RunCarry.runs (B :: T) - (if n=0 then 0 else 1) := by
  induction n with
  | zero => simp [alternating]
  | succ n ih =>
    cases n with
    | zero => simp [alternating,HV18RunCarry.runs]
    | succ n =>
      change 1 + HV18RunCarry.runs (alternating (n+1) ++ B :: T) = _
      rw [ih]
      simp only [Nat.add_one_ne_zero, ite_false]
      omega

theorem asymmetric_runs {n : ℕ} (hn : 0 < n) :
    HV18RunCarry.runs (asymmetric n) = 2*n := by
  cases n with
  | zero => omega
  | succ n =>
    simp only [asymmetric,List.append_assoc,List.cons_append,
      List.nil_append,HV18RunCarry.runs]
    have hB : HV18RunCarry.runs (B :: alternating (n+1)) = n+2 := by
      change 1+HV18RunCarry.runs (alternating (n+1)) = n+2
      rw [alternating_runs]
      omega
    rw [alternating_append_B_runs,hB,ite_eq_right (by omega : ¬n+1=0)]
    omega

/-- Nonvacuity at arbitrarily many maximal B-runs, with mismatched edit
prefixes [A] and [B]. Their positive realizations are excluded as DEEP
witnesses; finite realizability itself is not claimed impossible. -/
theorem new_family_unbounded_runs (N : ℕ) :
    ∃ W w u, LongRepeat W ∧ 0 < w ∧ Path W w u ∧ N ≤ HV18RunCarry.runs W ∧
      2^binaryCost W ≤ (w+1)^3 := by
  let n := N+7
  obtain ⟨w,u,hw,hp⟩ := HV18Forward.exists_positive_path (asymmetric n)
  exact ⟨asymmetric n,w,u,asymmetric_longRepeat (by dsimp [n];omega),hw,hp,
    by rw [asymmetric_runs (by dsimp [n];omega)];dsimp [n];omega,
    by simpa only [asymmetric_binaryCost] using asymmetric_cubic (by dsimp [n];omega) hw hp⟩

#print axioms repeated_factor_endpoint
#print axioms repeated_factor_cubic
#print axioms no_deep_repeated_factor
#print axioms jointShell_all_witnesses_avoid
#print axioms jointShell_witness_avoids
#print axioms new_family_unbounded_runs
#print axioms asymmetric_cubic
#print axioms asymmetric_no_deep

end CollatzConjecture.HV18RepeatedFactor
