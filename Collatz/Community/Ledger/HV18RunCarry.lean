import Collatz.Community.Ledger.HV18Clock

/-! Arithmetic of actual restricted-minima paths, grouped into maximal B-runs.
The run argument and Evertse application originate in Robertboy18's findings
note n-d816556128. No Diophantine finiteness theorem is assumed in this file. -/

set_option maxHeartbeats 0

namespace CollatzConjecture.HV18RunCarry

open RestrictedMinima RestrictedMinima.Letter RestrictedMinimaRunBounds

/-- A pair records a positive B-run followed by an A-run. -/
def body : List (ℕ × ℕ) → List Letter
  | [] => []
  | (b, a) :: r => List.replicate b B ++ List.replicate a A ++ body r

def word (a : ℕ) (r : List (ℕ × ℕ)) : List Letter :=
  List.replicate a A ++ body r

def Valid : List (ℕ × ℕ) → Prop
  | [] => True
  | (b, a) :: r => 0 < b ∧ (r ≠ [] → 0 < a) ∧ Valid r

def dcost : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (b, a) :: r => 3 * b + a + dcost r

def tcost : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (b, a) :: r => 2 * b + a + tcost r

/-- Count maximal nonempty B-runs directly on the original word. -/
def runs : List Letter → ℕ
  | [] => 0
  | A :: r => runs r
  | B :: [] => 1
  | B :: A :: r => 1 + runs (A :: r)
  | B :: B :: r => runs (B :: r)

theorem binaryCost_append (V W : List Letter) :
    binaryCost (V ++ W) = binaryCost V + binaryCost W := by
  induction V with
  | nil => simp [binaryCost]
  | cons l V ih => simp [binaryCost, ih, Nat.add_assoc]

theorem binaryCost_replicate (l : Letter) (n : ℕ) :
    binaryCost (List.replicate n l) = n * bcost l := by
  induction n with
  | zero => simp [binaryCost]
  | succ n ih => simp [List.replicate_succ, binaryCost, ih]; ring

@[simp] theorem body_costs (r : List (ℕ × ℕ)) :
    binaryCost (body r) = dcost r ∧ ternaryCost (body r) = tcost r := by
  induction r with
  | nil => simp [body, dcost, tcost, binaryCost, ternaryCost]
  | cons x r ih =>
    rcases x with ⟨b, a⟩
    simp [body, dcost, tcost, binaryCost_append, ternaryCost_append,
      binaryCost_replicate, ternaryCost_replicate, bcost, RestrictedMinima.tcost,
      ih.1, ih.2, Nat.mul_comm, Nat.add_assoc]

@[simp] theorem word_costs (a : ℕ) (r : List (ℕ × ℕ)) :
    binaryCost (word a r) = a + dcost r ∧
      ternaryCost (word a r) = a + tcost r := by
  simp [word, binaryCost_append, ternaryCost_append, binaryCost_replicate,
    ternaryCost_replicate, bcost, RestrictedMinima.tcost, (body_costs r).1,
    (body_costs r).2]

theorem tcost_le_dcost (r : List (ℕ × ℕ)) : tcost r ≤ dcost r := by
  induction r with
  | nil => rfl
  | cons x r ih => rcases x with ⟨b,a⟩; simp only [tcost, dcost]; omega

/-- Each pair is (X_i,Y_i) from the exact run carry identity. -/
def carries (p : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (b, a) :: r =>
    (2 ^ p * 3 ^ (2 * b + a + tcost r),
      2 ^ (p + 3 * b) * 3 ^ (a + tcost r)) :: carries (p + 3 * b + a) r

def xsum (p : ℕ) (r : List (ℕ × ℕ)) : ℕ := ((carries p r).map Prod.fst).sum
def ysum (p : ℕ) (r : List (ℕ × ℕ)) : ℕ := ((carries p r).map Prod.snd).sum

theorem carries_scale (p q : ℕ) (r : List (ℕ × ℕ)) :
    carries (p + q) r = (carries q r).map (fun z => (2 ^ p * z.1, 2 ^ p * z.2)) := by
  induction r generalizing q with
  | nil => rfl
  | cons x r ih =>
    rcases x with ⟨b,a⟩
    simp only [carries, List.map_cons]
    congr 1
    · simp only [pow_add]; congr 1 <;> ring
    · simpa only [Nat.add_assoc] using ih (q + 3 * b + a)

theorem sums_scale (p q : ℕ) (r : List (ℕ × ℕ)) :
    xsum (p + q) r = 2 ^ p * xsum q r ∧
      ysum (p + q) r = 2 ^ p * ysum q r := by
  simp only [xsum, ysum, carries_scale p q, List.map_map]
  constructor <;> simp [Function.comp_def, List.sum_map_mul_left]

theorem path_carry_body {r : List (ℕ × ℕ)} {w u : ℕ} (h : Path (body r) w u) :
    2 ^ dcost r * u + ysum 0 r = 3 ^ tcost r * w + xsum 0 r := by
  induction r generalizing w with
  | nil => cases h; simp [dcost, tcost, xsum, ysum, carries]
  | cons z r ih =>
    rcases z with ⟨b,a⟩
    obtain ⟨v, hb, hrest⟩ := path_append_split (show Path
      (List.replicate b B ++ (List.replicate a A ++ body r)) w u by
      simpa only [body, List.append_assoc] using h)
    obtain ⟨x, ha, hr⟩ := path_append_split hrest
    have hB := path_B_run_eq hb
    have hA := path_A_run_eq ha
    have hR := ih hr
    have hB' : 2 ^ (3 * b) * v + 2 ^ (3 * b) =
        3 ^ (2 * b) * w + 3 ^ (2 * b) := by
      simpa only [pow_mul, show (2:ℕ)^3=8 by norm_num,
        show (3:ℕ)^2=9 by norm_num, Nat.mul_add, Nat.mul_one] using hB
    have hx := (sums_scale (3*b+a) 0 r).1
    have hy := (sums_scale (3*b+a) 0 r).2
    simp only [Nat.add_zero] at hx hy
    simp only [dcost, tcost, xsum, ysum, carries, List.map_cons, List.sum_cons,
      Nat.zero_add, pow_zero, one_mul]
    change 2^(3*b+a+dcost r)*u +
        (2^(3*b)*3^(a+tcost r) + ysum (3*b+a) r) =
      3^(2*b+a+tcost r)*w +
        (3^(2*b+a+tcost r) + xsum (3*b+a) r)
    rw [hx, hy]
    simp only [pow_add]
    nlinarith [congrArg (fun n : ℕ => n * (2 ^ (3*b) * 2^a)) hR,
      congrArg (fun n : ℕ => n * (2 ^ (3*b) * 3^(tcost r))) hA,
      congrArg (fun n : ℕ => n * (3^a * 3^(tcost r))) hB']

/-- Exact natural carry identity for any actual path, with no legality hypothesis
on a supplied run form beyond that already enforced by `Path`. -/
theorem path_carry {a : ℕ} {r : List (ℕ × ℕ)} {w u : ℕ}
    (h : Path (word a r) w u) :
    2 ^ (a + dcost r) * u + ysum a r =
      3 ^ (a + tcost r) * w + xsum a r := by
  obtain ⟨v, ha, hr⟩ := path_append_split h
  have hA := path_A_run_eq ha
  have hR := path_carry_body hr
  have hx := (sums_scale a 0 r).1
  have hy := (sums_scale a 0 r).2
  simp only [Nat.add_zero] at hx hy
  rw [hx, hy]
  simp only [pow_add]
  nlinarith [congrArg (fun n : ℕ => n * 2^a) hR,
    congrArg (fun n : ℕ => n * 3^tcost r) hA]

theorem normal_form (W : List Letter) :
    ∃ a r, W = word a r ∧ Valid r ∧ r.length = runs W := by
  induction W with
  | nil => exact ⟨0, [], rfl, trivial, rfl⟩
  | cons l W ih =>
    obtain ⟨a,r,he,hv,hc⟩ := ih
    subst W
    cases l with
    | A =>
      refine ⟨a+1,r,?_,hv,?_⟩
      · simp [word, List.replicate_succ]
      · simpa only [runs] using hc
    | B =>
      cases a with
      | succ a =>
        refine ⟨0,(1,a+1)::r,?_,?_,?_⟩
        · simp [word, body]
        · exact ⟨by omega, by omega, hv⟩
        · simp only [List.length_cons]
          rw [hc]
          simp [word, List.replicate_succ, runs, Nat.add_comm]
      | zero =>
        cases r with
        | nil => exact ⟨0,[(1,0)],rfl,⟨by omega,by simp,trivial⟩,rfl⟩
        | cons z r =>
          rcases z with ⟨b,a⟩
          rcases hv with ⟨hb,ha,hr⟩
          obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
          refine ⟨0,(b+2,a)::r,?_,⟨by omega,ha,hr⟩,?_⟩
          · simp [word, body, List.replicate_succ, Nat.add_assoc]
          · change r.length + 1 = _
            change r.length + 1 = _ at hc
            rw [hc]
            simp [word, body, List.replicate_succ, runs]

/-- A path's upper affine estimate; elementary observation from Robertboy18's
HV18Survival scratch proof, reproduced here only as a dependency. -/
theorem path_upper {W : List Letter} {w u : ℕ} (h : Path W w u) :
    2 ^ binaryCost W * (u+1) ≤ 3 ^ ternaryCost W * (w+1) := by
  induction h with
  | nil u => simp [binaryCost, ternaryCost]
  | @cons l W w v u hs ht ih =>
    cases l with
    | A =>
      simp only [StepOK] at hs
      simp only [binaryCost,ternaryCost,bcost,RestrictedMinima.tcost,pow_add]
      norm_num
      calc
        2 * 2 ^ binaryCost W * (u+1) = 2 * (2 ^ binaryCost W * (u+1)) := by ring
        _ ≤ 2 * (3 ^ ternaryCost W * (v+1)) := Nat.mul_le_mul_left 2 ih
        _ = 3 ^ ternaryCost W * (2*v+2) := by ring
        _ ≤ 3 ^ ternaryCost W * (3*w+3) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    | B =>
      simp only [StepOK] at hs
      simp only [binaryCost,ternaryCost,bcost,RestrictedMinima.tcost,pow_add]
      norm_num
      calc
        8 * 2 ^ binaryCost W * (u+1) = 8 * (2 ^ binaryCost W * (u+1)) := by ring
        _ ≤ 8 * (3 ^ ternaryCost W * (v+1)) := Nat.mul_le_mul_left 8 ih
        _ = 3 ^ ternaryCost W * (8*v+8) := by ring
        _ = 3 ^ ternaryCost W * (9*w+9) := by rw [show 8*v+8=9*w+9 by omega]
        _ = _ := by ring

theorem word_binary_le_ternary_power (W : List Letter) :
    2 ^ binaryCost W ≤ 3 ^ ternaryCost W := by
  induction W with
  | nil => simp [binaryCost,ternaryCost]
  | cons l W ih =>
    cases l <;> simp only [binaryCost,ternaryCost,bcost,RestrictedMinima.tcost,pow_add]
    · exact Nat.mul_le_mul (by norm_num) ih
    · exact Nat.mul_le_mul (by norm_num) ih

theorem ternaryCost_le_binaryCost (W : List Letter) : ternaryCost W ≤ binaryCost W := by
  induction W with
  | nil => rfl
  | cons l W ih => cases l <;> simp only [binaryCost,ternaryCost,bcost,RestrictedMinima.tcost] <;> omega

end CollatzConjecture.HV18RunCarry
