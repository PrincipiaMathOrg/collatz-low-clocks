import Mathlib

/-! The mixed checkpoint calculation in @konradburnik's n-d1a7e522d4.
The backward word is interpreted in chronological order. The forward mixed
ternary coordinate starts with i odd shortcut steps. -/
namespace CollatzConjecture.TriplingMixedMergeAffine

inductive Letter | D | I deriving DecidableEq

def step : Letter → ℚ → ℚ
  | .D, x => 2*x
  | .I, x => (2*x-1)/3

def eval : List Letter → ℚ → ℚ
  | [], x => x
  | l::w, x => eval w (step l x)

def doublings : List Letter → ℕ
  | [] => 0
  | .D::w => doublings w+1
  | .I::w => doublings w

def inverses : List Letter → ℕ
  | [] => 0
  | .D::w => inverses w
  | .I::w => inverses w+1

def slope (w : List Letter) : ℚ := 2^(doublings w)*(2/3)^(inverses w)
def forward (i : ℕ) (x : ℚ) : ℚ := (3/2)^i*(x+1)-1

theorem cancel_leading_inverse (i : ℕ) (w : List Letter) (x : ℚ) :
    eval (.I::w) (forward (i+1) x)=eval w (forward i x) := by
  simp only [eval]
  apply congrArg (eval w)
  simp only [step,forward,pow_succ];ring

/-- The signed integer walk records the legal action at -v, where the usual
odd inverse changes its positive magnitude to (2v+1)/3. -/
inductive Signed : List Letter → ℕ → ℕ → Prop
  | nil (v : ℕ) : Signed [] v v
  | double {w : List Letter} {u v : ℕ} : Signed w (2*u) v → Signed (.D::w) u v
  | inverse {w : List Letter} {u v z : ℕ} : 3*z=2*u+1 → Signed w z v → Signed (.I::w) u v

theorem signed_eval {w : List Letter} {u v : ℕ} (path : Signed w u v) : eval w (-(u:ℚ))=-(v:ℚ) := by
  induction path with
  | nil => rfl
  | double p ih => simpa [eval,step] using ih
  | @inverse w u v z eq p ih =>
    have rel : 3*(z:ℚ)=2*(u:ℚ)+1 := by exact_mod_cast eq
    change eval w ((2*(-(u:ℚ))-1)/3) = -(v:ℚ)
    rw [show (2*(-(u:ℚ))-1)/3 = -(z:ℚ) by linarith only [rel]]
    exact ih

theorem eval_translate (w : List Letter) (x y : ℚ) : eval w (x+y)=eval w x+slope w*y := by
  induction w generalizing x y with
  | nil => simp [eval,slope,doublings,inverses]
  | cons l w ih =>
    cases l with
    | D =>
      simp only [eval,step,show 2*(x+y)=2*x+2*y by ring]
      rw [ih]
      simp [slope,doublings,inverses,pow_succ];ring
    | I =>
      simp only [eval,step,show (2*(x+y)-1)/3=(2*x-1)/3+(2/3)*y by ring]
      rw [ih]
      simp [slope,doublings,inverses,pow_succ];ring

private theorem cancel_powers (a : ℕ) : (2/3:ℚ)^a*(3/2:ℚ)^a=1 := by rw [←mul_pow];norm_num

/-- An arbitrary signed prefix with h D steps and a I steps, after a+e
forward odd steps, carries the remaining 3^e/2^e exactly. -/
theorem residual_checkpoint {w : List Letter} {v : ℕ} (path : Signed w 1 v) (e : ℕ) (β : ℚ) :
    eval w (forward (inverses w+e) β) = 2^(doublings w)*(3/2)^e*(β+1)-v := by
  unfold forward
  rw [show (3/2:ℚ)^(inverses w+e)*(β+1)-1=-(↑(1:ℕ):ℚ)+((3/2)^(inverses w+e)*(β+1)) by push_cast;ring,
    eval_translate,signed_eval path]
  unfold slope
  rw [pow_add]
  linear_combination 2^(doublings w)*(3/2:ℚ)^e*(β+1)*(cancel_powers (inverses w))

/-- Exactly as many inverse-odd letters as forward odd steps gives the
integer checkpoint 2^h(β+1)-v, including the empty prefix at clock zero. -/
theorem integer_checkpoint {w : List Letter} {v : ℕ} (path : Signed w 1 v) (β : ℤ) :
    eval w (forward (inverses w) β)= ((2^(doublings w)*(β+1)-v : ℤ):ℚ) := by
  simpa using residual_checkpoint path 0 (β:ℚ)

/-- Integer numerator of the mixed coordinate when e forward odd steps
remain unmatched. The denominator is 2^e, a ternary unit. -/
def numerator (e h : ℕ) (β v : ℤ) : ℤ := 2^h*3^e*(β+1)-2^e*v

theorem numerator_rep {w : List Letter} {v : ℕ} (path : Signed w 1 v) (e : ℕ) (β : ℤ) :
    (2:ℚ)^e*eval w (forward (inverses w+e) β) = (numerator e (doublings w) β v:ℚ) := by
  rw [residual_checkpoint path]
  simp only [numerator,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_add,Int.cast_one,Int.cast_natCast,div_pow]
  field_simp

/-- Ternary legality of the next I before the checkpoint equals that for
-v. The guard is 3 dividing 2*the numerator minus its denominator. -/
theorem ternary_guard_iff (e h : ℕ) (β v : ℤ) :
    3∣2*numerator (e+1) h β v-2^(e+1) ↔ 3∣2*v+1 := by
  have ident : 2*numerator (e+1) h β v-2^(e+1) =
      3*(2*2^h*3^e*(β+1))-2^(e+1)*(2*v+1) := by unfold numerator;rw [pow_succ 3];ring
  rw [ident,dvd_sub_right (dvd_mul_right (3:ℤ) _)]
  have prime : Prime (3:ℤ) := by norm_num
  have unit : ¬(3:ℤ)∣2^(e+1) := fun hit => (by decide : ¬(3:ℤ)∣2) (prime.dvd_of_dvd_pow hit)
  exact ⟨fun hit => (prime.dvd_mul.mp hit).resolve_left unit,fun hit => dvd_mul_of_dvd_right hit _⟩

/-- A final residue 67 with e unmatched forward steps is precisely the
finite short-word congruence in the corrected replay. -/
theorem short_residue_iff (e h : ℕ) (β v : ℤ) : numerator e h β v ≡ 2^e*67 [ZMOD 243] ↔
    2^h*3^e*(β+1) ≡ (67+v)*2^e [ZMOD 243] := by
  rw [Int.modEq_iff_dvd,Int.modEq_iff_dvd]
  unfold numerator
  rw [show 2^e*67-(2^h*3^e*(β+1)-2^e*v)=(67+v)*2^e-2^h*3^e*(β+1) by ring]

/-- The coefficient of every legal signed endpoint is positive and at most 2^h times its input. -/
theorem signed_bounds {w : List Letter} {u v : ℕ} (path : Signed w u v) (pos : 0<u) :
    0<v ∧ v≤2^(doublings w)*u := by
  induction path with
  | nil => simpa [doublings] using pos
  | double p ih =>
    obtain ⟨vp,hi⟩ := ih (by omega)
    exact ⟨vp,by simpa [doublings,pow_succ,Nat.mul_assoc] using hi⟩
  | inverse eq p ih =>
    obtain ⟨vp,hi⟩ := ih (by omega)
    exact ⟨vp,hi.trans (Nat.mul_le_mul_left _ (by omega))⟩

/-- The integral checkpoint belongs to precisely the interval searched by binary search. -/
theorem checkpoint_window {w : List Letter} {v : ℕ} (path : Signed w 1 v) (β : ℤ) :
    (2:ℤ)^(doublings w)*β ≤ 2^(doublings w)*(β+1)-v ∧
    2^(doublings w)*(β+1)-v < 2^(doublings w)*(β+1) := by
  obtain ⟨vp,hi⟩ := signed_bounds path (by decide)
  simp only [Nat.mul_one] at hi
  have hv : (v:ℤ)≤2^(doublings w) := by exact_mod_cast hi
  have hp : 0<(v:ℤ) := by exact_mod_cast vp
  rw [mul_add,mul_one]
  omega

#print axioms residual_checkpoint
#print axioms ternary_guard_iff
#print axioms short_residue_iff
#print axioms checkpoint_window
end CollatzConjecture.TriplingMixedMergeAffine
