import Collatz.Community.Ledger.Row224MixedObstruction

/-!
No bounded walks at finite fees. See n-1a5bf4e843, §§1–3.

On the positive integers allow a shortcut step in either direction, or a
jump between c and 9*c−1 in either direction when c ≡ 1 mod 9 and c has
strictly lower price than the original buyer b. For every bound D and every
finite set of positive real fees, however assigned, arbitrarily large buyers
b ≡ 1 mod 9 cannot get from b to 9*b−1 in D moves. A finite book of fixed
clocks would give a uniform D by summing clocks and counting purchases.

A mark records meeting the starting sequence with fixed clocks. Every walk
paying a crossing edge must buy another crossing edge. Evaluate the two
affine cost coefficients at the shifted coordinate X−7. The integer cut
makes them both positive. Finite walk lengths and finitely many fees give
a uniform gap for the slope drops and for constant drops in slope ties.
Choosing a near-minimum twice finishes the argument without an infinite
recursion on the chosen walks.
-/

namespace CollatzConjecture.FiniteFeeObstruction
open Function Filter
set_option maxHeartbeats 2600000
set_option maxRecDepth 16000

def Buy (w : ℕ → ℝ) (b c : ℕ) : Prop :=
  0 < c ∧ c % 9 = 1 ∧ w c * (c : ℝ) < w b * (b : ℝ)

def Move (w : ℕ → ℝ) (b x y : ℕ) : Prop :=
  shortcutStep x = y ∨ shortcutStep y = x ∨
  (Buy w b x ∧ y = 9*x-1) ∨ (Buy w b y ∧ x = 9*y-1)

def Walk (w : ℕ → ℝ) (b : ℕ) : ℕ → ℕ → ℕ → Prop
  | 0, x, y => x = y
  | d+1, x, y => x = y ∨ ∃ z, Move w b x z ∧ Walk w b d z y

/-! Freeze finite choices simultaneously along large integers with the prescribed residues.
The ultrafilter is used only to select a side of finite disjunctions. -/

open private address enter from Collatz.Community.Ledger.Row224MixedObstruction

private noncomputable def U : Ultrafilter ℕ := Ultrafilter.of atTop

private theorem large (m : ℕ) : ∀ᶠ n in U, m ≤ n :=
  (eventually_ge_atTop m).filter_mono (Ultrafilter.of_le atTop)

private structure Samples where
  b : ℕ → ℕ
  X : ℕ → ℕ
  grow : ∀ n, n < b n
  row : ∀ n, b n % 576 = 244
  eq : ∀ n, b n + 12 = 16*X n
  big : ∀ n, 256 ≤ X n
  bin : ∀ n, 2^(n+6) ∣ X n
  tri : ∀ n, 3^(n+9) ∣ X n - 7

private theorem samples_exist : Nonempty Samples := by
  have h (n : ℕ) : ∃ b X : ℕ, n < b ∧ b%576 = 244 ∧ b+12 = 16*X ∧
      256 ≤ X ∧ 2^(n+6) ∣ X ∧ 3^(n+9) ∣ X-7 := by
    obtain ⟨b,X,h1,h2,_,_,_,h3,h4,h5,h6⟩ := address n (n+10) n n le_rfl
    exact ⟨b,X,h1,h2,h3,h4,h5,h6⟩
  choose b X h1 h2 h3 h4 h5 h6 using h
  exact ⟨⟨b,X,h1,h2,h3,h4,h5,h6⟩⟩

private def top (x : ℕ → ℕ) (n : ℕ) := 9*x n-1

private def Mark (s : Samples) (x : ℕ → ℕ) : Prop :=
  ∃ i j : ℕ, ∀ᶠ n in U, shortcutStep^[i] (s.b n) = shortcutStep^[j] (x n)

private def Cross (s : Samples) (x : ℕ → ℕ) : Prop :=
  ¬ (Mark s x ↔ Mark s (top x))

private theorem base_cross (s : Samples) : Cross s s.b := by
  intro he
  obtain ⟨i,j,hit⟩ := he.mp ⟨0,0,Eventually.of_forall (fun _ => rfl)⟩
  obtain ⟨n,h,hi,hj⟩ := (hit.and ((large i).and (large j))).exists
  have row := s.row n
  have eq := s.eq n
  have c := Row224MixedObstruction.contact_bounds eq (s.big n) (s.bin n) (s.tri n) hi hj h
  unfold top at c
  exact c.2 (Or.inr ⟨by omega,by omega⟩)

private theorem mark_eq {s : Samples} {x y : ℕ → ℕ} (h : ∀ᶠ n in U, x n = y n) :
    Mark s x ↔ Mark s y := by
  constructor
  · rintro ⟨i,j,e⟩
    exact ⟨i,j,(e.and h).mono fun n hh => by rw [← hh.2]; exact hh.1⟩
  · rintro ⟨i,j,e⟩
    exact ⟨i,j,(e.and h).mono fun n hh => by rw [hh.2]; exact hh.1⟩

private theorem mark_step {s : Samples} {x y : ℕ → ℕ}
    (h : ∀ᶠ n in U, shortcutStep (x n) = y n) : Mark s x ↔ Mark s y := by
  constructor
  · rintro ⟨i,j,e⟩
    refine ⟨i+1,j,(e.and h).mono ?_⟩
    rintro n ⟨ee,hh⟩
    rw [iterate_succ_apply',ee,← hh,← iterate_succ_apply,iterate_succ_apply']
  · rintro ⟨i,j,e⟩
    refine ⟨i,j+1,(e.and h).mono ?_⟩
    rintro n ⟨ee,hh⟩
    rw [iterate_succ_apply,hh,ee]

/-! An integer cut for a labelled sequence. Prior to the cut the word
has r odd steps in reserve. Afterwards it has a positive value z at X=7.
Here the multiplier m need not be recorded as a power of two. -/

private def Pre (s : Samples) (y : ℕ → ℕ) : Prop :=
  ∃ m d r : ℕ, 0 < d ∧ d ≤ m ∧
    ∀ᶠ n in U, ∃ u : ℕ, s.X n = 2^r*u ∧ y n+d = m*(3^r*u)

private def Post (s : Samples) (y : ℕ → ℕ) : Prop :=
  ∃ m z r : ℕ, 0 < z ∧ 3^r*z ≤ 7*m ∧
    ∀ᶠ n in U, ∃ u : ℕ, s.X n = 7+3^r*u ∧ y n = z+m*u

private theorem move_post {s : Samples} {x y : ℕ → ℕ}
    (h : ∀ᶠ n in U, 3*x n + 1 = 2*y n) (good : Post s y) : Post s x := by
  obtain ⟨m,z,r,zp,le,rep⟩ := good
  have lift : ∀ᶠ n in U, ∃ u : ℕ, s.X n = 7+3^(r+1)*u ∧ y n = z+3*(m*u) := by
    refine (rep.and (large r)).mono ?_
    rintro n ⟨⟨t,ht,hy⟩,hn⟩
    have div := dvd_trans (Nat.pow_dvd_pow 3 (show r+1 ≤ n+9 by omega)) (s.tri n)
    rw [ht,Nat.add_sub_cancel_left,pow_succ] at div
    obtain ⟨u,rfl⟩ := (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 3^r)).mp div
    exact ⟨u,by rw [ht,pow_succ]; ring,by rw [hy]; ring⟩
  have both := h.and lift
  obtain ⟨i,oi,u,_,yi⟩ := both.exists
  obtain ⟨a,ha,ap⟩ : ∃ a : ℕ, 3*a+1 = 2*z ∧ 0<a := ⟨x i - 2*(m*u),by omega⟩
  refine ⟨2*m,a,r+1,ap,?_,both.mono ?_⟩
  · rw [pow_succ]
    have hh := Nat.mul_le_mul_left (3^r) (show 3*a ≤ 2*z by omega)
    nlinarith
  · rintro n ⟨od,v,hv,hy⟩
    exact ⟨v,hv,by rw [Nat.mul_assoc]; omega⟩

private theorem move_pre {s : Samples} {x y : ℕ → ℕ}
    (h : ∀ᶠ n in U, 3*x n + 1 = 2*y n) (good : Pre s y) : Pre s x ∨ Post s x := by
  obtain ⟨m,d,r,dp,dm,rep⟩ := good
  cases r with
  | zero =>
    right
    apply move_post h
    refine ⟨m,7*m-d,0,by omega,by rw [pow_zero,one_mul]; exact Nat.sub_le _ _,rep.mono ?_⟩
    rintro n ⟨u,hx,hy⟩
    simp only [pow_zero,one_mul] at hx hy ⊢
    have := s.big n
    refine ⟨u-7,by omega,?_⟩
    rw [Nat.mul_sub,mul_comm m 7]
    have := Nat.mul_le_mul_left m (show 7 ≤ u by omega)
    rw [mul_comm m 7] at this
    omega
  | succ r =>
    left
    obtain ⟨i,oi,u,_,yi⟩ := (h.and rep).exists
    rw [pow_succ,show m*(3^r*3*u)=3*(m*(3^r*u)) by ring] at yi
    obtain ⟨a,ha⟩ : ∃ a : ℕ, 3*a = 2*d+1 := ⟨2*(m*(3^r*u))-x i,by omega⟩
    refine ⟨m,a,r,by omega,by omega,(h.and rep).mono ?_⟩
    rintro n ⟨od,v,hv,hy⟩
    rw [pow_succ,show m*(3^r*3*v)=3*(m*(3^r*v)) by ring] at hy
    refine ⟨2*v,by rw [hv,pow_succ]; ring,?_⟩
    rw [show m*(3^r*(2*v))=2*(m*(3^r*v)) by ring]
    omega

private theorem pull_one {s : Samples} {x : ℕ → ℕ}
    (good : Pre s (fun n => shortcutStep (x n)) ∨ Post s (fun n => shortcutStep (x n))) :
    Pre s x ∨ Post s x := by
  have par : ∀ᶠ n in U, x n = 2*shortcutStep (x n) ∨ 3*x n+1 = 2*shortcutStep (x n) := by
    apply Eventually.of_forall
    intro n
    unfold shortcutStep
    split <;> rename_i hh <;> rw [Nat.even_iff] at hh <;> omega
  rcases Ultrafilter.eventually_or.mp par with ev|od
  · rcases good with ⟨m,d,r,dp,le,rep⟩ | ⟨m,z,r,zp,le,rep⟩
    · left
      refine ⟨2*m,2*d,r,by omega,by omega,(ev.and rep).mono ?_⟩
      rintro n ⟨en,u,hu,hy⟩
      dsimp only at hy
      exact ⟨u,hu,by rw [en,Nat.mul_assoc]; omega⟩
    · right
      refine ⟨2*m,2*z,r,by omega,by nlinarith,(ev.and rep).mono ?_⟩
      rintro n ⟨en,u,hu,hy⟩
      dsimp only at hy
      exact ⟨u,hu,by rw [en,hy]; ring⟩
  · exact good.elim (move_pre od) (fun h => Or.inr (move_post od h))

private theorem cut {s : Samples} {x : ℕ → ℕ} (label : Mark s x) :
    Pre s x ∨ Post s x := by
  obtain ⟨i,j,h⟩ := label
  have pullBack (l : ℕ) (y : ℕ → ℕ)
      (p : Pre s (fun n => shortcutStep^[l] (y n))) : Pre s y ∨ Post s y := by
    induction l generalizing y with
    | zero => exact Or.inl p
    | succ l ih =>
      apply pull_one
      exact ih _ p
  apply pullBack (5+j)
  refine ⟨1,1,i+1,by decide,le_rfl,(h.and (large i)).mono ?_⟩
  rintro n ⟨hit,hi⟩
  obtain ⟨u,hu⟩ := dvd_trans (Nat.pow_dvd_pow 2 (show i+1 ≤ n+6 by omega)) (s.bin n)
  refine ⟨u,hu,?_⟩
  dsimp only
  rw [one_mul,iterate_add_apply,← hit,← iterate_add_apply,enter i (s.eq n) hu]

/-! Read the two coefficients using the shifted variable X−7. The second
coefficient is positive by the cut, even when the underlying price is tied
to leading order. -/
private def Line (s : Samples) (x : ℕ → ℕ) (a b : ℝ) : Prop :=
  ∀ᶠ n in U, (x n : ℝ) = a * ((s.X n : ℝ) - 7) + b

private theorem marked_line {s : Samples} {x : ℕ → ℕ} (label : Mark s x) :
    ∃ a b : ℝ, 1 ≤ 7*a ∧ 0 < b ∧ Line s x a b := by
  rcases cut label with ⟨m,d,r,dp,dm,rep⟩ | ⟨m,z,r,zp,le,rep⟩
  · let a := (m:ℝ)*3^r/2^r
    have ha : (m:ℝ) ≤ a := by
      apply (le_div_iff₀ (by positivity : 0 < (2:ℝ)^r)).mpr
      exact_mod_cast Nat.mul_le_mul_left m (Nat.pow_le_pow_left (by decide : 2 ≤ 3) r)
    have dp' : (1:ℝ) ≤ d := by exact_mod_cast dp
    have dm' : (d:ℝ) ≤ m := by exact_mod_cast dm
    refine ⟨a,7*a-d,by linarith,by linarith,rep.mono ?_⟩
    rintro n ⟨u,hu,hy⟩
    have ex : (s.X n:ℝ) = 2^r*(u:ℝ) := by exact_mod_cast hu
    have ey : (x n:ℝ) + d = m*(3^r*(u:ℝ)) := by exact_mod_cast hy
    rw [ex, eq_sub_of_add_eq ey]
    unfold a
    field_simp
    ring
  · have div : 1 ≤ 7*((m:ℝ)/3^r) := by
      rw [← mul_div_assoc,le_div_iff₀ (by positivity : 0 < (3:ℝ)^r),one_mul]
      have p := Nat.mul_le_mul_left (3^r) zp
      have : 3^r ≤ 7*m := by omega
      exact_mod_cast this
    refine ⟨_,z,div,by exact_mod_cast zp,rep.mono ?_⟩
    rintro n ⟨u,hu,hy⟩
    rw [hu,hy]
    push_cast
    field_simp
    ring

private theorem crossing_line {s : Samples} {x : ℕ → ℕ}
    (xp : ∀ᶠ n in U, 0 < x n) (cross : Cross s x) :
    ∃ a b : ℝ, 1 ≤ 63*a ∧ 0 < b ∧ Line s x a b := by
  by_cases lab : Mark s x
  · obtain ⟨a,b,h,p,e⟩ := marked_line lab
    exact ⟨a,b,by linarith,p,e⟩
  have up : Mark s (top x) := by unfold Cross at cross; tauto
  obtain ⟨a,b,h,p,e⟩ := marked_line up
  refine ⟨a/9,(b+1)/9,by linarith,by linarith,(xp.and e).mono ?_⟩
  rintro n ⟨pos,eq⟩
  unfold top at eq
  rw [Nat.cast_sub (by omega : 1 ≤ 9*x n)] at eq
  push_cast at eq
  linarith

private theorem far (s : Samples) (B : ℝ) :
    ∀ᶠ n in U, B < (s.X n:ℝ)-7 := by
  obtain ⟨m,hm⟩ := exists_nat_gt B
  refine (large (16*(m+7))).mono ?_
  intro n hn
  have e := s.eq n
  have g := s.grow n
  have p : m+7 < s.X n := by omega
  have p' : (m:ℝ)+7 < s.X n := by exact_mod_cast p
  linarith

private theorem compare_lines {s : Samples} {a b c d : ℝ}
    (h : ∀ᶠ n in U, a*((s.X n:ℝ)-7)+b < c*((s.X n:ℝ)-7)+d) :
    a < c ∨ (a = c ∧ b < d) := by
  rcases lt_trichotomy a c with lt|eq|gt
  · exact Or.inl lt
  · obtain ⟨n,p⟩ := h.exists
    subst c
    exact Or.inr ⟨rfl,by linarith⟩
  · obtain ⟨n,p,q⟩ := (h.and (far s ((d-b)/(a-c)))).exists
    have := (div_lt_iff₀ (sub_pos.mpr gt)).mp q
    linarith

private theorem uniform_fee (w : ℕ → ℝ) (fees : (Set.range w).Finite) (x : ℕ → ℕ) :
    ∃ p ∈ Set.range w, ∀ᶠ n in U, w (x n) = p := by
  apply (Ultrafilter.eventually_exists_mem_iff fees).mp
  exact Eventually.of_forall fun n => ⟨w (x n),⟨_,rfl⟩,rfl⟩

/-! Each bounded walk crossing the mark must use a crossing purchase.
The intermediate integers in the walk are completely unrestricted. -/
private theorem stay (w : ℕ → ℝ) (b d x : ℕ) : Walk w b d x x := by
  cases d
  · rfl
  · exact Or.inl rfl

private theorem cross_move {s : Samples} {w : ℕ → ℝ} {b x y : ℕ → ℕ}
    (mv : ∀ᶠ n in U, Move w (b n) (x n) (y n))
    (ne : ¬(Mark s x ↔ Mark s y)) :
    ((∀ᶠ n in U, Buy w (b n) (x n)) ∧ Cross s x) ∨
    ((∀ᶠ n in U, Buy w (b n) (y n)) ∧ Cross s y) := by
  unfold Move at mv
  simp only [Ultrafilter.eventually_or] at mv
  rcases mv with f|r|p|q
  · exact (ne (mark_step f)).elim
  · exact (ne (mark_step r).symm).elim
  · have link : Mark s y ↔ Mark s (top x) :=
      mark_eq (p.mono fun _ pair => pair.2)
    exact Or.inl ⟨p.mono fun _ pair => pair.1,fun h => ne (h.trans link.symm)⟩
  · have link : Mark s x ↔ Mark s (top y) :=
      mark_eq (q.mono fun _ pair => pair.2)
    exact Or.inr ⟨q.mono fun _ pair => pair.1,fun h => ne (link.trans h.symm)⟩

private theorem cross_walk {s : Samples} {w : ℕ → ℝ} {b x z : ℕ → ℕ} {d : ℕ}
    (walk : ∀ᶠ n in U, Walk w (b n) d (x n) (z n))
    (ne : ¬(Mark s x ↔ Mark s z)) :
    ∃ y : ℕ → ℕ, Cross s y ∧ (∀ᶠ n in U, Buy w (b n) (y n)) ∧
      ∀ᶠ n in U, Walk w (b n) d (x n) (y n) := by
  induction d generalizing x with
  | zero => exact (ne (mark_eq (show ∀ᶠ n in U, x n = z n from walk))).elim
  | succ d ih =>
    simp only [Walk,Ultrafilter.eventually_or] at walk
    rcases walk with e|next
    · exact (ne (mark_eq e)).elim
    let mid (n : ℕ) := Classical.epsilon
      (fun m => Move w (b n) (x n) m ∧ Walk w (b n) d m (z n))
    have h : ∀ᶠ n in U, Move w (b n) (x n) (mid n) ∧ Walk w (b n) d (mid n) (z n) :=
      next.mono fun _ p => Classical.epsilon_spec p
    by_cases first : Mark s x ↔ Mark s mid
    · obtain ⟨y,cy,buy,tail⟩ := ih (h.mono fun _ q => q.2) (fun e => ne (first.trans e))
      refine ⟨y,cy,buy,(h.and tail).mono ?_⟩
      exact fun n q => Or.inr ⟨mid n,q.1.1,q.2⟩
    · rcases cross_move (h.mono fun _ q => q.1) first with ⟨buy,cy⟩ | ⟨buy,cy⟩
      · exact ⟨x,cy,buy,Eventually.of_forall fun _ => stay ..⟩
      · exact ⟨mid,cy,buy,h.mono fun n q => Or.inr ⟨mid n,q.1,stay ..⟩⟩

/-! Bounded walks give a finite set of real affine maps. No hypothesis
that the fee function is constant on residue classes is used. -/

private noncomputable def moves : Set (ℝ × ℝ) :=
  {(1/2,0), (3/2,1/2), (2,0), (2/3,-1/3), (9,-1), (1/9,1/9)}

private noncomputable def forms : ℕ → Set (ℝ × ℝ)
  | 0 => {(1,0)}
  | d+1 => insert (1,0) ((fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      (p.2.1*p.1.1,p.2.1*p.1.2+p.2.2)) '' (moves ×ˢ forms d))

private theorem finite_forms (d : ℕ) : (forms d).Finite := by
  have one : moves.Finite := by simp [moves]
  induction d with
  | zero => simp [forms]
  | succ d ih =>
    rw [forms]
    exact ((one.prod ih).image _).insert _

private theorem step_cases {x y : ℕ} (h : shortcutStep x = y) :
    (x:ℝ) = 2*y ∨ 3*(x:ℝ)+1 = 2*y := by
  have hp : x = 2*y ∨ 3*x+1 = 2*y := by
    unfold shortcutStep at h
    split at h <;> rename_i par <;> rw [Nat.even_iff] at par <;> omega
  exact_mod_cast hp

private theorem move_form {w : ℕ → ℝ} {b x y : ℕ} (h : Move w b x y) :
    ∃ p ∈ moves, (y:ℝ) = p.1*x+p.2 := by
  rcases h with a|a|⟨⟨pos,_⟩,e⟩|⟨⟨pos,_⟩,e⟩
  · rcases step_cases a with e|e
    · exact ⟨(1/2,0),by simp [moves],by dsimp; linarith⟩
    · exact ⟨(3/2,1/2),by simp [moves],by dsimp; linarith⟩
  · rcases step_cases a with e|e
    · exact ⟨(2,0),by simp [moves],by dsimp; linarith⟩
    · exact ⟨(2/3,-1/3),by simp [moves],by dsimp; linarith⟩
  · have eq : (y:ℝ)+1 = 9*x := by exact_mod_cast (show y+1 = 9*x by omega)
    exact ⟨(9,-1),by simp [moves],by dsimp; linarith⟩
  · have eq : (x:ℝ)+1 = 9*y := by exact_mod_cast (show x+1 = 9*y by omega)
    exact ⟨(1/9,1/9),by simp [moves],by dsimp; linarith⟩

private theorem walk_form {w : ℕ → ℝ} {b d x y : ℕ} (h : Walk w b d x y) :
    ∃ p ∈ forms d, (y:ℝ) = p.1*x+p.2 := by
  induction d generalizing x with
  | zero =>
    change x = y at h
    exact ⟨(1,0),by simp [forms],by simp [h]⟩
  | succ d ih =>
    rw [Walk] at h
    rw [forms]
    rcases h with e|⟨z,mv,tail⟩
    · exact ⟨(1,0),Set.mem_insert _ _,by simp [e]⟩
    obtain ⟨p,hp,ep⟩ := move_form mv
    obtain ⟨q,hq,eq⟩ := ih tail
    refine ⟨(q.1*p.1,q.1*p.2+q.2),Set.mem_insert_of_mem _ ?_,?_⟩
    · exact ⟨(p,q),⟨hp,hq⟩,rfl⟩
    · rw [eq,ep]; dsimp; ring

/-! Two elementary separation arguments. The first uses only a finite
set of allowed changes, the second only completeness of the real numbers. -/

private theorem positive_gap {S : Set ℝ} (fin : S.Finite) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ S, 0 < x → δ ≤ x := by
  induction S, fin using Set.Finite.induction_on with
  | empty => exact ⟨1,by norm_num,by simp⟩
  | @insert x S _ _ ih =>
    obtain ⟨δ,pos,h⟩ := ih
    by_cases xp : 0 < x
    · refine ⟨min x δ,lt_min xp pos,?_⟩
      rintro y (rfl|m) yp
      · exact min_le_left _ _
      · exact (min_le_right x δ).trans (h _ m yp)
    · refine ⟨δ,pos,?_⟩
      rintro y (rfl|m) yp
      · exact (xp yp).elim
      · exact h _ m yp

private theorem price_gap {w : ℕ → ℝ} (fees : (Set.range w).Finite) (d : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ Set.range w, ∀ q ∈ Set.range w, ∀ r ∈ forms d,
      ∀ a b : ℝ, 1 ≤ 63*a →
      (q*(r.1*a) < p*a ∨ (q*(r.1*a) = p*a ∧ q*(r.1*b+r.2) < p*b)) →
      q*(r.1*a)+ε ≤ p*a ∨ (q*(r.1*a) = p*a ∧ q*(r.1*b+r.2)+ε ≤ p*b) := by
  have ratios := (fees.prod (fees.prod (finite_forms d))).image
    (fun t => t.1 - t.2.1 * t.2.2.1)
  have shifts := (fees.prod (finite_forms d)).image (fun t => -(t.1*t.2.2))
  obtain ⟨δ,dp,gap⟩ := positive_gap (ratios.union shifts)
  refine ⟨δ/63,by positivity,?_⟩
  intro p hp q hq r hr a b slope lt
  have ap : 0 < a := by linarith
  rcases lt with low | ⟨tie,fall⟩
  · left
    have pos : 0 < p-q*r.1 := by
      by_contra! h
      linarith [mul_nonpos_of_nonpos_of_nonneg h ap.le]
    have step : δ ≤ p-q*r.1 := gap _ (Or.inl ⟨(p,q,r),⟨hp,hq,hr⟩,rfl⟩) pos
    linarith [mul_le_mul_of_nonneg_right step ap.le,
      mul_le_mul_of_nonneg_left slope dp.le]
  · right
    have eq : q*r.1 = p := by
      apply mul_right_cancel₀ ap.ne'
      rw [mul_assoc,tie]
    rw [mul_add,← mul_assoc,eq] at fall
    have step : δ ≤ -(q*r.2) := gap _ (Or.inr ⟨(q,r),⟨hq,hr⟩,rfl⟩) (by linarith)
    refine ⟨tie,?_⟩
    rw [mul_add,← mul_assoc,eq]
    linarith

private theorem near_bottom {S : Set ℝ} (ne : S.Nonempty) (pos : ∀ x ∈ S, 0 ≤ x)
    {ε : ℝ} (ep : 0 < ε) : ∃ x ∈ S, ∀ y ∈ S, x < y + ε := by
  have bd : BddBelow S := ⟨0,fun x h => pos x h⟩
  obtain ⟨x,hx,lt⟩ := exists_lt_of_csInf_lt ne (show sInf S < sInf S + ε by linarith)
  exact ⟨x,hx,fun y hy => lt.trans_le (by linarith [csInf_le bd hy])⟩

private theorem no_descent (P : ℝ → ℝ → Prop) (start : ∃ a b, P a b)
    (pos : ∀ a b, P a b → 0 ≤ a ∧ 0 ≤ b)
    {ε : ℝ} (ep : 0 < ε)
    (desc : ∀ a b, P a b → ∃ c d, P c d ∧ (c+ε ≤ a ∨ (c=a ∧ d+ε ≤ b))) : False := by
  let S := {a : ℝ | ∃ b, P a b}
  have nn : ∀ a ∈ S, 0 ≤ a := by
    rintro a ⟨b,h⟩
    exact (pos a b h).1
  obtain ⟨a,⟨b,h⟩,low⟩ := near_bottom (S:=S) start nn ep
  obtain ⟨b',hb,low'⟩ := near_bottom (S:={y | P a y}) ⟨b,h⟩
    (fun y hy => (pos a y hy).2) ep
  obtain ⟨c,d,hd,step⟩ := desc a b' hb
  rcases step with down | ⟨rfl,down⟩
  · exact (low c ⟨d,hd⟩).not_ge down
  · exact (low' d hd).not_ge down

private theorem unique_line {s : Samples} {x : ℕ → ℕ} {a b c d : ℝ}
    (one : Line s x a b) (two : Line s x c d) : a = c ∧ b = d := by
  have both := one.and two
  obtain ⟨i,hi,ki⟩ := both.exists
  obtain ⟨j,⟨hj,kj⟩,gt⟩ := (both.and (far s (s.X i))).exists
  have eq : (a-c)*((s.X j:ℝ)-s.X i) = 0 := by linarith
  have ac : a = c := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (by linarith))
  subst c
  exact ⟨rfl,by linarith⟩

/-- A crossing caller, its stable fee p and its two cost coefficients.
The buyer always has to be in the caller domain, including after a purchase. -/
private def State (s : Samples) (w : ℕ → ℝ) (S I : ℝ) : Prop :=
  ∃ (x : ℕ → ℕ) (p a b : ℝ), Cross s x ∧
    (∀ᶠ n in U, 0 < x n ∧ x n % 9 = 1) ∧
    p ∈ Set.range w ∧ (∀ᶠ n in U, w (x n) = p) ∧
    1 ≤ 63*a ∧ 0 < b ∧ Line s x a b ∧ S=p*a ∧ I=p*b

private theorem state_start (s : Samples) (w : ℕ → ℝ) (fees : (Set.range w).Finite) :
    ∃ S I, State s w S I := by
  have dom : ∀ᶠ n in U, 0 < s.b n ∧ s.b n % 9 = 1 := by
    apply Eventually.of_forall
    intro n
    have := s.row n
    omega
  obtain ⟨p,hp,ef⟩ := uniform_fee w fees s.b
  obtain ⟨a,b,ap,bp,line⟩ := crossing_line (dom.mono fun _ h => h.1) (base_cross s)
  exact ⟨p*a,p*b,s.b,p,a,b,base_cross s,dom,hp,ef,ap,bp,line,rfl,rfl⟩

private theorem state_positive (s : Samples) {w : ℕ → ℝ} (pos : ∀ c, 0 < w c)
    (S I : ℝ) (h : State s w S I) : 0 ≤ S ∧ 0 ≤ I := by
  obtain ⟨_,p,a,b,_,_,⟨c,rfl⟩,_,ap,bp,_,rfl,rfl⟩ := h
  exact ⟨mul_nonneg (pos c).le (by linarith),mul_nonneg (pos c).le bp.le⟩

private theorem large_line {s : Samples} {x : ℕ → ℕ} {a b : ℝ}
    (slope : 1 ≤ 63*a) (inter : 0 < b) (line : Line s x a b) (L : ℕ) :
    ∀ᶠ n in U, L < x n := by
  refine (line.and (far s (63*L))).mono ?_
  rintro n ⟨eq,gt⟩
  have h : (L:ℝ) < x n := by
    have nonneg : 0 ≤ (s.X n : ℝ)-7 := by
      have : (0:ℝ) ≤ L := by positivity
      linarith
    linarith [mul_le_mul_of_nonneg_right slope nonneg]
  exact_mod_cast h

private theorem price_comparison {s : Samples} {w : ℕ → ℝ} {x y : ℕ → ℕ}
    {a b c d p q : ℝ} (buy : ∀ᶠ n in U, Buy w (x n) (y n))
    (fee₁ : ∀ᶠ n in U, w (x n) = p) (fee₂ : ∀ᶠ n in U, w (y n) = q)
    (hx : Line s x a b) (hy : Line s y c d) :
    q*c < p*a ∨ (q*c = p*a ∧ q*d < p*b) := by
  apply compare_lines (s:=s)
  refine ((buy.and fee₁).and (fee₂.and (hx.and hy))).mono ?_
  rintro n ⟨⟨hn,hp⟩,hq,ex,ey⟩
  have lt := hn.2.2
  rw [hp,hq,ex,ey] at lt
  linarith

private theorem state_descent (s : Samples) {w : ℕ → ℝ} (fees : (Set.range w).Finite)
    (D L : ℕ) (cover : ∀ x : ℕ, L < x → x%9=1 → Walk w x D x (9*x-1)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ S I, State s w S I → ∃ S' I', State s w S' I' ∧
      (S'+ε ≤ S ∨ (S'=S ∧ I'+ε ≤ I)) := by
  obtain ⟨ε,ep,shrink⟩ := price_gap fees D
  refine ⟨ε,ep,?_⟩
  rintro _ _ ⟨x,p,a,b,cross,dom,hp,fp,ap,bp,lx,rfl,rfl⟩
  have walk : ∀ᶠ n in U, Walk w (x n) D (x n) (top x n) :=
    (dom.and (large_line ap bp lx L)).mono fun n h => cover _ h.2 h.1.2
  obtain ⟨y,cy,buy,prefixWalk⟩ := cross_walk walk cross
  have yd : ∀ᶠ n in U, 0 < y n ∧ y n%9 = 1 :=
    buy.mono fun n h => ⟨h.1,h.2.1⟩
  obtain ⟨q,hq,fq⟩ := uniform_fee w fees y
  have f : ∀ᶠ n in U, ∃ r ∈ forms D, (y n:ℝ) = r.1*x n+r.2 :=
    prefixWalk.mono fun _ h => walk_form h
  obtain ⟨r,hr,rel⟩ := (Ultrafilter.eventually_exists_mem_iff (finite_forms D)).mp f
  have ly : Line s y (r.1*a) (r.1*b+r.2) := by
    refine (rel.and lx).mono ?_
    rintro n ⟨e,l⟩
    rw [e,l]; ring
  obtain ⟨c,d,cp,dp,actual⟩ := crossing_line (yd.mono fun _ h => h.1) cy
  obtain ⟨rfl,rfl⟩ := unique_line ly actual
  exact ⟨_,_,⟨y,q,_,_,cy,yd,hq,fq,cp,dp,ly,rfl,rfl⟩,
    shrink p hp q hq r hr a b ap (price_comparison buy fp fq lx ly)⟩

/-- No uniform walk bound works for all sufficiently large callers. The
fee can vary arbitrarily within a finite positive set. Walks with unbounded
length (including variable clocks or shell schemes without a uniform bound),
other rank functions, and purchases at noncallers lie outside the conclusion.
This obstructs a proof method and gives no evidence about the conjecture. -/
theorem no_uniform_bound (w : ℕ → ℝ) (pos : ∀ c, 0 < w c)
    (fees : (Set.range w).Finite) (D L : ℕ) :
    ∃ b : ℕ, L < b ∧ b % 9 = 1 ∧ ¬Walk w b D b (9*b-1) := by
  by_contra! cover
  obtain ⟨s⟩ := samples_exist
  obtain ⟨ε,ep,desc⟩ := state_descent s fees D L cover
  exact no_descent _ (state_start s w fees) (state_positive s pos) ep desc

#print axioms no_uniform_bound

end CollatzConjecture.FiniteFeeObstruction
